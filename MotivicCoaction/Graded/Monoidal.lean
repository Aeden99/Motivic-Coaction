/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Graded.Tensor
public import MotivicCoaction.Realization.Monoidal
public import MotivicCoaction.Graded.Kummer
public import Mathlib.RingTheory.Bialgebra.Hom

/-!
# The graded bialgebra of de Rham periods of graded realizations

The tensor product of graded realizations (`MotivicCoaction.Graded.Tensor`), with the graded unit
realization and the whiskering, associator, unitor and braiding morphisms, makes the category of
graded realizations a braided tensor quiver. The Betti and de Rham fibres carry tensor structures
whose structure isomorphisms are identities, and the period comparison is monoidal, exactly as for
realizations (`MotivicCoaction.Realization.Monoidal`). The abstract theory of
`MotivicCoaction.Tensor` then applies: the formal periods of graded realizations form a
commutative algebra, their formal de Rham periods form a commutative bialgebra, the coaction and
the period map are homomorphisms of algebras, and the maps forgetting the grading are
homomorphisms of algebras, the one on de Rham periods even of bialgebras.

**Weights add.** The product of generators is
`[X, η, ω]^𝔡𝔯 * [Y, η', ω']^𝔡𝔯 = [X ⊗ Y, η ⊠ η', ω ⊗ ω']^𝔡𝔯`. If `η`, `η'`, `ω`, `ω'` have
weights `a`, `a'`, `b`, `b'`, then `ω ⊗ ω'` has weight `b + b'` and `η ⊠ η'` has weight
`a + a'`, because on `x ⊗ y` with `x` of weight `p`, `y` of weight `q` and `p + q ≠ a + a'` one
of the two factors of `η x * η' y` vanishes. So the product of two generators of weights
`b - a` and `b' - a'` has weight `(b + b') - (a + a')`, and `weight p * weight q ⊆ weight (p + q)`.
The unit `[𝟙, id, 1]^𝔡𝔯` has weight `0`. With the decomposition of
`MotivicCoaction.Graded.Weight`, the formal de Rham periods are a graded algebra, an instance of
Mathlib's `GradedAlgebra`. The coproduct sends `weight n` into the component of degree `n` of the
graded algebra `𝒫^𝔡𝔯 ⊗ 𝒫^𝔡𝔯` and the counit vanishes outside weight `0`
(`MotivicCoaction.Graded.Weight`), so `𝒫^𝔡𝔯` is a commutative graded bialgebra. In the graded
Kummer realization, `(log^𝔡𝔯)^n` has weight `2 n`.

## Main definitions

* `MotivicCoaction.GradedRealization.instBraidedTensorQuiver`: the tensor structure on graded
  realizations.
* `MotivicCoaction.GradedRealization.instTensorBettiFibre`,
  `MotivicCoaction.GradedRealization.instTensorDeRhamFibre`: the tensor structures of the two
  fibres.
* `MotivicCoaction.GradedRealization.instIsMonoidalComparison`: the period comparison is
  monoidal.
* `MotivicCoaction.GradedRealization.perAlgHom`, `MotivicCoaction.GradedRealization.coactionAlgHom`:
  the period map and the coaction as homomorphisms of algebras.
* `MotivicCoaction.GradedRealization.toPeriodsAlgHom`,
  `MotivicCoaction.GradedRealization.toDeRhamPeriodsBialgHom`: forgetting the grading, as a
  homomorphism of algebras and as a homomorphism of bialgebras.
* `MotivicCoaction.GradedRealization.instGradedMonoidWeight`: weights add under the product.
* `MotivicCoaction.GradedRealization.instGradedAlgebraWeight`: the graded algebra of formal
  de Rham periods.

## Main statements

* `MotivicCoaction.GradedRealization.pm_mul_pm`, `MotivicCoaction.GradedRealization.pdr_mul_pdr`:
  the product of two generators is the generator of the tensor product.
* `MotivicCoaction.GradedRealization.toDeRhamPeriods_mul`: forgetting the grading is
  multiplicative.
* `MotivicCoaction.GradedRealization.dualDistrib_mem_dualWt`: `η ⊠ η'` has weight `a + a'`.
* `MotivicCoaction.GradedRealization.mul_mem_weight`,
  `MotivicCoaction.GradedRealization.weight_mul_le`,
  `MotivicCoaction.GradedRealization.one_mem_weight`: `weight p * weight q ⊆ weight (p + q)` and
  `1 ∈ weight 0`.
* `MotivicCoaction.GradedRealization.comulAlgHom_mem_tensorGrading`: the comultiplication is a
  homomorphism of graded algebras.
* `MotivicCoaction.GradedKummer.logdr_pow_mem_weight`: `(log^𝔡𝔯)^n` has weight `2 n`.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory TensorProduct

namespace MotivicCoaction

namespace GradedRealization

universe u v w

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

section Instances

/-! ### The braided tensor quiver of graded realizations and the tensor structures -/

/-- The category of graded realizations is a braided tensor quiver: tensor product of graded
realizations, the graded unit realization, and the whiskering, associator, unitor and braiding
morphisms, which preserve the weights. -/
noncomputable instance instBraidedTensorQuiver :
    BraidedTensorQuiver (GradedRealization.{u, v, u} R K) where
  tensorObj := tensor
  unit := tensorUnit R K
  whiskerRight f Y := GradedRealization.whiskerRight f Y
  whiskerLeft X _ _ g := GradedRealization.whiskerLeft X g
  associator := GradedRealization.associator
  leftUnitor := GradedRealization.leftUnitor
  rightUnitor := GradedRealization.rightUnitor
  braiding := GradedRealization.braiding

/-- The tensor structure of the Betti fibre of graded realizations: the Betti module of a tensor
product is the tensor product of the Betti modules, and the structure isomorphisms are
identities. -/
noncomputable instance instTensorBettiFibre : (bettiFibre.{u, v, u} R K).Tensor where
  μ X Y := LinearEquiv.refl R (X.B ⊗[R] Y.B)
  ε := LinearEquiv.refl R R
  map_whiskerRight _ _ _ _ := rfl
  map_whiskerLeft _ _ _ _ _ _ := rfl
  map_associator _ _ _ _ _ _ := rfl
  map_leftUnitor _ _ _ := rfl
  map_rightUnitor _ _ _ := rfl

/-- The tensor structure of the de Rham fibre of graded realizations: the de Rham module of a
tensor product is the tensor product of the de Rham modules, and the structure isomorphisms are
identities. The grading plays no role here. -/
noncomputable instance instTensorDeRhamFibre : (deRhamFibre.{u, v, u} R K).Tensor where
  μ X Y := LinearEquiv.refl R (X.dR ⊗[R] Y.dR)
  ε := LinearEquiv.refl R R
  map_whiskerRight _ _ _ _ := rfl
  map_whiskerLeft _ _ _ _ _ _ := rfl
  map_associator _ _ _ _ _ _ := rfl
  map_leftUnitor _ _ _ := rfl
  map_rightUnitor _ _ _ := rfl

/-- The tensor structure of the Betti fibre of graded realizations is braided: the braiding acts
as the exchange of the factors. -/
instance instBraidedBettiFibre : (bettiFibre.{u, v, u} R K).Braided where
  map_braiding _ _ _ _ := rfl

/-- The tensor structure of the de Rham fibre of graded realizations is braided: the braiding
acts as the exchange of the factors. -/
instance instBraidedDeRhamFibre : (deRhamFibre.{u, v, u} R K).Braided where
  map_braiding _ _ _ _ := rfl

/-- The period comparison of graded realizations is monoidal: periods of a tensor product are
products of periods, and the period of the unit is `1`. -/
instance instIsMonoidalComparison : (comparison.{u, v, u} R K).IsMonoidal where
  pairing_tensor X Y γ ω γ' ω' :=
    Realization.tensor_period_dualDistrib_tmul X.toRealization Y.toRealization γ γ' ω ω'
  pairing_unit := Realization.tensorUnit_period_id_one

end Instances

section Ring

/-! ### The rings of formal periods of graded realizations

The instances `CommRing (Periods R K)`, `Algebra R (Periods R K)`,
`CommRing (DeRhamPeriods R K)` and `Bialgebra R (DeRhamPeriods R K)` are now found by instance
synthesis. The statements below spell out what they say on the generators. -/

/-- **The product of two formal periods of graded realizations**:
`[X, γ, ω]^𝔪 * [Y, γ', ω']^𝔪 = [X ⊗ Y, γ ⊠ γ', ω ⊗ ω']^𝔪`. -/
theorem pm_mul_pm (X Y : GradedRealization.{u, v, u} R K) (γ : Dual R X.B) (ω : X.dR)
    (γ' : Dual R Y.B) (ω' : Y.dR) :
    pm X γ ω * pm Y γ' ω' =
      pm (X.tensor Y) (dualDistrib R X.B Y.B (γ ⊗ₜ[R] γ')) (ω ⊗ₜ[R] ω') :=
  MatrixCoeff.mk_mul_mk (F := bettiFibre R K) (G := deRhamFibre R K) γ ω γ' ω'

/-- **The product of two formal de Rham periods of graded realizations**:
`[X, η, ω]^𝔡𝔯 * [Y, η', ω']^𝔡𝔯 = [X ⊗ Y, η ⊠ η', ω ⊗ ω']^𝔡𝔯`. -/
theorem pdr_mul_pdr (X Y : GradedRealization.{u, v, u} R K) (η : Dual R X.dR) (ω : X.dR)
    (η' : Dual R Y.dR) (ω' : Y.dR) :
    pdr X η ω * pdr Y η' ω' =
      pdr (X.tensor Y) (dualDistrib R X.dR Y.dR (η ⊗ₜ[R] η')) (ω ⊗ₜ[R] ω') :=
  MatrixCoeff.mk_mul_mk (F := deRhamFibre R K) (G := deRhamFibre R K) η ω η' ω'

/-- The unit of the ring of formal periods of graded realizations is the formal period of the
graded unit realization. -/
theorem one_eq_pm : (1 : Periods.{u, v, u} R K) = pm (tensorUnit R K) LinearMap.id 1 :=
  rfl

/-- The unit of the ring of formal de Rham periods of graded realizations is the formal de Rham
period of the graded unit realization. -/
theorem one_eq_pdr : (1 : DeRhamPeriods.{u, v, u} R K) = pdr (tensorUnit R K) LinearMap.id 1 :=
  rfl

variable (R K) in
/-- **The period map of graded realizations as a homomorphism of algebras** `𝒫^𝔪 → K`. -/
noncomputable def perAlgHom : Periods.{u, v, u} R K →ₐ[R] K :=
  (comparison R K).perAlgHom

@[simp]
theorem perAlgHom_apply (a : Periods.{u, v, u} R K) : perAlgHom R K a = per R K a :=
  rfl

variable (R K) in
/-- **The coaction of graded realizations as a homomorphism of algebras**
`𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯`. -/
noncomputable def coactionAlgHom :
    Periods.{u, v, u} R K →ₐ[R] Periods.{u, v, u} R K ⊗[R] DeRhamPeriods.{u, v, u} R K :=
  MatrixCoeff.comulAlgHom (bettiFibre R K) (deRhamFibre R K) (deRhamFibre R K)

@[simp]
theorem coactionAlgHom_apply (a : Periods.{u, v, u} R K) :
    coactionAlgHom R K a = coaction R K a :=
  rfl

end Ring

section Forget

/-! ### Forgetting the grading is a homomorphism of algebras -/

/-- Forgetting the grading is multiplicative on formal periods. -/
theorem toPeriods_mul (a b : Periods.{u, v, u} R K) :
    toPeriods R K (a * b) = toPeriods R K a * toPeriods R K b :=
  MatrixCoeff.map_mul_of_mk (toPeriods R K) (fun X Y γ ω γ' ω' => by
    change toPeriods R K (pm X γ ω * pm Y γ' ω') =
      toPeriods R K (pm X γ ω) * toPeriods R K (pm Y γ' ω')
    rw [pm_mul_pm, toPeriods_pm, toPeriods_pm, toPeriods_pm, Realization.pm_mul_pm]) a b

/-- Forgetting the grading preserves the unit of formal periods. -/
theorem toPeriods_one : toPeriods R K (1 : Periods.{u, v, u} R K) = 1 := by
  rw [one_eq_pm, toPeriods_pm]
  rfl

/-- Forgetting the grading is multiplicative on formal de Rham periods. -/
theorem toDeRhamPeriods_mul (a b : DeRhamPeriods.{u, v, u} R K) :
    toDeRhamPeriods R K (a * b) = toDeRhamPeriods R K a * toDeRhamPeriods R K b :=
  MatrixCoeff.map_mul_of_mk (toDeRhamPeriods R K) (fun X Y η ω η' ω' => by
    change toDeRhamPeriods R K (pdr X η ω * pdr Y η' ω') =
      toDeRhamPeriods R K (pdr X η ω) * toDeRhamPeriods R K (pdr Y η' ω')
    rw [pdr_mul_pdr, toDeRhamPeriods_pdr, toDeRhamPeriods_pdr, toDeRhamPeriods_pdr,
      Realization.pdr_mul_pdr]) a b

/-- Forgetting the grading preserves the unit of formal de Rham periods. -/
theorem toDeRhamPeriods_one : toDeRhamPeriods R K (1 : DeRhamPeriods.{u, v, u} R K) = 1 := by
  rw [one_eq_pdr, toDeRhamPeriods_pdr]
  rfl

variable (R K) in
/-- **Forgetting the grading on formal periods, as a homomorphism of algebras**
`[X, γ, ω]^𝔪 ↦ [X, γ, ω]^𝔪`. -/
noncomputable def toPeriodsAlgHom :
    Periods.{u, v, u} R K →ₐ[R] Realization.Periods.{u, v, u} R K :=
  AlgHom.ofLinearMap (toPeriods R K) toPeriods_one toPeriods_mul

@[simp]
theorem toPeriodsAlgHom_apply (a : Periods.{u, v, u} R K) :
    toPeriodsAlgHom R K a = toPeriods R K a :=
  rfl

variable (R K) in
/-- **Forgetting the grading on formal de Rham periods, as a homomorphism of bialgebras**
`[X, η, ω]^𝔡𝔯 ↦ [X, η, ω]^𝔡𝔯`: it is multiplicative, and it commutes with the comultiplications
and the counits. -/
noncomputable def toDeRhamPeriodsBialgHom :
    DeRhamPeriods.{u, v, u} R K →ₐc[R] Realization.DeRhamPeriods.{u, v, u} R K where
  toLinearMap := toDeRhamPeriods R K
  counit_comp := counit_comp_toDeRhamPeriods
  map_comp_comul := comul_comp_toDeRhamPeriods.symm
  map_one' := toDeRhamPeriods_one
  map_mul' := toDeRhamPeriods_mul

@[simp]
theorem toDeRhamPeriodsBialgHom_apply (a : DeRhamPeriods.{u, v, u} R K) :
    toDeRhamPeriodsBialgHom R K a = toDeRhamPeriods R K a :=
  rfl

end Forget

section Weight

/-! ### Weights add under the product -/

/-- **The product of two homogeneous functionals is homogeneous**: if `η` has weight `a` and
`η'` has weight `a'`, then `η ⊠ η'` has weight `a + a'` on the tensor product. On `x ⊗ y`, with
`x` of weight `p`, `y` of weight `q` and `p + q ≠ a + a'`, either `p ≠ a` and `η x = 0`, or
`q ≠ a'` and `η' y = 0`. -/
theorem dualDistrib_mem_dualWt {X Y : GradedRealization.{u, v, w} R K} {a a' : ℤ}
    {η : Dual R X.dR} {η' : Dual R Y.dR} (hη : η ∈ X.dualWt a) (hη' : η' ∈ Y.dualWt a') :
    dualDistrib R X.dR Y.dR (η ⊗ₜ[R] η') ∈ (X.tensor Y).dualWt (a + a') := by
  intro m hm t ht
  refine (Submodule.mem_bot R).mp (apply_mem_of_mem_tensorGrading (S := ⊥)
    (dualDistrib R X.dR Y.dR (η ⊗ₜ[R] η')) (fun p q hpq x hx y hy => ?_) ht)
  rw [dualDistrib_apply, Submodule.mem_bot]
  by_cases hp : p = a
  · have hq : q ≠ a' := fun hq => hm (by rw [← hpq, hp, hq])
    rw [apply_eq_zero_of_mem_dualWt hη' hy hq, mul_zero]
  · rw [apply_eq_zero_of_mem_dualWt hη hx hp, zero_mul]

/-- **Weights add under the product of formal de Rham periods**: the product of an element of
weight `p` and an element of weight `q` has weight `p + q`. On generators,
`[X, η, ω]^𝔡𝔯 * [Y, η', ω']^𝔡𝔯 = [X ⊗ Y, η ⊠ η', ω ⊗ ω']^𝔡𝔯`, where `η ⊠ η'` has weight `a + a'`
and `ω ⊗ ω'` has weight `b + b'` when `η`, `η'`, `ω`, `ω'` have weights `a`, `a'`, `b`, `b'`. -/
theorem mul_mem_weight {p q : ℤ} {x y : DeRhamPeriods.{u, v, u} R K} (hx : x ∈ weight R K p)
    (hy : y ∈ weight R K q) : x * y ∈ weight R K (p + q) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, a, b, η, ω, hη, hω, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Y, a', b', η', ω', hη', hω', rfl, rfl⟩ := hy
      rw [pdr_mul_pdr]
      exact pdr_mem_weight (dualDistrib_mem_dualWt hη hη') (tmul_mem_wt_tensor hω hω') (by ring)
    | zero => rw [mul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- **Weights add**, as an inequality of submodules: `weight p * weight q ≤ weight (p + q)`. -/
theorem weight_mul_le (p q : ℤ) :
    weight.{u, v, u} R K p * weight R K q ≤ weight R K (p + q) :=
  Submodule.mul_le.mpr fun _ hx _ hy => mul_mem_weight hx hy

/-- **The unit has weight `0`**: it is the generator `[𝟙, id, 1]^𝔡𝔯` of the graded unit
realization, whose vector `1` and functional `id` both have weight `0`. -/
theorem one_mem_weight : (1 : DeRhamPeriods.{u, v, u} R K) ∈ weight R K 0 := by
  rw [one_eq_pdr]
  refine pdr_mem_weight (a := 0) (fun m hm x hx => ?_) one_mem_wt_tensorUnit (sub_zero 0)
  rw [LinearMap.id_apply]
  exact eq_zero_of_mem_unitWt hx hm

variable (R K) in
/-- **The weight submodules of the formal de Rham periods form a graded monoid**: `1` has weight
`0`, and the product of elements of weights `p` and `q` has weight `p + q`. -/
instance instGradedMonoidWeight : SetLike.GradedMonoid (weight.{u, v, u} R K) where
  one_mem := one_mem_weight
  mul_mem _ _ _ _ := mul_mem_weight

variable (R K) in
/-- **The formal de Rham periods of graded realizations form a graded algebra** for the weight:
they are the direct sum of the weight submodules (`instDecompositionWeight`), and weights add
under the product. Together with the homogeneity of the coproduct
(`GradedRealization.comul_mem_tensorGrading`, a homomorphism of graded algebras into the graded
algebra `𝒫^𝔡𝔯 ⊗ 𝒫^𝔡𝔯` of `MotivicCoaction.instGradedAlgebraTensorGrading`) and the vanishing of
the counit outside weight `0` (`GradedRealization.counit_eq_zero_of_mem_weight`), this makes
`𝒫^𝔡𝔯` a commutative graded bialgebra. -/
noncomputable instance instGradedAlgebraWeight : GradedAlgebra (weight.{u, v, u} R K) :=
  { instGradedMonoidWeight R K, instDecompositionWeight R K with }

/-- A power of an element of weight `p` has weight `n p`. -/
theorem pow_mem_weight {p : ℤ} {x : DeRhamPeriods.{u, v, u} R K} (hx : x ∈ weight R K p)
    (n : ℕ) : x ^ n ∈ weight R K (n * p) := by
  have h := SetLike.pow_mem_graded n hx
  rwa [nsmul_eq_mul] at h

/-- **The comultiplication is a homomorphism of graded algebras**: it sends the formal de Rham
periods of weight `n` into the component of degree `n` of the graded algebra `𝒫^𝔡𝔯 ⊗ 𝒫^𝔡𝔯`. -/
theorem comulAlgHom_mem_tensorGrading {n : ℤ} {x : DeRhamPeriods.{u, v, u} R K}
    (hx : x ∈ weight R K n) :
    Bialgebra.comulAlgHom R (DeRhamPeriods.{u, v, u} R K) x ∈
      tensorGrading (weight R K) (weight R K) n :=
  comul_mem_tensorGrading hx

end Weight

end GradedRealization

namespace GradedKummer

open GradedRealization

universe u v

variable (R : Type u) {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

/-- **The powers of the de Rham logarithm**: `(log^𝔡𝔯)^n` has weight `2 n`, because
`log^𝔡𝔯` has weight `2` and weights add under the product. -/
theorem logdr_pow_mem_weight (ℓ t : K) (n : ℕ) : logdr R ℓ t ^ n ∈ weight R K (2 * n) := by
  rw [mul_comm]
  exact pow_mem_weight (logdr_mem_weight R ℓ t) n

/-- The powers of the de Rham Lefschetz period have weight `0`. -/
theorem lefdr_pow_mem_weight (t : K) (n : ℕ) : lefdr R t ^ n ∈ weight R K 0 := by
  have h := pow_mem_weight (lefdr_mem_weight R t) n
  rwa [mul_zero] at h

/-- The counit vanishes on the positive powers of the de Rham logarithm, which have nonzero
weight. -/
theorem counit_logdr_pow (ℓ t : K) {n : ℕ} (hn : n ≠ 0) :
    Coalgebra.counit (R := R) (logdr R ℓ t ^ n) = 0 :=
  counit_eq_zero_of_mem_weight (by omega) (logdr_pow_mem_weight R ℓ t n)

end GradedKummer

end MotivicCoaction
