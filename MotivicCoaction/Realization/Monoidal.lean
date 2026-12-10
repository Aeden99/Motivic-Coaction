/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Realization.TensorHom
public import MotivicCoaction.Realization.TensorMatrix
public import MotivicCoaction.Tensor.Comul

/-!
# The ring of formal periods of realizations

The tensor product of Betti–de Rham realizations, with its whiskering, associator, unitor and
braiding morphisms, makes the category of realizations a braided tensor quiver. The Betti and
de Rham fibres carry tensor structures for which the structure isomorphisms are identities, and
the period comparison is monoidal because periods of a tensor product are products of periods.

The abstract theory of `MotivicCoaction.Tensor` then applies and gives the statements one expects
of periods:

* `Periods R K` is a commutative `R`-algebra, with
  `[X, γ, ω]^𝔪 * [Y, γ', ω']^𝔪 = [X ⊗ Y, γ ⊠ γ', ω ⊗ ω']^𝔪`;
* `DeRhamPeriods R K` is a commutative bialgebra;
* the coaction `Δ : 𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯` is a homomorphism of algebras;
* the period map `per : 𝒫^𝔪 → K` is a homomorphism of algebras.

Here the realizations live in the universe of the base ring, `Realization.{u, v, u} R K`, because
the unit realization has `R` itself as its two modules.

## Main definitions

* `MotivicCoaction.Realization.instBraidedTensorQuiver`: the tensor structure on realizations.
* `MotivicCoaction.Realization.perAlgHom`: the period map as a homomorphism of algebras.
* `MotivicCoaction.Realization.coactionAlgHom`: the coaction as a homomorphism of algebras.

## Main statements

* `MotivicCoaction.Realization.pm_mul_pm`, `MotivicCoaction.Realization.pdr_mul_pdr`: the
  product of two formal periods.
* `MotivicCoaction.Realization.coaction_mul`: the coaction is multiplicative.
* `MotivicCoaction.Realization.per_mul`: the period map is multiplicative.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory TensorProduct

namespace MotivicCoaction

namespace Realization

universe u v

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

/-- The category of realizations is a braided tensor quiver: tensor product of realizations,
the unit realization, and the whiskering, associator, unitor and braiding morphisms. -/
noncomputable instance instBraidedTensorQuiver :
    BraidedTensorQuiver (Realization.{u, v, u} R K) where
  tensorObj := tensor
  unit := tensorUnit R K
  whiskerRight f Y := Realization.whiskerRight f Y
  whiskerLeft X _ _ g := Realization.whiskerLeft X g
  associator := Realization.associator
  leftUnitor := Realization.leftUnitor
  rightUnitor := Realization.rightUnitor
  braiding := Realization.braiding

/-- The tensor structure of the Betti fibre: the Betti module of a tensor product is the tensor
product of the Betti modules, and the structure isomorphisms are identities. -/
noncomputable instance instTensorBettiFibre : (bettiFibre.{u, v, u} R K).Tensor where
  μ X Y := LinearEquiv.refl R (X.B ⊗[R] Y.B)
  ε := LinearEquiv.refl R R
  map_whiskerRight _ _ _ _ := rfl
  map_whiskerLeft _ _ _ _ _ _ := rfl
  map_associator _ _ _ _ _ _ := rfl
  map_leftUnitor _ _ _ := rfl
  map_rightUnitor _ _ _ := rfl

/-- The tensor structure of the de Rham fibre: the de Rham module of a tensor product is the
tensor product of the de Rham modules, and the structure isomorphisms are identities. -/
noncomputable instance instTensorDeRhamFibre : (deRhamFibre.{u, v, u} R K).Tensor where
  μ X Y := LinearEquiv.refl R (X.dR ⊗[R] Y.dR)
  ε := LinearEquiv.refl R R
  map_whiskerRight _ _ _ _ := rfl
  map_whiskerLeft _ _ _ _ _ _ := rfl
  map_associator _ _ _ _ _ _ := rfl
  map_leftUnitor _ _ _ := rfl
  map_rightUnitor _ _ _ := rfl

instance instBraidedBettiFibre : (bettiFibre.{u, v, u} R K).Braided where
  map_braiding _ _ _ _ := rfl

instance instBraidedDeRhamFibre : (deRhamFibre.{u, v, u} R K).Braided where
  map_braiding _ _ _ _ := rfl

/-- The period comparison is monoidal: periods of a tensor product are products of periods, and
the period of the unit is `1`. -/
instance instIsMonoidalComparison : (comparison.{u, v, u} R K).IsMonoidal where
  pairing_tensor X Y γ ω γ' ω' := tensor_period_dualDistrib_tmul X Y γ γ' ω ω'
  pairing_unit := tensorUnit_period_id_one

section Ring

/-! ### The ring structure

The instances `CommRing (Periods R K)`, `Algebra R (Periods R K)`, `CommRing (DeRhamPeriods R K)`
and `Bialgebra R (DeRhamPeriods R K)` are now found by instance synthesis. The statements below
spell out what they say on the generators. -/

/-- **The product of two formal periods**:
`[X, γ, ω]^𝔪 * [Y, γ', ω']^𝔪 = [X ⊗ Y, γ ⊠ γ', ω ⊗ ω']^𝔪`. -/
theorem pm_mul_pm (X Y : Realization.{u, v, u} R K) (γ : Dual R X.B) (ω : X.dR)
    (γ' : Dual R Y.B) (ω' : Y.dR) :
    pm X γ ω * pm Y γ' ω' =
      pm (X.tensor Y) (dualDistrib R X.B Y.B (γ ⊗ₜ[R] γ')) (ω ⊗ₜ[R] ω') :=
  MatrixCoeff.mk_mul_mk (F := bettiFibre R K) (G := deRhamFibre R K) γ ω γ' ω'

/-- **The product of two formal de Rham periods**:
`[X, η, ω]^𝔡𝔯 * [Y, η', ω']^𝔡𝔯 = [X ⊗ Y, η ⊠ η', ω ⊗ ω']^𝔡𝔯`. -/
theorem pdr_mul_pdr (X Y : Realization.{u, v, u} R K) (η : Dual R X.dR) (ω : X.dR)
    (η' : Dual R Y.dR) (ω' : Y.dR) :
    pdr X η ω * pdr Y η' ω' =
      pdr (X.tensor Y) (dualDistrib R X.dR Y.dR (η ⊗ₜ[R] η')) (ω ⊗ₜ[R] ω') :=
  MatrixCoeff.mk_mul_mk (F := deRhamFibre R K) (G := deRhamFibre R K) η ω η' ω'

/-- The unit of the ring of formal periods is the formal period of the unit realization. -/
theorem one_eq_pm : (1 : Periods.{u, v, u} R K) = pm (tensorUnit R K) LinearMap.id 1 :=
  rfl

/-- The unit of the ring of formal de Rham periods is the formal de Rham period of the unit
realization. -/
theorem one_eq_pdr : (1 : DeRhamPeriods.{u, v, u} R K) = pdr (tensorUnit R K) LinearMap.id 1 :=
  rfl

/-- **The period map is multiplicative.** -/
@[simp]
theorem per_mul (a b : Periods.{u, v, u} R K) : per R K (a * b) = per R K a * per R K b :=
  Comparison.per_mul (comparison R K) a b

/-- The period map preserves the unit. -/
@[simp]
theorem per_one : per R K (1 : Periods.{u, v, u} R K) = 1 :=
  Comparison.per_one (comparison R K)

@[simp]
theorem per_pow (a : Periods.{u, v, u} R K) (n : ℕ) : per R K (a ^ n) = per R K a ^ n :=
  Comparison.per_pow (comparison R K) a n

variable (R K) in
/-- **The period map as a homomorphism of algebras** `𝒫^𝔪 → K`. -/
noncomputable def perAlgHom : Periods.{u, v, u} R K →ₐ[R] K :=
  (comparison R K).perAlgHom

@[simp]
theorem perAlgHom_apply (a : Periods.{u, v, u} R K) : perAlgHom R K a = per R K a :=
  rfl

/-- **The coaction is multiplicative**: `Δ (a * b) = Δ a * Δ b`. -/
@[simp]
theorem coaction_mul (a b : Periods.{u, v, u} R K) :
    coaction R K (a * b) = coaction R K a * coaction R K b :=
  MatrixCoeff.comul_mul (F := bettiFibre R K) (G := deRhamFibre R K) (H := deRhamFibre R K) a b

/-- The coaction preserves the unit: `Δ 1 = 1 ⊗ 1`. -/
@[simp]
theorem coaction_one : coaction R K (1 : Periods.{u, v, u} R K) = 1 :=
  MatrixCoeff.comul_one (bettiFibre R K) (deRhamFibre R K) (deRhamFibre R K)

@[simp]
theorem coaction_pow (a : Periods.{u, v, u} R K) (n : ℕ) :
    coaction R K (a ^ n) = coaction R K a ^ n :=
  MatrixCoeff.comul_pow (F := bettiFibre R K) (G := deRhamFibre R K) (H := deRhamFibre R K) a n

variable (R K) in
/-- **The coaction as a homomorphism of algebras** `𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯`. -/
noncomputable def coactionAlgHom :
    Periods.{u, v, u} R K →ₐ[R] Periods.{u, v, u} R K ⊗[R] DeRhamPeriods.{u, v, u} R K :=
  MatrixCoeff.comulAlgHom (bettiFibre R K) (deRhamFibre R K) (deRhamFibre R K)

@[simp]
theorem coactionAlgHom_apply (a : Periods.{u, v, u} R K) :
    coactionAlgHom R K a = coaction R K a :=
  rfl

end Ring

section Matrix

variable {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']

/-- **The product of two entries of formal period matrices is an entry of the formal period
matrix of the Kronecker product.** -/
theorem pm_ofMatrix_mul_pm_ofMatrix (P : m → n → K) (Q : m' → n' → K) (i : m) (j : n) (i' : m')
    (j' : n') :
    pm (ofMatrix R P) (LinearMap.proj i) (Pi.single j 1) *
        pm (ofMatrix R Q) (LinearMap.proj i') (Pi.single j' 1) =
      pm (ofMatrix R (fun (a : m × m') (b : n × n') => P a.1 b.1 * Q a.2 b.2))
        (LinearMap.proj (i, i')) (Pi.single (j, j') 1) := by
  rw [pm_mul_pm]
  exact pm_tensor_ofMatrix P Q i i' j j'

/-- The product of two entries of formal de Rham period matrices is an entry of the formal
de Rham period matrix of the Kronecker product. -/
theorem pdr_ofMatrix_mul_pdr_ofMatrix (P : m → n → K) (Q : m' → n' → K) (j k : n) (j' k' : n') :
    pdr (ofMatrix R P) (LinearMap.proj j) (Pi.single k 1) *
        pdr (ofMatrix R Q) (LinearMap.proj j') (Pi.single k' 1) =
      pdr (ofMatrix R (fun (a : m × m') (b : n × n') => P a.1 b.1 * Q a.2 b.2))
        (LinearMap.proj (j, j')) (Pi.single (k, k') 1) := by
  rw [pdr_mul_pdr]
  exact pdr_tensor_ofMatrix P Q j j' k k'

end Matrix

end Realization

end MotivicCoaction
