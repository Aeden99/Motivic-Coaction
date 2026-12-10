/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Perfect.SingleValued
public import MotivicCoaction.Realization.Monoidal

/-!
# Tensor products of perfect realizations

The tensor product of two perfect realizations is perfect, and so is the unit realization. The
period matrix of a tensor product is the Kronecker product of the two period matrices
(`MotivicCoaction.Realization.Tensor`), and the inverse of a Kronecker product is the Kronecker
product of the inverses. Without bases, this is the interchange law

`(q ⊗ q') ⬝ (p ⊗ p') = (q ⬝ p) ⊗ (q' ⬝ p')`

between the composition of pairings of `MotivicCoaction.Perfect.Basic` and the tensor product of
pairings `Realization.tensorPairing`, together with the fact that the tensor product of two
evaluation pairings is the evaluation pairing of the tensor product.

Morphisms of perfect realizations are morphisms of the underlying realizations, so the
whiskerings, the associator, the unitors and the braiding of
`MotivicCoaction.Realization.TensorHom` serve unchanged, and perfect realizations form a braided
tensor quiver. The Betti and de Rham fibres have tensor structures with identity structure
isomorphisms, exactly as for all realizations. Three comparisons are monoidal:

* the period comparison, because periods of a tensor product are products of periods;
* the inverse comparison, for the same reason applied to the inverse period pairings;
* the single-valued comparison of `MotivicCoaction.Perfect.SingleValued`, because conjugation by
  a homomorphism of algebras and composition both preserve monoidal comparisons.

The abstract theory of `MotivicCoaction.Tensor` then gives the following.

* The formal periods `PerfectRealization.Periods R K` of perfect realizations are a commutative
  `R`-algebra, and the formal de Rham periods `PerfectRealization.DeRhamPeriods R K` are a
  commutative bialgebra.
* The period map, the inverse period map and the single-valued period map are homomorphisms of
  algebras. In particular `sv (a * b) = sv a * sv b`.
* Forgetting that realizations are perfect is a homomorphism of algebras to the formal periods
  of all realizations.

Here the realizations live in the universe of the base ring, `PerfectRealization.{u, v, u} R K`,
because the unit realization has `R` itself as its two modules.

## Main definitions

* `MotivicCoaction.PerfectRealization.tensor`, `MotivicCoaction.PerfectRealization.tensorUnit`:
  the tensor product and the unit of perfect realizations.
* `MotivicCoaction.PerfectRealization.instBraidedTensorQuiver`: the tensor structure on perfect
  realizations.
* `MotivicCoaction.PerfectRealization.perAlgHom`,
  `MotivicCoaction.PerfectRealization.invPerAlgHom`,
  `MotivicCoaction.PerfectRealization.svAlgHom`: the three period maps as homomorphisms of
  algebras.
* `MotivicCoaction.PerfectRealization.toPeriodsAlgHom`,
  `MotivicCoaction.PerfectRealization.toDeRhamPeriodsAlgHom`: the forgetful maps as homomorphisms
  of algebras.

## Main statements

* `MotivicCoaction.Pairing.tensorPairing_comp`: the interchange law.
* `MotivicCoaction.Pairing.tensorPairing_eval`: the tensor product of evaluation pairings.
* `MotivicCoaction.Comparison.isMonoidal_conj`: the conjugate of a monoidal comparison is
  monoidal.
* `MotivicCoaction.PerfectRealization.pm_mul_pm`,
  `MotivicCoaction.PerfectRealization.pdr_mul_pdr`: the product of two generators.
* `MotivicCoaction.PerfectRealization.sv_mul`, `MotivicCoaction.PerfectRealization.sv_one`: the
  single-valued period map is multiplicative.
* `MotivicCoaction.PerfectRealization.svAlgHom_eq`: the single-valued period homomorphism is the
  convolution of the conjugate of the inverse period homomorphism with the period homomorphism.
* `MotivicCoaction.PerfectKummer.sv_logdr_pow`: `sv ((log^𝔡𝔯) ^ n) = (ℓ + σ ℓ) ^ n`.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory TensorProduct

namespace MotivicCoaction

universe u v w

namespace Pairing

/-! ### Tensor products of pairings and composition -/

variable {R : Type*} [CommRing R] {K : Type*} [CommRing K] [Algebra R K]

section Eval

variable (R K) (M N : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
  [Module.Projective R N]

/-- The tensor product of two evaluation pairings is the evaluation pairing of the tensor
product. In matrices, the Kronecker product of two identity matrices is the identity matrix. -/
theorem tensorPairing_eval :
    Realization.tensorPairing (eval R K M) (eval R K N) = eval R K (M ⊗[R] N) :=
  Realization.dual_tensor_hom_ext₂ fun γ γ' x y => by simp

end Eval

variable {U U' V V' W W' : Type*}
variable [AddCommGroup U] [Module R U] [Module.Finite R U] [Module.Projective R U]
variable [AddCommGroup U'] [Module R U'] [Module.Finite R U'] [Module.Projective R U']
variable [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
variable [AddCommGroup V'] [Module R V'] [Module.Free R V'] [Module.Finite R V']
variable [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']

/-- **The interchange law** between the tensor product and the composition of pairings:
`(q ⬝ p) ⊗ (q' ⬝ p') = (q ⊗ q') ⬝ (p ⊗ p')`. In matrices, the Kronecker product of two matrix
products is the product of the Kronecker products. -/
theorem tensorPairing_comp (q : Dual R U →ₗ[R] V →ₗ[R] K) (p : Dual R V →ₗ[R] W →ₗ[R] K)
    (q' : Dual R U' →ₗ[R] V' →ₗ[R] K) (p' : Dual R V' →ₗ[R] W' →ₗ[R] K) :
    Realization.tensorPairing (comp q p) (comp q' p') =
      comp (Realization.tensorPairing q q') (Realization.tensorPairing p p') := by
  refine Realization.dual_tensor_hom_ext₂ fun γ γ' w w' => ?_
  rw [Realization.tensorPairing_dualDistrib_tmul, comp_apply (Free.chooseBasis R V),
    comp_apply (Free.chooseBasis R V'),
    comp_apply ((Free.chooseBasis R V).tensorProduct (Free.chooseBasis R V')),
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Basis.tensorProduct_apply, Realization.coord_tensorProduct,
    Realization.tensorPairing_dualDistrib_tmul, Realization.tensorPairing_dualDistrib_tmul,
    mul_mul_mul_comm]

end Pairing

namespace Comparison

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C] [TensorQuiver C] {F G : Fibre R C}
  [F.Tensor] [G.Tensor] {K K' : Type*} [Ring K] [Algebra R K] [Ring K'] [Algebra R K']

/-- **The conjugate of a monoidal comparison by a homomorphism of algebras is monoidal**, because
the homomorphism preserves products and the unit. -/
instance isMonoidal_conj (c : Comparison F G K) [c.IsMonoidal] (σ : K →ₐ[R] K') :
    (c.conj σ).IsMonoidal where
  pairing_tensor X Y γ v γ' v' := by
    rw [conj_pairing, IsMonoidal.pairing_tensor, map_mul, conj_pairing, conj_pairing]
  pairing_unit := by rw [conj_pairing, IsMonoidal.pairing_unit, map_one]

/-- The period homomorphism of a conjugate comparison is the conjugate of the period
homomorphism. -/
theorem perAlgHom_conj (c : Comparison F G K) [c.IsMonoidal] (σ : K →ₐ[R] K') :
    (c.conj σ).perAlgHom = σ.comp c.perAlgHom :=
  AlgHom.ext fun x => per_conj_apply c σ x

end Comparison

namespace PerfectRealization

open Realization (Hom)

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

section Objects

/-! ### The tensor product and the unit -/

/-- **The tensor product of two perfect realizations is perfect.** Its underlying realization is
the tensor product of the underlying realizations, and its inverse period pairing is the tensor
product of the two inverse period pairings: in bases, the inverse of the Kronecker product of the
period matrices is the Kronecker product of their inverses. -/
noncomputable abbrev tensor (X Y : PerfectRealization.{u, v, w} R K) :
    PerfectRealization.{u, v, w} R K where
  toRealization := X.toRealization.tensor Y.toRealization
  invPeriod := Realization.tensorPairing X.invPeriod Y.invPeriod
  invPeriod_comp_period := by
    change Pairing.comp (Realization.tensorPairing X.invPeriod Y.invPeriod)
      (Realization.tensorPairing X.period Y.period) = Pairing.eval R K (X.dR ⊗[R] Y.dR)
    rw [← Pairing.tensorPairing_comp, X.invPeriod_comp_period, Y.invPeriod_comp_period,
      Pairing.tensorPairing_eval]
  period_comp_invPeriod := by
    change Pairing.comp (Realization.tensorPairing X.period Y.period)
      (Realization.tensorPairing X.invPeriod Y.invPeriod) = Pairing.eval R K (X.B ⊗[R] Y.B)
    rw [← Pairing.tensorPairing_comp, X.period_comp_invPeriod, Y.period_comp_invPeriod,
      Pairing.tensorPairing_eval]

variable (R K) in
/-- **The unit realization is perfect**: both modules are `R`, and the period pairing and the
inverse period pairing are both evaluation, `⟨γ, r⟩ = γ r` viewed in `K`. -/
noncomputable abbrev tensorUnit : PerfectRealization.{u, v, u} R K where
  toRealization := Realization.tensorUnit R K
  invPeriod := Realization.unitPairing R K
  invPeriod_comp_period := Pairing.eval_comp (Pairing.eval R K R)
  period_comp_invPeriod := Pairing.eval_comp (Pairing.eval R K R)

/-- The realization underlying a tensor product of perfect realizations is the tensor product of
the underlying realizations. -/
theorem tensor_toRealization (X Y : PerfectRealization.{u, v, w} R K) :
    (X.tensor Y).toRealization = X.toRealization.tensor Y.toRealization :=
  rfl

variable (R K) in
/-- The realization underlying the perfect unit realization is the unit realization. -/
theorem tensorUnit_toRealization :
    (tensorUnit R K).toRealization = Realization.tensorUnit R K :=
  rfl

/-- **Inverse periods of a tensor product are products of inverse periods**:
`Q (η ⊠ η', x ⊗ x') = Q (η, x) * Q (η', x')`. -/
theorem tensor_invPeriod_dualDistrib_tmul (X Y : PerfectRealization.{u, v, w} R K)
    (η : Dual R X.dR) (η' : Dual R Y.dR) (x : X.B) (x' : Y.B) :
    (X.tensor Y).invPeriod (dualDistrib R X.dR Y.dR (η ⊗ₜ[R] η')) (x ⊗ₜ[R] x') =
      X.invPeriod η x * Y.invPeriod η' x' :=
  Realization.tensorPairing_dualDistrib_tmul X.invPeriod Y.invPeriod η η' x x'

/-- The inverse period pairing of the unit realization is evaluation, viewed in `K`. -/
theorem tensorUnit_invPeriod (η : Dual R R) (r : R) :
    (tensorUnit R K).invPeriod η r = algebraMap R K (η r) :=
  rfl

end Objects

section Instances

/-! ### The tensor structures -/

/-- Perfect realizations form a braided tensor quiver: the tensor product and the unit are those
of this file, and the whiskering, associator, unitor and braiding morphisms are those of the
underlying realizations. -/
noncomputable instance instBraidedTensorQuiver :
    BraidedTensorQuiver (PerfectRealization.{u, v, u} R K) where
  tensorObj := tensor
  unit := tensorUnit R K
  whiskerRight f Y := Realization.whiskerRight f Y.toRealization
  whiskerLeft X _ _ g := Realization.whiskerLeft X.toRealization g
  associator X Y Z := Realization.associator X.toRealization Y.toRealization Z.toRealization
  leftUnitor X := Realization.leftUnitor X.toRealization
  rightUnitor X := Realization.rightUnitor X.toRealization
  braiding X Y := Realization.braiding X.toRealization Y.toRealization

/-- The tensor structure of the Betti fibre on perfect realizations: the Betti module of a tensor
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

/-- The tensor structure of the de Rham fibre on perfect realizations: the de Rham module of a
tensor product is the tensor product of the de Rham modules, and the structure isomorphisms are
identities. -/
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

/-- The period comparison on perfect realizations is monoidal: periods of a tensor product are
products of periods, and the period of the unit is `1`. -/
instance instIsMonoidalComparison : (comparison.{u, v, u} R K).IsMonoidal where
  pairing_tensor X Y γ ω γ' ω' :=
    Realization.tensor_period_dualDistrib_tmul X.toRealization Y.toRealization γ γ' ω ω'
  pairing_unit := Realization.tensorUnit_period_id_one

/-- **The inverse comparison is monoidal**: inverse periods of a tensor product are products of
inverse periods, and the inverse period of the unit is `1`. -/
instance instIsMonoidalInvComparison : (invComparison.{u, v, u} R K).IsMonoidal where
  pairing_tensor X Y η x η' x' := tensor_invPeriod_dualDistrib_tmul X Y η η' x x'
  pairing_unit := Realization.tensorUnit_period_id_one

/-- **The single-valued comparison is monoidal**: it is the composite of the conjugate of the
inverse comparison with the period comparison, and conjugation and composition preserve monoidal
comparisons. -/
instance instIsMonoidalSvComparison (σ : K →ₐ[R] K) : (svComparison.{u, v, u} σ).IsMonoidal :=
  Comparison.isMonoidal_comp ((invComparison R K).conj σ) (comparison R K)

end Instances

section Ring

/-! ### The ring structures

The instances `CommRing (Periods R K)`, `Algebra R (Periods R K)`, `CommRing (DeRhamPeriods R K)`
and `Bialgebra R (DeRhamPeriods R K)` for perfect realizations are now found by instance
synthesis, as the following examples check. The statements after them spell out what the
instances say on the generators. -/

/-- The formal periods of perfect realizations form a commutative ring. -/
noncomputable example : CommRing (Periods.{u, v, u} R K) := inferInstance

/-- The formal de Rham periods of perfect realizations form a commutative ring. -/
noncomputable example : CommRing (DeRhamPeriods.{u, v, u} R K) := inferInstance

/-- The formal de Rham periods of perfect realizations form a bialgebra. -/
noncomputable example : Bialgebra R (DeRhamPeriods.{u, v, u} R K) := inferInstance

/-- **The product of two formal periods of perfect realizations**:
`[X, γ, ω]^𝔪 * [Y, γ', ω']^𝔪 = [X ⊗ Y, γ ⊠ γ', ω ⊗ ω']^𝔪`. -/
theorem pm_mul_pm (X Y : PerfectRealization.{u, v, u} R K) (γ : Dual R X.B) (ω : X.dR)
    (γ' : Dual R Y.B) (ω' : Y.dR) :
    pm X γ ω * pm Y γ' ω' =
      pm (X.tensor Y) (dualDistrib R X.B Y.B (γ ⊗ₜ[R] γ')) (ω ⊗ₜ[R] ω') :=
  MatrixCoeff.mk_mul_mk (F := bettiFibre R K) (G := deRhamFibre R K) γ ω γ' ω'

/-- **The product of two formal de Rham periods of perfect realizations**:
`[X, η, ω]^𝔡𝔯 * [Y, η', ω']^𝔡𝔯 = [X ⊗ Y, η ⊠ η', ω ⊗ ω']^𝔡𝔯`. -/
theorem pdr_mul_pdr (X Y : PerfectRealization.{u, v, u} R K) (η : Dual R X.dR) (ω : X.dR)
    (η' : Dual R Y.dR) (ω' : Y.dR) :
    pdr X η ω * pdr Y η' ω' =
      pdr (X.tensor Y) (dualDistrib R X.dR Y.dR (η ⊗ₜ[R] η')) (ω ⊗ₜ[R] ω') :=
  MatrixCoeff.mk_mul_mk (F := deRhamFibre R K) (G := deRhamFibre R K) η ω η' ω'

/-- The unit of the ring of formal periods of perfect realizations is the formal period of the
unit realization. -/
theorem one_eq_pm : (1 : Periods.{u, v, u} R K) = pm (tensorUnit R K) LinearMap.id 1 :=
  rfl

/-- The unit of the ring of formal de Rham periods of perfect realizations is the formal de Rham
period of the unit realization. -/
theorem one_eq_pdr : (1 : DeRhamPeriods.{u, v, u} R K) = pdr (tensorUnit R K) LinearMap.id 1 :=
  rfl

end Ring

section PeriodMaps

/-! ### The period maps are homomorphisms of algebras -/

/-- The period map on perfect realizations is multiplicative. -/
@[simp]
theorem per_mul (a b : Periods.{u, v, u} R K) : per R K (a * b) = per R K a * per R K b :=
  Comparison.per_mul (comparison R K) a b

/-- The period map on perfect realizations preserves the unit. -/
@[simp]
theorem per_one : per R K (1 : Periods.{u, v, u} R K) = 1 :=
  Comparison.per_one (comparison R K)

variable (R K) in
/-- The period map on the formal periods of perfect realizations, as a homomorphism of
algebras. -/
noncomputable def perAlgHom : Periods.{u, v, u} R K →ₐ[R] K :=
  (comparison R K).perAlgHom

@[simp]
theorem perAlgHom_apply (a : Periods.{u, v, u} R K) : perAlgHom R K a = per R K a :=
  rfl

/-- **The inverse period map is multiplicative.** -/
@[simp]
theorem invPer_mul (a b : MatrixCoeff (deRhamFibre.{u, v, u} R K) (bettiFibre R K)) :
    invPer R K (a * b) = invPer R K a * invPer R K b :=
  Comparison.per_mul (invComparison R K) a b

/-- The inverse period map preserves the unit. -/
@[simp]
theorem invPer_one :
    invPer R K (1 : MatrixCoeff (deRhamFibre.{u, v, u} R K) (bettiFibre R K)) = 1 :=
  Comparison.per_one (invComparison R K)

variable (R K) in
/-- The inverse period map, as a homomorphism of algebras. -/
noncomputable def invPerAlgHom :
    MatrixCoeff (deRhamFibre.{u, v, u} R K) (bettiFibre R K) →ₐ[R] K :=
  (invComparison R K).perAlgHom

@[simp]
theorem invPerAlgHom_apply (a : MatrixCoeff (deRhamFibre.{u, v, u} R K) (bettiFibre R K)) :
    invPerAlgHom R K a = invPer R K a :=
  rfl

variable (σ : K →ₐ[R] K)

/-- **The single-valued period map is multiplicative**: `sv (a * b) = sv a * sv b`. -/
@[simp]
theorem sv_mul (a b : DeRhamPeriods.{u, v, u} R K) : sv σ (a * b) = sv σ a * sv σ b :=
  Comparison.per_mul (svComparison σ) a b

/-- The single-valued period map preserves the unit. -/
@[simp]
theorem sv_one : sv σ (1 : DeRhamPeriods.{u, v, u} R K) = 1 :=
  Comparison.per_one (svComparison σ)

@[simp]
theorem sv_pow (a : DeRhamPeriods.{u, v, u} R K) (n : ℕ) : sv σ (a ^ n) = sv σ a ^ n :=
  Comparison.per_pow (svComparison σ) a n

/-- **The single-valued period map as a homomorphism of algebras** `𝒫^𝔡𝔯 → K`, on the formal
de Rham periods of perfect realizations. -/
noncomputable def svAlgHom : DeRhamPeriods.{u, v, u} R K →ₐ[R] K :=
  (svComparison σ).perAlgHom

@[simp]
theorem svAlgHom_apply (a : DeRhamPeriods.{u, v, u} R K) : svAlgHom σ a = sv σ a :=
  rfl

@[simp]
theorem toLinearMap_svAlgHom : (svAlgHom.{u, v} σ).toLinearMap = sv σ :=
  rfl

/-- **The single-valued period homomorphism is the convolution of the conjugate of the inverse
period homomorphism with the period homomorphism**, along the comultiplication through the Betti
fibre. This is `PerfectRealization.sv_eq` with every map a homomorphism of algebras. -/
theorem svAlgHom_eq :
    svAlgHom.{u, v} σ =
      (Algebra.TensorProduct.productMap (σ.comp (invPerAlgHom R K)) (perAlgHom R K)).comp
        (MatrixCoeff.comulAlgHom (deRhamFibre R K) (bettiFibre R K) (deRhamFibre R K)) := by
  rw [svAlgHom, invPerAlgHom, perAlgHom, ← Comparison.perAlgHom_conj,
    ← Comparison.perAlgHom_comp]
  rfl

/-- For the identity of `K` the single-valued period homomorphism is the counit, viewed in
`K`. -/
theorem svAlgHom_id :
    svAlgHom.{u, v} (AlgHom.id R K) =
      (Algebra.ofId R K).comp (MatrixCoeff.counitAlgHom (deRhamFibre R K)) :=
  AlgHom.ext fun a => LinearMap.congr_fun sv_id a

end PeriodMaps

section Forget

/-! ### Forgetting that realizations are perfect is multiplicative -/

/-- The forgetful map on formal periods preserves products. -/
@[simp]
theorem toPeriods_mul (a b : Periods.{u, v, u} R K) :
    toPeriods R K (a * b) = toPeriods R K a * toPeriods R K b :=
  MatrixCoeff.map_mul_of_mk (toPeriods R K) (fun X Y γ ω γ' ω' => by
    rw [MatrixCoeff.mk_mul_mk, toPeriods, MatrixCoeff.map_mk, MatrixCoeff.map_mk,
      MatrixCoeff.map_mk, MatrixCoeff.mk_mul_mk]
    rfl) a b

/-- The forgetful map on formal periods preserves the unit. -/
@[simp]
theorem toPeriods_one : toPeriods R K (1 : Periods.{u, v, u} R K) = 1 := by
  rw [one_eq_pm, toPeriods_pm]
  rfl

/-- The forgetful map on formal de Rham periods preserves products. -/
@[simp]
theorem toDeRhamPeriods_mul (a b : DeRhamPeriods.{u, v, u} R K) :
    toDeRhamPeriods R K (a * b) = toDeRhamPeriods R K a * toDeRhamPeriods R K b :=
  MatrixCoeff.map_mul_of_mk (toDeRhamPeriods R K) (fun X Y η ω η' ω' => by
    rw [MatrixCoeff.mk_mul_mk, toDeRhamPeriods, MatrixCoeff.map_mk, MatrixCoeff.map_mk,
      MatrixCoeff.map_mk, MatrixCoeff.mk_mul_mk]
    rfl) a b

/-- The forgetful map on formal de Rham periods preserves the unit. -/
@[simp]
theorem toDeRhamPeriods_one : toDeRhamPeriods R K (1 : DeRhamPeriods.{u, v, u} R K) = 1 := by
  rw [one_eq_pdr, toDeRhamPeriods_pdr]
  rfl

variable (R K) in
/-- The map from the formal periods of perfect realizations to the formal periods of all
realizations, as a homomorphism of algebras. -/
noncomputable def toPeriodsAlgHom : Periods.{u, v, u} R K →ₐ[R] Realization.Periods R K :=
  AlgHom.ofLinearMap (toPeriods R K) toPeriods_one toPeriods_mul

variable (R K) in
/-- The map from the formal de Rham periods of perfect realizations to the formal de Rham
periods of all realizations, as a homomorphism of algebras. It also commutes with the
comultiplication and the counit, see `MatrixCoeff.comul_comp_map` and
`MatrixCoeff.counit_comp_map`. -/
noncomputable def toDeRhamPeriodsAlgHom :
    DeRhamPeriods.{u, v, u} R K →ₐ[R] Realization.DeRhamPeriods R K :=
  AlgHom.ofLinearMap (toDeRhamPeriods R K) toDeRhamPeriods_one toDeRhamPeriods_mul

@[simp]
theorem toPeriodsAlgHom_apply (a : Periods.{u, v, u} R K) :
    toPeriodsAlgHom R K a = toPeriods R K a :=
  rfl

@[simp]
theorem toDeRhamPeriodsAlgHom_apply (a : DeRhamPeriods.{u, v, u} R K) :
    toDeRhamPeriodsAlgHom R K a = toDeRhamPeriods R K a :=
  rfl

end Forget

end PerfectRealization

namespace PerfectKummer

/-! ### Powers of the single-valued logarithm -/

open PerfectRealization

variable (R : Type u) {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

/-- The single-valued period of a power of the de Rham logarithm is the power of `ℓ + σ ℓ`, when
`σ t = -t`. -/
theorem sv_logdr_pow (σ : K →ₐ[R] K) (ℓ : K) (t : Kˣ) (hσ : σ (t : K) = -t) (n : ℕ) :
    sv σ (logdr R ℓ t ^ n) = (ℓ + σ ℓ) ^ n := by
  rw [sv_pow, sv_logdr R σ ℓ t hσ]

/-- The single-valued period of a monomial in the de Rham logarithm and the Lefschetz period,
when `σ t = -t`: `sv ((log^𝔡𝔯) ^ n * (𝕃^𝔡𝔯) ^ k) = (ℓ + σ ℓ) ^ n * (-1) ^ k`. -/
theorem sv_logdr_pow_mul_lefdr_pow (σ : K →ₐ[R] K) (ℓ : K) (t : Kˣ) (hσ : σ (t : K) = -t)
    (n k : ℕ) : sv σ (logdr R ℓ t ^ n * lefdr R t ^ k) = (ℓ + σ ℓ) ^ n * (-1) ^ k := by
  rw [sv_mul, sv_pow, sv_pow, sv_logdr R σ ℓ t hσ, sv_lefdr R σ t hσ]

/-- Over the complex numbers, the single-valued period of the `n`-th power of the de Rham
logarithm is `(log |x|²) ^ n`. -/
theorem sv_logdr_pow_complex (x : ℂ) (n : ℕ) :
    sv complexConj (logdr ℚ (Complex.log x) twoPiI ^ n) =
      ((Real.log (‖x‖ ^ 2) : ℝ) : ℂ) ^ n := by
  rw [sv_pow, sv_logdr_complex]

end PerfectKummer

end MotivicCoaction
