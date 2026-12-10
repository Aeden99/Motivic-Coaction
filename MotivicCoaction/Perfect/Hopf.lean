/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Perfect.Dual
public import MotivicCoaction.Tensor.Antipode
public import MotivicCoaction.Examples.KummerPowers

/-!
# The Hopf algebra of formal de Rham periods of perfect realizations

Perfect realizations have duals (`MotivicCoaction.Perfect.Dual`): the dual `X^∨` of a perfect
realization `X = (B, dR, P)` with inverse period pairing `Q` has modules `B*` and `dR*` and period
pairing `Qᵀ`, every morphism `f` has a transpose `f^∨`, and there are an evaluation
`X^∨ ⊗ X ⟶ 𝟙` and a coevaluation `𝟙 ⟶ X ⊗ X^∨`. This file records these data as the instance
`DualQuiver` on the tensor quiver of perfect realizations, and shows that the Betti and the
de Rham fibres have duals in the sense of `Fibre.Dual`. The identification `δ` of the fibre at
`X^∨` with the dual of the fibre at `X` is the identity in both cases, because the Betti module of
`X^∨` is `B*` and its de Rham module is `dR*` by definition. The first two axioms of
`Fibre.Dual` then hold by `rfl`, and the third holds because the coevaluation morphism sends `1`
to the coevaluation element by definition.

The abstract theory of `MotivicCoaction.Tensor.Antipode` then gives the following.

* The formal de Rham periods `𝒫^𝔡𝔯` of perfect realizations form a Hopf algebra, an instance of
  Mathlib's `HopfAlgebra`. Its bialgebra structure is the one of `MotivicCoaction.Perfect.Tensor`,
  and it is commutative.
* The antipode of a generator is `S [X, η, ω]^𝔡𝔯 = [X^∨, ev_ω, η]^𝔡𝔯`, where `ev_ω` is the
  evaluation at `ω` (`PerfectRealization.antipode_pdr`).
* Between the Betti and the de Rham fibre, the antipode exchanges the two kinds of formal matrix
  coefficients and the two period maps: `invPer = per ∘ S` and `per = invPer ∘ S`
  (`PerfectRealization.invPer_eq_per_comp_antipode`,
  `PerfectRealization.per_eq_invPer_comp_antipode`). On generators both identities are the
  definition of the pairings of the dual, `P^∨ (ev_x, η) = Q (η, x)` and
  `Q^∨ (ev_ω, γ) = P (γ, ω)`.

## The Kummer realization

For the perfect Kummer realization with period matrix `!![1, ℓ; 0, t]`, `t` a unit, the
Lefschetz period is group-like, `Δ 𝕃^𝔡𝔯 = 𝕃^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`, and the logarithm satisfies
`Δ log^𝔡𝔯 = 1 ⊗ log^𝔡𝔯 + log^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`. The two antipode axioms `∑ S(a₁) a₂ = ε(a) 1` and
`∑ a₁ S(a₂) = ε(a) 1` applied to these coproducts give

`S(𝕃^𝔡𝔯) * 𝕃^𝔡𝔯 = 1`   and   `S(log^𝔡𝔯) = -log^𝔡𝔯 * S(𝕃^𝔡𝔯)`

(`PerfectKummer.antipode_lefdr_mul_lefdr`, `PerfectKummer.antipode_logdr`). So `𝕃^𝔡𝔯` is a unit
of `𝒫^𝔡𝔯` (`PerfectKummer.isUnit_lefdr`), and the matrix `!![1, S(log^𝔡𝔯); 0, S(𝕃^𝔡𝔯)]` is the
inverse of the matrix `!![1, log^𝔡𝔯; 0, 𝕃^𝔡𝔯]` of formal de Rham periods of the Kummer
realization, as `!![1, -(ℓ * t⁻¹); 0, t⁻¹]` is the inverse of `!![1, ℓ; 0, t]`.

## Main definitions

* `MotivicCoaction.PerfectRealization.instDualQuiver`: duals in the tensor quiver of perfect
  realizations.
* `MotivicCoaction.PerfectRealization.instDualBettiFibre`,
  `MotivicCoaction.PerfectRealization.instDualDeRhamFibre`: duals on the two fibres.
* `MotivicCoaction.PerfectKummer.lefdrUnit`: the de Rham Lefschetz period as a unit, with inverse
  its antipode.

## Main statements

* `MotivicCoaction.PerfectRealization.antipode_pdr`: the antipode of a formal de Rham period.
* `MotivicCoaction.PerfectRealization.antipode_pm`,
  `MotivicCoaction.PerfectRealization.antipode_mk_deRham_betti`: the antipode between formal
  periods and formal matrix coefficients from the de Rham to the Betti fibre.
* `MotivicCoaction.PerfectRealization.invPer_eq_per_comp_antipode`,
  `MotivicCoaction.PerfectRealization.per_eq_invPer_comp_antipode`: the two period maps are
  exchanged by the antipode.
* `MotivicCoaction.PerfectKummer.onedr_eq_one`, `MotivicCoaction.PerfectKummer.comul_logdr_one`:
  `1^𝔡𝔯 = 1` and the coproduct of the logarithm with the unit.
* `MotivicCoaction.PerfectKummer.antipode_lefdr_mul_lefdr`,
  `MotivicCoaction.PerfectKummer.isUnit_lefdr`, `MotivicCoaction.PerfectKummer.antipode_logdr`:
  the antipodes of the Lefschetz period and of the logarithm.

## Implementation notes

The instances are stated for `PerfectRealization.{u, v, u} R K`, the universe in which the tensor
product and its unit live (`MotivicCoaction.Perfect.Tensor`). The `example`s after the Hopf
algebra check that its bialgebra and its algebra are the existing instances, already at the
transparency used for instances, and that it is commutative.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory TensorProduct

namespace MotivicCoaction

universe u v

namespace PerfectRealization

open Realization (Hom)

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

section Instances

/-- Perfect realizations have duals in the sense of `DualQuiver`: the dual vertex is the dual
realization, the transpose of an arrow is the transposed morphism, and the evaluation and
coevaluation arrows are the morphisms `PerfectRealization.ev` and `PerfectRealization.coev`. -/
noncomputable instance instDualQuiver : DualQuiver (PerfectRealization.{u, v, u} R K) where
  dualObj X := dual X
  dualMap f := dualMap f
  ev X := ev X
  coev X := coev X

/-- Applying the identity of `M*` on the right of the coevaluation element of `M` changes
nothing. -/
theorem lTensor_refl_symm_coev (M : Type*) [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] :
    (LinearEquiv.refl R (Dual R M)).symm.toLinearMap.lTensor M (MotivicCoaction.coev R M) =
      MotivicCoaction.coev R M := by
  rw [LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, LinearMap.lTensor_id,
    LinearMap.id_apply]

/-- The Betti fibre on perfect realizations has duals: the Betti module of `X^∨` is the dual of
the Betti module of `X`, so the identification `δ` is the identity. -/
noncomputable instance instDualBettiFibre : (bettiFibre.{u, v, u} R K).Dual where
  δ X := LinearEquiv.refl R (Dual R X.B)
  map_dualMap _ _ := rfl
  map_ev _ _ _ := rfl
  map_coev X := by
    change LinearMap.toSpanSingleton R _ (MotivicCoaction.coev R X.B) 1 =
      (LinearEquiv.refl R (Dual R X.B)).symm.toLinearMap.lTensor X.B (MotivicCoaction.coev R X.B)
    rw [LinearMap.toSpanSingleton_apply_one, lTensor_refl_symm_coev]

/-- The de Rham fibre on perfect realizations has duals: the de Rham module of `X^∨` is the dual
of the de Rham module of `X`, so the identification `δ` is the identity. -/
noncomputable instance instDualDeRhamFibre : (deRhamFibre.{u, v, u} R K).Dual where
  δ X := LinearEquiv.refl R (Dual R X.dR)
  map_dualMap _ _ := rfl
  map_ev _ _ _ := rfl
  map_coev X := by
    change LinearMap.toSpanSingleton R _ (MotivicCoaction.coev R X.dR) 1 =
      (LinearEquiv.refl R (Dual R X.dR)).symm.toLinearMap.lTensor X.dR
        (MotivicCoaction.coev R X.dR)
    rw [LinearMap.toSpanSingleton_apply_one, lTensor_refl_symm_coev]

end Instances

section Hopf

/-- The formal de Rham periods of perfect realizations form a Hopf algebra. -/
noncomputable example : HopfAlgebra R (DeRhamPeriods.{u, v, u} R K) := inferInstance

example : (HopfAlgebraStruct.toBialgebra : Bialgebra R (DeRhamPeriods.{u, v, u} R K)) =
    MatrixCoeff.instBialgebra := by
  with_reducible_and_instances rfl

example : (Bialgebra.toAlgebra : Algebra R (DeRhamPeriods.{u, v, u} R K)) =
    MatrixCoeff.instAlgebra := by
  with_reducible_and_instances rfl

example : (Bialgebra.toCoalgebra : Coalgebra R (DeRhamPeriods.{u, v, u} R K)) =
    MatrixCoeff.instCoalgebra (deRhamFibre R K) := by
  with_reducible_and_instances rfl

example : (CommRing.toRing : Ring (DeRhamPeriods.{u, v, u} R K)) = MatrixCoeff.instRing := by
  with_reducible_and_instances rfl

example (a b : DeRhamPeriods.{u, v, u} R K) :
    HopfAlgebra.antipode R a * b = b * HopfAlgebra.antipode R a :=
  mul_comm _ _

/-- **The antipode of a formal de Rham period**: `S [X, η, ω]^𝔡𝔯 = [X^∨, ev_ω, η]^𝔡𝔯`. The form
`ω` becomes the functional `ev_ω` on the de Rham module of the dual, and the functional `η`
becomes a vector of it. -/
theorem antipode_pdr (X : PerfectRealization.{u, v, u} R K) (η : Dual R X.dR) (ω : X.dR) :
    HopfAlgebra.antipode R (pdr X η ω) = pdr (dual X) (Dual.eval R X.dR ω) η := by
  rw [MatrixCoeff.hopfAlgebra_antipode, pdr, MatrixCoeff.antipode_mk]
  rfl

end Hopf

section Periods

/-! ### The antipode and the two period maps -/

/-- The antipode from formal periods to the formal matrix coefficients between the de Rham and
the Betti fibre: `S [X, γ, ω]^𝔪 = [X^∨, ev_ω, γ]`. -/
theorem antipode_pm (X : PerfectRealization.{u, v, u} R K) (γ : Dual R X.B) (ω : X.dR) :
    MatrixCoeff.antipode (bettiFibre R K) (deRhamFibre R K) (pm X γ ω) =
      MatrixCoeff.mk (deRhamFibre R K) (bettiFibre R K) (dual X) (Dual.eval R X.dR ω) γ := by
  rw [pm, MatrixCoeff.antipode_mk]
  rfl

/-- The antipode from the formal matrix coefficients between the de Rham and the Betti fibre to
formal periods: `S [X, η, x] = [X^∨, ev_x, η]^𝔪`. -/
theorem antipode_mk_deRham_betti (X : PerfectRealization.{u, v, u} R K) (η : Dual R X.dR)
    (x : X.B) :
    MatrixCoeff.antipode (deRhamFibre R K) (bettiFibre R K)
        (MatrixCoeff.mk (deRhamFibre R K) (bettiFibre R K) X η x) =
      pm (dual X) (Dual.eval R X.B x) η := by
  rw [MatrixCoeff.antipode_mk]
  rfl

variable (R K) in
/-- **The inverse period map is the period map after the antipode**: `invPer = per ∘ S`, where
`S` goes from the formal matrix coefficients between the de Rham and the Betti fibre to formal
periods. On generators, `Q (η, x) = P^∨ (ev_x, η)`, which is the definition of the period pairing
of the dual. -/
theorem invPer_eq_per_comp_antipode :
    invPer.{u, v, u} R K =
      per R K ∘ₗ MatrixCoeff.antipode (deRhamFibre R K) (bettiFibre R K) := by
  refine MatrixCoeff.hom_ext fun X η x => ?_
  rw [LinearMap.comp_apply, antipode_mk_deRham_betti, per_pm, invPer_mk, dual_period_eval]

variable (R K) in
/-- **The period map is the inverse period map after the antipode**: `per = invPer ∘ S`, where
`S` goes from formal periods to the formal matrix coefficients between the de Rham and the Betti
fibre. On generators, `P (γ, ω) = Q^∨ (ev_ω, γ)`. -/
theorem per_eq_invPer_comp_antipode :
    per.{u, v, u} R K =
      invPer R K ∘ₗ MatrixCoeff.antipode (bettiFibre R K) (deRhamFibre R K) := by
  refine MatrixCoeff.hom_ext fun X γ ω => ?_
  change per R K (pm X γ ω) =
    invPer R K (MatrixCoeff.antipode (bettiFibre R K) (deRhamFibre R K) (pm X γ ω))
  rw [antipode_pm, invPer_mk, dual_invPeriod_eval, per_pm]

@[simp]
theorem per_antipode (a : MatrixCoeff (deRhamFibre.{u, v, u} R K) (bettiFibre R K)) :
    per R K (MatrixCoeff.antipode (deRhamFibre R K) (bettiFibre R K) a) = invPer R K a := by
  rw [invPer_eq_per_comp_antipode, LinearMap.comp_apply]

@[simp]
theorem invPer_antipode (a : Periods.{u, v, u} R K) :
    invPer R K (MatrixCoeff.antipode (bettiFibre R K) (deRhamFibre R K) a) = per R K a := by
  rw [per_eq_invPer_comp_antipode, LinearMap.comp_apply]

end Periods

end PerfectRealization

namespace PerfectKummer

/-! ### The Kummer realization

For a unit `t` of `K`, the Lefschetz period `𝕃^𝔡𝔯` is group-like and the logarithm satisfies
`Δ log^𝔡𝔯 = 1 ⊗ log^𝔡𝔯 + log^𝔡𝔯 ⊗ 𝕃^𝔡𝔯` (`PerfectKummer.comul_lefdr`,
`PerfectKummer.comul_logdr`). The two antipode axioms turn these coproducts into the formulas
`S(𝕃^𝔡𝔯) * 𝕃^𝔡𝔯 = 1` and `S(log^𝔡𝔯) = -log^𝔡𝔯 * S(𝕃^𝔡𝔯)`. They say that the matrix
`!![1, S(log^𝔡𝔯); 0, S(𝕃^𝔡𝔯)]` is the inverse of `!![1, log^𝔡𝔯; 0, 𝕃^𝔡𝔯]`, as
`!![1, -(ℓ * t⁻¹); 0, t⁻¹]` is the inverse of the Kummer matrix `!![1, ℓ; 0, t]`. -/

open PerfectRealization

variable (R : Type u) {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

variable (K) in
/-- The formal de Rham period `1^𝔡𝔯` of the perfect realization `ℚ(0)` is the unit of the ring of
formal de Rham periods. -/
theorem onedr_eq_one : onedr R K = 1 := by
  have h := pdr_comp (X := unit R K) (Y := tensorUnit R K) (Kummer.unitToTensorUnit R K)
    LinearMap.id (Pi.single 0 1)
  rw [one_eq_pdr, onedr]
  simpa [Kummer.unitToTensorUnit] using h

/-- The coproduct of the de Rham logarithm of perfect realizations, with the unit of the ring of
formal de Rham periods: `Δ log^𝔡𝔯 = 1 ⊗ log^𝔡𝔯 + log^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`. -/
theorem comul_logdr_one (ℓ : K) (t : Kˣ) :
    Coalgebra.comul (R := R) (logdr R ℓ t) =
      1 ⊗ₜ[R] logdr R ℓ t + logdr R ℓ t ⊗ₜ[R] lefdr R t := by
  rw [comul_logdr, onedr_eq_one]

@[simp]
theorem counit_lefdr (t : Kˣ) : Coalgebra.counit (R := R) (lefdr R t) = 1 := by
  simp [lefdr]

@[simp]
theorem counit_logdr (ℓ : K) (t : Kˣ) : Coalgebra.counit (R := R) (logdr R ℓ t) = 0 := by
  simp [logdr]

/-- **The antipode inverts the de Rham Lefschetz period**: `S(𝕃^𝔡𝔯) * 𝕃^𝔡𝔯 = 1`. This is the first
antipode axiom applied to `Δ 𝕃^𝔡𝔯 = 𝕃^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`, together with `ε(𝕃^𝔡𝔯) = 1`. -/
theorem antipode_lefdr_mul_lefdr (t : Kˣ) :
    HopfAlgebra.antipode R (lefdr R t) * lefdr R t = 1 := by
  have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) (lefdr R t)
  rwa [comul_lefdr, LinearMap.rTensor_tmul, LinearMap.mul'_apply, counit_lefdr, map_one] at h

theorem lefdr_mul_antipode_lefdr (t : Kˣ) :
    lefdr R t * HopfAlgebra.antipode R (lefdr R t) = 1 := by
  rw [mul_comm, antipode_lefdr_mul_lefdr]

/-- The de Rham Lefschetz period `𝕃^𝔡𝔯` as a unit of the ring of formal de Rham periods of perfect
realizations. Its inverse is its antipode. -/
noncomputable def lefdrUnit (t : Kˣ) : (DeRhamPeriods.{u, v, u} R K)ˣ where
  val := lefdr R t
  inv := HopfAlgebra.antipode R (lefdr R t)
  val_inv := lefdr_mul_antipode_lefdr R t
  inv_val := antipode_lefdr_mul_lefdr R t

@[simp]
theorem coe_lefdrUnit (t : Kˣ) : (lefdrUnit R t : DeRhamPeriods.{u, v, u} R K) = lefdr R t :=
  rfl

@[simp]
theorem coe_lefdrUnit_inv (t : Kˣ) :
    ((lefdrUnit R t)⁻¹ : (DeRhamPeriods.{u, v, u} R K)ˣ) = HopfAlgebra.antipode R (lefdr R t) :=
  rfl

/-- **The de Rham Lefschetz period is a unit** of the ring of formal de Rham periods of perfect
realizations, with inverse `S(𝕃^𝔡𝔯)`. -/
theorem isUnit_lefdr (t : Kˣ) : IsUnit (lefdr R t) :=
  (lefdrUnit R t).isUnit

/-- **The antipode of the de Rham logarithm**: `S(log^𝔡𝔯) = -log^𝔡𝔯 * S(𝕃^𝔡𝔯)`. This is the second
antipode axiom applied to `Δ log^𝔡𝔯 = 1 ⊗ log^𝔡𝔯 + log^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`, which reads
`S(log^𝔡𝔯) + log^𝔡𝔯 * S(𝕃^𝔡𝔯) = ε(log^𝔡𝔯) = 0`. -/
theorem antipode_logdr (ℓ : K) (t : Kˣ) :
    HopfAlgebra.antipode R (logdr R ℓ t) =
      -logdr R ℓ t * HopfAlgebra.antipode R (lefdr R t) := by
  have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := R) (logdr R ℓ t)
  rw [comul_logdr_one, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, map_add,
    LinearMap.mul'_apply, LinearMap.mul'_apply, one_mul, counit_logdr, map_zero] at h
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h

end PerfectKummer

end MotivicCoaction
