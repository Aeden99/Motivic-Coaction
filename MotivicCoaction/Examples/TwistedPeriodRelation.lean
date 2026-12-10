/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Examples.Tate
public import MotivicCoaction.Realization.Bilinear
public import MotivicCoaction.Realization.Matrix

/-!
# The twisted period relation in rank one

Let `B = ∫_Γ u φ` be a rank one twisted period, for example the Beta function
`B(a, b) = ∫₀¹ tᵃ (1 - t)ᵇ dt / (t (1 - t))`, and `B' = ∫_{Γ^∨} u⁻¹ φ^∨` the period of the dual
local system, `B' = B(-a, -b)`. The twisted period relation of Cho and Matsumoto says that

`B * B' = ⟨φ, φ^∨⟩ * ⟨Γ, Γ^∨⟩`,

the product of the intersection number of the forms and the intersection number of the cycles.

In the language of realizations this is a pairing. The two rank one realizations with periods
`B` and `B'` have the tensor product with period `B * B'` (the Kronecker product of `(B)` and
`(B')`). A pairing with the unit realization is a morphism to `𝟙` whose de Rham component is the
intersection form of the forms, `δ = ⟨φ, φ^∨⟩`, and whose Betti component is the form `β` on
Betti cohomology induced by the intersection form of the cycles, `β = ⟨Γ, Γ^∨⟩⁻¹` (the form on
cohomology is the inverse of the form on homology). Compatibility with the periods is the
identity `β * (B * B') = δ`, which is the twisted period relation.

The point of this file is what the relation of formal periods attached to the pairing says:

* `β • (B^𝔪 * B'^𝔪) = δ` in the ring of formal periods, so that
  `B^𝔪 * B'^𝔪 = ⟨φ, φ^∨⟩ * ⟨Γ, Γ^∨⟩` when `β` is invertible: the twisted period relation holds
  already for the formal periods, not only for the numbers;
* `δ • (B^𝔡𝔯 * B'^𝔡𝔯) = δ` in the ring of formal de Rham periods, so that `B^𝔡𝔯 * B'^𝔡𝔯 = 1` when
  `δ` is invertible: the de Rham periods of a rank one local system and of its dual are inverse
  to each other.

The Lefschetz and Tate realizations of `MotivicCoaction.Examples.Tate` are the case `B = t`,
`B' = t⁻¹`, `β = δ = 1`.

The realizations here have one coefficient ring `R` for both sides. For twisted cohomology the
Betti side is naturally defined over `ℚ(e^{2πia}, e^{2πib})` and the de Rham side over `ℚ(a, b)`,
so `R` has to contain both intersection numbers. Nothing here computes an intersection number:
`β`, `δ`, `B` and `B'` are parameters subject to the relation.

## Main statements

* `MotivicCoaction.TwistedPeriodRelation.smul_pm_mul_pm`: `β • (B^𝔪 * B'^𝔪) = δ`.
* `MotivicCoaction.TwistedPeriodRelation.pm_mul_pm_eq`: `B^𝔪 * B'^𝔪 = β⁻¹ * δ` for `β` a unit.
* `MotivicCoaction.TwistedPeriodRelation.pdr_mul_pdr_eq_one`: `B^𝔡𝔯 * B'^𝔡𝔯 = 1` for `δ` a unit.
* `MotivicCoaction.TwistedPeriodRelation.coaction_pm`: the coaction on a rank one formal period,
  `Δ B^𝔪 = B^𝔪 ⊗ B^𝔡𝔯`.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

open Realization

namespace TwistedPeriodRelation

universe u v

variable (R : Type u) {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

/-- The rank one realization with period `B`. -/
noncomputable abbrev rankOne (B : K) : Realization.{u, v, u} R K :=
  ofMatrix R ![![B]]

/-- The formal period `B^𝔪` of the rank one realization with period `B`. -/
noncomputable def periodM (B : K) : Periods.{u, v, u} R K :=
  pm (rankOne R B) (LinearMap.proj 0) (Pi.single 0 1)

/-- The formal de Rham period `B^𝔡𝔯` of the rank one realization with period `B`. -/
noncomputable def periodDR (B : K) : DeRhamPeriods.{u, v, u} R K :=
  pdr (rankOne R B) (LinearMap.proj 0) (Pi.single 0 1)

@[simp]
theorem per_periodM (B : K) : per R K (periodM R B) = B := by
  simp [periodM]

/-- **The coaction on a rank one formal period**: `Δ B^𝔪 = B^𝔪 ⊗ B^𝔡𝔯`. -/
theorem coaction_pm (B : K) : coaction R K (periodM R B) = periodM R B ⊗ₜ[R] periodDR R B := by
  rw [periodM, coaction_pm_ofMatrix, Fin.sum_univ_one]
  rfl

/-- The period matrix of the tensor product of two rank one realizations, the Kronecker product
of `(B)` and `(B')`, is `(B * B')`. -/
theorem kronecker_rankOne (B B' : K) :
    (fun (a : Fin 1 × Fin 1) (b : Fin 1 × Fin 1) =>
        (![![B]] : Fin 1 → Fin 1 → K) a.1 b.1 * (![![B']] : Fin 1 → Fin 1 → K) a.2 b.2) =
      fun _ _ => B * B' := by
  funext a b
  rw [Subsingleton.elim a.1 0, Subsingleton.elim a.2 0, Subsingleton.elim b.1 0,
    Subsingleton.elim b.2 0]
  simp

/-- **The pairing of two rank one realizations.** If `β * (B * B') = δ`, the Betti form `β` and
the de Rham form `δ` define a morphism from the realization with period `B * B'` to the unit
realization. For the Beta function and its dual this is the twisted period relation, with
`β = ⟨Γ, Γ^∨⟩⁻¹` and `δ = ⟨φ, φ^∨⟩`. -/
noncomputable def pairing (B B' : K) (β δ : R)
    (h : algebraMap R K β * (B * B') = algebraMap R K δ) :
    ofMatrix R (fun (_ : Fin 1 × Fin 1) (_ : Fin 1 × Fin 1) => B * B') ⟶ tensorUnit R K where
  betti := β • LinearMap.proj (0, 0)
  deRham := δ • LinearMap.proj (0, 0)
  period_comp γ ω := by
    have hγ : ∀ r : R, γ r = γ 1 * r := fun r => by
      conv_lhs => rw [← mul_one r]
      rw [← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
    change matrixPairing R (fun (_ : Fin 1 × Fin 1) (_ : Fin 1 × Fin 1) => B * B')
      (γ ∘ₗ (β • LinearMap.proj (0, 0))) ω =
        (tensorUnit R K).period γ ((δ • LinearMap.proj (0, 0)) ω)
    rw [tensorUnit_period, matrixPairing_apply,
      Fintype.sum_eq_single (0, 0) fun i hi => absurd (Kummer.fin_one_prod_eq i) hi,
      Fintype.sum_eq_single (0, 0) fun i hi => absurd (Kummer.fin_one_prod_eq i) hi]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [hγ β, hγ (δ * ω (0, 0)), Algebra.smul_def]
    simp only [map_mul]
    rw [← h]
    ring

variable {R}

/-- **The twisted period relation for formal periods**: if `β * (B * B') = δ`, then
`β • (B^𝔪 * B'^𝔪) = δ` in the ring of formal periods. -/
theorem smul_pm_mul_pm (B B' : K) (β δ : R)
    (h : algebraMap R K β * (B * B') = algebraMap R K δ) :
    β • (periodM R B * periodM R B') = algebraMap R (Periods.{u, v, u} R K) δ := by
  rw [periodM, periodM, pm_ofMatrix_mul_pm_ofMatrix, kronecker_rankOne, algebraMap_eq_pm]
  have hc := pm_comp (pairing R B B' β δ h) LinearMap.id (Pi.single (0, 0) 1)
  simp only [pairing, LinearMap.id_comp, LinearMap.smul_apply, LinearMap.proj_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one] at hc
  rw [← hc]
  exact (Realization.pm_smul_left _ β _ _).symm

/-- The twisted period relation for formal periods with the Betti form inverted:
`B^𝔪 * B'^𝔪 = β⁻¹ * δ`. With `β⁻¹ = ⟨Γ, Γ^∨⟩` and `δ = ⟨φ, φ^∨⟩` this is
`B^𝔪 * B'^𝔪 = ⟨φ, φ^∨⟩ * ⟨Γ, Γ^∨⟩`. -/
theorem pm_mul_pm_eq (B B' : K) (β : Rˣ) (δ : R)
    (h : algebraMap R K β * (B * B') = algebraMap R K δ) :
    periodM R B * periodM R B' =
      algebraMap R (Periods.{u, v, u} R K) (((β⁻¹ : Rˣ) : R) * δ) := by
  have h' := smul_pm_mul_pm B B' (β : R) δ h
  rw [map_mul, ← h', Algebra.smul_def, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- **The de Rham twisted period relation**: if `β * (B * B') = δ`, then
`δ • (B^𝔡𝔯 * B'^𝔡𝔯) = δ` in the ring of formal de Rham periods. -/
theorem smul_pdr_mul_pdr (B B' : K) (β δ : R)
    (h : algebraMap R K β * (B * B') = algebraMap R K δ) :
    δ • (periodDR R B * periodDR R B') = algebraMap R (DeRhamPeriods.{u, v, u} R K) δ := by
  rw [periodDR, periodDR, pdr_ofMatrix_mul_pdr_ofMatrix, kronecker_rankOne, algebraMap_eq_pdr]
  have hc := pdr_comp (pairing R B B' β δ h) LinearMap.id (Pi.single (0, 0) 1)
  simp only [pairing, LinearMap.id_comp, LinearMap.smul_apply, LinearMap.proj_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one] at hc
  rw [← hc]
  exact (Realization.pdr_smul_left _ δ _ _).symm

/-- **The de Rham periods of a rank one local system and of its dual are inverse to each other**
when the intersection number `δ` of the forms is a unit: `B^𝔡𝔯 * B'^𝔡𝔯 = 1`. -/
theorem pdr_mul_pdr_eq_one (B B' : K) (β : R) (δ : Rˣ)
    (h : algebraMap R K β * (B * B') = algebraMap R K δ) :
    periodDR R B * periodDR R B' = 1 := by
  have h' := smul_pdr_mul_pdr B B' β (δ : R) h
  rw [Algebra.smul_def] at h'
  calc periodDR R B * periodDR R B'
      = algebraMap R (DeRhamPeriods.{u, v, u} R K) ((δ⁻¹ : Rˣ) : R) *
          (algebraMap R _ (δ : R) * (periodDR R B * periodDR R B')) := by
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    _ = 1 := by rw [h', ← map_mul, Units.inv_mul, map_one]

/-- The coaction on the product of a rank one formal period with the formal period of the dual:
`Δ (B^𝔪 * B'^𝔪) = (B^𝔪 * B'^𝔪) ⊗ 1` when `δ` is a unit, as it must be for a scalar. -/
theorem coaction_pm_mul_pm (B B' : K) (β : R) (δ : Rˣ)
    (h : algebraMap R K β * (B * B') = algebraMap R K δ) :
    coaction R K (periodM R B * periodM R B') = (periodM R B * periodM R B') ⊗ₜ[R] 1 := by
  rw [coaction_mul, coaction_pm, coaction_pm, Algebra.TensorProduct.tmul_mul_tmul,
    pdr_mul_pdr_eq_one B B' β δ h]

end TwistedPeriodRelation

end MotivicCoaction
