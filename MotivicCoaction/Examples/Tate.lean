/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Examples.KummerPowers

/-!
# The Tate realization and the inverse of the Lefschetz period

The Lefschetz realization `ℚ(-1)` has period `t`, which stands for `2πi`. If `t` is a unit of
`K`, the rank one realization with period `t⁻¹` is the Tate realization `ℚ(1)`. The tensor product
`ℚ(-1) ⊗ ℚ(1)` has period `t * t⁻¹ = 1`, so there is a morphism from it to the unit realization,
and the relation of formal periods attached to that morphism says that

`𝕃^𝔪 * (𝕃^𝔪)⁻¹ = 1`,   `𝕃^𝔡𝔯 * (𝕃^𝔡𝔯)⁻¹ = 1`,

where `(𝕃^𝔪)⁻¹` and `(𝕃^𝔡𝔯)⁻¹` are the formal periods of the Tate realization. So the Lefschetz
period is invertible in the ring of formal periods as soon as the category contains `ℚ(1)`. In
Brown's ring of motivic periods this is the presence of `(2πi)⁻¹`, and in the de Rham periods
the fact that `𝕃^𝔡𝔯` is a unit, a group-like element whose inverse is its antipode. Nothing is
inverted by hand: the inverse comes from a morphism of realizations.

As an application, the coaction on the logarithm divided by the Lefschetz period is

`Δ (log^𝔪 * (𝕃^𝔪)⁻¹) = (𝕃^𝔪)⁻¹ ⊗ log^𝔡𝔯 * (𝕃^𝔡𝔯)⁻¹ + log^𝔪 * (𝕃^𝔪)⁻¹ ⊗ 1`,

the coaction on `log x / 2πi`.

## Main statements

* `MotivicCoaction.Kummer.lefm_mul_lefm_inv`, `MotivicCoaction.Kummer.isUnit_lefm`: the formal
  Lefschetz period is a unit of the ring of formal periods, with inverse the formal period of
  the Tate realization.
* `MotivicCoaction.Kummer.lefdr_mul_lefdr_inv`, `MotivicCoaction.Kummer.isUnit_lefdr`: the same
  for the formal de Rham Lefschetz period.
* `MotivicCoaction.Kummer.coaction_logm_mul_lefm_inv`: the coaction on the logarithm divided by
  the Lefschetz period.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

open Realization

namespace Kummer

universe u v

variable (R : Type u) {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

/-- For an index type with exactly one element `i₀`, the realization with period matrix `(1)`
maps to the unit realization of the tensor structure. -/
noncomputable def oneToTensorUnit (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (h : ∀ i, i = i₀) : ofMatrix R (fun (_ : ι) (_ : ι) => (1 : K)) ⟶ tensorUnit R K where
  betti := LinearMap.proj i₀
  deRham := LinearMap.proj i₀
  period_comp γ ω := by
    have h' : γ (ω i₀) = γ 1 * ω i₀ := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [tensorUnit_period, LinearMap.proj_apply, h']
    change matrixPairing R (fun (_ : ι) (_ : ι) => (1 : K)) (γ ∘ₗ LinearMap.proj i₀) ω = _
    rw [matrixPairing_apply, Fintype.sum_eq_single i₀ fun i hi => absurd (h i) hi,
      Fintype.sum_eq_single i₀ fun i hi => absurd (h i) hi]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
      Algebra.smul_def, mul_one]

/-- The only element of `Fin 1 × Fin 1`. -/
theorem fin_one_prod_eq (a : Fin 1 × Fin 1) : a = (0, 0) :=
  Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The period matrix of `ℚ(-1) ⊗ ℚ(1)`, the Kronecker product of `(t)` and `(t⁻¹)`, is `(1)`. -/
theorem kronecker_lefschetz_inv (t : Kˣ) :
    (fun (a : Fin 1 × Fin 1) (b : Fin 1 × Fin 1) =>
        (![![(t : K)]] : Fin 1 → Fin 1 → K) a.1 b.1 *
          (![![((t⁻¹ : Kˣ) : K)]] : Fin 1 → Fin 1 → K) a.2 b.2) =
      fun _ _ => (1 : K) := by
  funext a b
  rw [Subsingleton.elim a.1 0, Subsingleton.elim a.2 0, Subsingleton.elim b.1 0,
    Subsingleton.elim b.2 0]
  simp

/-- **The formal Lefschetz period is invertible**: if `t` is a unit of `K`, the formal period of
the Tate realization `ℚ(1)`, with period `t⁻¹`, is an inverse of `𝕃^𝔪`. -/
theorem lefm_mul_lefm_inv (t : Kˣ) : lefm R (t : K) * lefm R ((t⁻¹ : Kˣ) : K) = 1 := by
  rw [lefm, lefm, pm_ofMatrix_mul_pm_ofMatrix, kronecker_lefschetz_inv, one_eq_pm]
  have h := pm_comp (oneToTensorUnit (K := K) R (Fin 1 × Fin 1) (0, 0) fin_one_prod_eq)
    LinearMap.id (Pi.single (0, 0) 1)
  simpa [oneToTensorUnit] using h

/-- The formal Lefschetz period is a unit of the ring of formal periods when its period is a
unit of `K`. -/
theorem isUnit_lefm (t : Kˣ) : IsUnit (lefm R (t : K)) :=
  IsUnit.of_mul_eq_one _ (lefm_mul_lefm_inv R t)

/-- **The formal de Rham Lefschetz period is invertible**: if `t` is a unit of `K`, the formal
de Rham period of the Tate realization is an inverse of `𝕃^𝔡𝔯`. -/
theorem lefdr_mul_lefdr_inv (t : Kˣ) : lefdr R (t : K) * lefdr R ((t⁻¹ : Kˣ) : K) = 1 := by
  rw [lefdr, lefdr, pdr_ofMatrix_mul_pdr_ofMatrix, kronecker_lefschetz_inv, one_eq_pdr]
  have h := pdr_comp (oneToTensorUnit (K := K) R (Fin 1 × Fin 1) (0, 0) fin_one_prod_eq)
    LinearMap.id (Pi.single (0, 0) 1)
  simpa [oneToTensorUnit] using h

/-- The formal de Rham Lefschetz period is a unit of the ring of formal de Rham periods when its
period is a unit of `K`. -/
theorem isUnit_lefdr (t : Kˣ) : IsUnit (lefdr R (t : K)) :=
  IsUnit.of_mul_eq_one _ (lefdr_mul_lefdr_inv R t)

/-- The period of the inverse of the formal Lefschetz period is `t⁻¹`. -/
theorem per_lefm_inv (t : Kˣ) : per R K (lefm R ((t⁻¹ : Kˣ) : K)) = ((t⁻¹ : Kˣ) : K) :=
  per_lefm R _

/-- **The coaction on the logarithm divided by the Lefschetz period**, the coaction on
`log x / 2πi`:
`Δ (log^𝔪 * (𝕃^𝔪)⁻¹) = (𝕃^𝔪)⁻¹ ⊗ log^𝔡𝔯 * (𝕃^𝔡𝔯)⁻¹ + log^𝔪 * (𝕃^𝔪)⁻¹ ⊗ 1`. -/
theorem coaction_logm_mul_lefm_inv (ℓ : K) (t : Kˣ) :
    coaction R K (logm R ℓ t * lefm R ((t⁻¹ : Kˣ) : K)) =
      lefm R ((t⁻¹ : Kˣ) : K) ⊗ₜ[R] (logdr R ℓ t * lefdr R ((t⁻¹ : Kˣ) : K)) +
        (logm R ℓ t * lefm R ((t⁻¹ : Kˣ) : K)) ⊗ₜ[R] 1 := by
  rw [coaction_mul, coaction_logm_one, coaction_lefm, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    lefdr_mul_lefdr_inv]

/-- The period of the logarithm divided by the Lefschetz period is `ℓ * t⁻¹`. -/
theorem per_logm_mul_lefm_inv (ℓ : K) (t : Kˣ) :
    per R K (logm R ℓ t * lefm R ((t⁻¹ : Kˣ) : K)) = ℓ * ((t⁻¹ : Kˣ) : K) := by
  rw [per_mul, per_logm, per_lefm]

end Kummer

end MotivicCoaction
