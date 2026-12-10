/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Examples.Kummer
public import MotivicCoaction.Realization.Monoidal
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Powers of the logarithm and the unipotent coaction

The coaction is a homomorphism of rings (`MotivicCoaction.Realization.coaction_mul`), so the
coaction on the logarithm determines the coaction on its powers. From

`Δ log^𝔪 = 1 ⊗ log^𝔡𝔯 + log^𝔪 ⊗ 𝕃^𝔡𝔯`

and the binomial theorem in the commutative ring `𝒫^𝔪 ⊗ 𝒫^𝔡𝔯`,

`Δ (log^𝔪)ⁿ = ∑ k, (n choose k) • (log^𝔪)ᵏ ⊗ (𝕃^𝔡𝔯)ᵏ * (log^𝔡𝔯)ⁿ⁻ᵏ`.

The formal period `1^𝔪` of `MotivicCoaction.Examples.Kummer` is the formal period of the rank
one realization with period matrix `(1)`. It is shown here to be the unit of the ring of formal
periods, which is by definition the formal period of the unit realization of the tensor
structure. The two realizations are isomorphic, and one morphism between them is enough.

## The unipotent coaction

The formulas of the physics literature do not contain the Lefschetz period on the right:

`Δ log z = 1 ⊗ log z + log z ⊗ 1`,   `Δ (logⁿ z / n!) = ∑ k, (logᵏ z / k!) ⊗ (logⁿ⁻ᵏ z / (n-k)!)`.

They are the image of the formulas above under a homomorphism of algebras `φ` out of the
de Rham periods that sends `𝕃^𝔡𝔯` to `1`. The universal such homomorphism is the quotient map to
`𝒫^𝔡𝔯 / (𝕃^𝔡𝔯 - 1)`, the ring of unipotent de Rham periods, and
`(id ⊗ φ) ∘ Δ : 𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔲` is the unipotent coaction. In the second factor `2πi` has
become invisible, which is the meaning of working modulo `iπ` there. With divided powers the
second formula is `MotivicCoaction.Kummer.unipotentCoaction_logm_pow` divided by `n!`; it is
stated here without denominators, so that it holds over any base ring.

## Main statements

* `MotivicCoaction.Kummer.onem_eq_one`, `MotivicCoaction.Kummer.onedr_eq_one`: the periods
  `1^𝔪` and `1^𝔡𝔯` are the units of the two rings.
* `MotivicCoaction.Kummer.coaction_logm_pow`: the coaction on powers of the logarithm.
* `MotivicCoaction.Kummer.coaction_logm_sq`: the case of the square.
* `MotivicCoaction.Kummer.map_coaction_logm_pow`: the image under a homomorphism sending `𝕃^𝔡𝔯`
  to `1`.
* `MotivicCoaction.Kummer.unipotentCoaction_logm`,
  `MotivicCoaction.Kummer.unipotentCoaction_logm_pow`: the unipotent coaction on the logarithm
  and its powers.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

open Realization

namespace Kummer

universe u v

variable (R : Type u) (K : Type v) [CommRing R] [CommRing K] [Algebra R K]

/-- The morphism from `ℚ(0)`, written as the realization with period matrix `(1)`, to the unit
realization of the tensor structure. It is an isomorphism, but only the morphism is needed. -/
noncomputable def unitToTensorUnit : unit R K ⟶ tensorUnit R K where
  betti := LinearMap.proj 0
  deRham := LinearMap.proj 0
  period_comp γ ω := by
    have h : γ (ω 0) = γ 1 * ω 0 := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [tensorUnit_period, LinearMap.proj_apply, h]
    change matrixPairing R ![![(1 : K)]] (γ ∘ₗ LinearMap.proj 0) ω = _
    rw [matrixPairing_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
      Matrix.cons_val_zero, Algebra.smul_def, mul_one]

/-- The formal period `1^𝔪` of the Kummer example is the unit of the ring of formal periods. -/
theorem onem_eq_one : onem R K = 1 := by
  have h := pm_comp (unitToTensorUnit R K) LinearMap.id (Pi.single 0 1)
  rw [one_eq_pm, onem]
  simpa [unitToTensorUnit] using h

/-- The formal de Rham period `1^𝔡𝔯` of the Kummer example is the unit of the ring of formal
de Rham periods. -/
theorem onedr_eq_one : onedr R K = 1 := by
  have h := pdr_comp (unitToTensorUnit R K) LinearMap.id (Pi.single 0 1)
  rw [one_eq_pdr, onedr]
  simpa [unitToTensorUnit] using h

variable {K}

/-- The coaction on the logarithm, with the unit of the ring of formal periods:
`Δ log^𝔪 = 1 ⊗ log^𝔡𝔯 + log^𝔪 ⊗ 𝕃^𝔡𝔯`. -/
theorem coaction_logm_one (ℓ t : K) :
    coaction R K (logm R ℓ t) = 1 ⊗ₜ[R] logdr R ℓ t + logm R ℓ t ⊗ₜ[R] lefdr R t := by
  rw [coaction_logm, onem_eq_one]

/-- The coproduct of the de Rham logarithm, with the unit of the ring of formal de Rham periods:
`Δ log^𝔡𝔯 = 1 ⊗ log^𝔡𝔯 + log^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`. -/
theorem comul_logdr_one (ℓ t : K) :
    Coalgebra.comul (R := R) (logdr R ℓ t) =
      1 ⊗ₜ[R] logdr R ℓ t + logdr R ℓ t ⊗ₜ[R] lefdr R t := by
  rw [comul_logdr, onedr_eq_one]

/-- **The coaction on powers of the logarithm**:
`Δ (log^𝔪)ⁿ = ∑ k, (n choose k) • (log^𝔪)ᵏ ⊗ (𝕃^𝔡𝔯)ᵏ * (log^𝔡𝔯)ⁿ⁻ᵏ`. It follows from the
coaction on the logarithm because the coaction is a homomorphism of rings. -/
theorem coaction_logm_pow (ℓ t : K) (n : ℕ) :
    coaction R K (logm R ℓ t ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k • ((logm R ℓ t ^ k) ⊗ₜ[R] (lefdr R t ^ k * logdr R ℓ t ^ (n - k))) := by
  rw [coaction_pow, coaction_logm_one, add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul', Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The coaction on the square of the logarithm:
`Δ (log^𝔪)² = 1 ⊗ (log^𝔡𝔯)² + 2 • log^𝔪 ⊗ 𝕃^𝔡𝔯 * log^𝔡𝔯 + (log^𝔪)² ⊗ (𝕃^𝔡𝔯)²`. -/
theorem coaction_logm_sq (ℓ t : K) :
    coaction R K (logm R ℓ t ^ 2) =
      1 ⊗ₜ[R] (logdr R ℓ t ^ 2) + 2 • (logm R ℓ t ⊗ₜ[R] (lefdr R t * logdr R ℓ t)) +
        (logm R ℓ t ^ 2) ⊗ₜ[R] (lefdr R t ^ 2) := by
  rw [coaction_logm_pow]
  simp [Finset.sum_range_succ]

/-- Powers of the Lefschetz period are group-like for the coaction:
`Δ (𝕃^𝔪)ⁿ = (𝕃^𝔪)ⁿ ⊗ (𝕃^𝔡𝔯)ⁿ`. -/
theorem coaction_lefm_pow (t : K) (n : ℕ) :
    coaction R K (lefm R t ^ n) = (lefm R t ^ n) ⊗ₜ[R] (lefdr R t ^ n) := by
  rw [coaction_pow, coaction_lefm, Algebra.TensorProduct.tmul_pow]

/-- The period of a power of the formal logarithm is the power of `ℓ`. -/
theorem per_logm_pow (ℓ t : K) (n : ℕ) : per R K (logm R ℓ t ^ n) = ℓ ^ n := by
  rw [per_pow, per_logm]

section Unipotent

variable {A : Type*} [CommRing A] [Algebra R A]

/-- The image of the coaction on the logarithm under a homomorphism of algebras `φ` out of the
de Rham periods with `φ 𝕃^𝔡𝔯 = 1`: `(id ⊗ φ) (Δ log^𝔪) = 1 ⊗ φ log^𝔡𝔯 + log^𝔪 ⊗ 1`. -/
theorem map_coaction_logm (φ : DeRhamPeriods.{u, v, u} R K →ₐ[R] A) (ℓ t : K)
    (hφ : φ (lefdr R t) = 1) :
    Algebra.TensorProduct.map (AlgHom.id R (Periods.{u, v, u} R K)) φ
        (coaction R K (logm R ℓ t)) =
      1 ⊗ₜ[R] φ (logdr R ℓ t) + logm R ℓ t ⊗ₜ[R] 1 := by
  rw [coaction_logm_one, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, hφ, map_one, AlgHom.id_apply]

/-- **The coaction on powers of the logarithm, with the Lefschetz period sent to one**:
`(id ⊗ φ) (Δ (log^𝔪)ⁿ) = ∑ k, (n choose k) • (log^𝔪)ᵏ ⊗ (φ log^𝔡𝔯)ⁿ⁻ᵏ`. -/
theorem map_coaction_logm_pow (φ : DeRhamPeriods.{u, v, u} R K →ₐ[R] A) (ℓ t : K)
    (hφ : φ (lefdr R t) = 1) (n : ℕ) :
    Algebra.TensorProduct.map (AlgHom.id R (Periods.{u, v, u} R K)) φ
        (coaction R K (logm R ℓ t ^ n)) =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k • ((logm R ℓ t ^ k) ⊗ₜ[R] (φ (logdr R ℓ t) ^ (n - k))) := by
  rw [coaction_logm_pow, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_nsmul, Algebra.TensorProduct.map_tmul, map_mul, map_pow φ, map_pow φ, hφ, one_pow,
    one_mul, AlgHom.id_apply]

end Unipotent

section Quotient

/-- The ring of unipotent de Rham periods attached to the Lefschetz period with parameter `t`:
the quotient of the de Rham periods by the ideal generated by `𝕃^𝔡𝔯 - 1`. -/
abbrev UnipotentPeriods (t : K) : Type _ :=
  DeRhamPeriods.{u, v, u} R K ⧸ Ideal.span {lefdr R t - 1}

/-- The quotient map from de Rham periods to unipotent de Rham periods. -/
noncomputable def toUnipotent (t : K) :
    DeRhamPeriods.{u, v, u} R K →ₐ[R] UnipotentPeriods R t :=
  Ideal.Quotient.mkₐ R _

/-- The Lefschetz period becomes `1` among unipotent de Rham periods. -/
@[simp]
theorem toUnipotent_lefdr (t : K) : toUnipotent R t (lefdr R t) = 1 := by
  have h : toUnipotent R t (lefdr R t - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rwa [map_sub, map_one, sub_eq_zero] at h

/-- The unipotent de Rham logarithm `log^𝔲`. -/
noncomputable def logu (ℓ t : K) : UnipotentPeriods R t :=
  toUnipotent R t (logdr R ℓ t)

/-- The unipotent coaction `𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔲`: the coaction followed by the quotient map on the
second factor. It is a homomorphism of algebras. -/
noncomputable def unipotentCoaction (t : K) :
    Periods.{u, v, u} R K →ₐ[R] Periods.{u, v, u} R K ⊗[R] UnipotentPeriods R t :=
  (Algebra.TensorProduct.map (AlgHom.id R (Periods.{u, v, u} R K)) (toUnipotent R t)).comp
    (coactionAlgHom R K)

/-- **The unipotent coaction on the logarithm**: `Δ log^𝔪 = 1 ⊗ log^𝔲 + log^𝔪 ⊗ 1`. This is
the formula `Δ log z = 1 ⊗ log z + log z ⊗ 1` of the physics literature. -/
theorem unipotentCoaction_logm (ℓ t : K) :
    unipotentCoaction R t (logm R ℓ t) = 1 ⊗ₜ[R] logu R ℓ t + logm R ℓ t ⊗ₜ[R] 1 :=
  map_coaction_logm R (toUnipotent R t) ℓ t (toUnipotent_lefdr R t)

/-- **The unipotent coaction on powers of the logarithm**:
`Δ (log^𝔪)ⁿ = ∑ k, (n choose k) • (log^𝔪)ᵏ ⊗ (log^𝔲)ⁿ⁻ᵏ`. Divided by `n!` this is
`Δ (logⁿ / n!) = ∑ k, (logᵏ / k!) ⊗ (logⁿ⁻ᵏ / (n-k)!)`. -/
theorem unipotentCoaction_logm_pow (ℓ t : K) (n : ℕ) :
    unipotentCoaction R t (logm R ℓ t ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k • ((logm R ℓ t ^ k) ⊗ₜ[R] (logu R ℓ t ^ (n - k))) :=
  map_coaction_logm_pow R (toUnipotent R t) ℓ t (toUnipotent_lefdr R t) n

/-- The Lefschetz period is invariant under the unipotent coaction: `Δ 𝕃^𝔪 = 𝕃^𝔪 ⊗ 1`. This is
the formula `Δ (iπ) = iπ ⊗ 1` of the physics literature. -/
theorem unipotentCoaction_lefm (t : K) :
    unipotentCoaction R t (lefm R t) = lefm R t ⊗ₜ[R] 1 := by
  rw [unipotentCoaction, AlgHom.comp_apply, coactionAlgHom_apply, coaction_lefm,
    Algebra.TensorProduct.map_tmul, toUnipotent_lefdr, AlgHom.id_apply]

end Quotient

end Kummer

end MotivicCoaction
