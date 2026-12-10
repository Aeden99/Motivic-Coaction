/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Realization
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The Kummer realization and the coaction on the logarithm

For `x ≠ 0, 1` the relative cohomology `H¹(𝔾ₘ, {1, x})` is an extension

`0 → ℚ(0) → K_x → ℚ(-1) → 0`.

In the de Rham basis `ω₀` (the image of the generator of `ℚ(0)`), `ω₁ = dz / z`, and the basis of
cycles `γ₀` (a path from `1` to `x`), `γ₁` (a loop around `0`), its period matrix is

`P = !![1, log x; 0, 2πi]`,   `P i j = ∫_{γᵢ} ωⱼ`.

This file builds the corresponding Betti–de Rham realization for arbitrary entries `ℓ` (in place
of `log x`) and `t` (in place of `2πi`) in a commutative `R`-algebra `K`, together with the two
morphisms of the extension, and computes the coaction on the formal logarithm

`log^𝔪 = [K_x, γ₀, ω₁]^𝔪`:

`Δ log^𝔪 = 1^𝔪 ⊗ log^𝔡𝔯 + log^𝔪 ⊗ 𝕃^𝔡𝔯`,   `Δ 𝕃^𝔪 = 𝕃^𝔪 ⊗ 𝕃^𝔡𝔯`.

Only the two morphisms `ℚ(0) → K_x` and `K_x → ℚ(-1)` are used. Both are morphisms of mixed Tate
motives, so the same computation is valid for the motivic logarithm in `𝒫^𝔪` of mixed Tate
motives; what is formalized here is its image in the formal periods of realizations.

As a consequence (`Kummer.per_comp_logm`, `Kummer.per_comp_lefm`), twisting the comparison by a
point `d` of the de Rham side moves the two periods by `2πi ↦ λ * 2πi` and `log x ↦ ν + λ * log x`,
with `λ = d (𝕃^𝔡𝔯)` and `ν = d (log^𝔡𝔯)`. This is the affine ambiguity of the logarithm, here read
off from the coaction.

## Main definitions

* `MotivicCoaction.Kummer.unit`, `MotivicCoaction.Kummer.lefschetz`,
  `MotivicCoaction.Kummer.kummer`: the three realizations.
* `MotivicCoaction.Kummer.ofUnit`, `MotivicCoaction.Kummer.toLefschetz`: the two morphisms.
* `MotivicCoaction.Kummer.logm`, `MotivicCoaction.Kummer.lefm`, `MotivicCoaction.Kummer.onem`
  and their de Rham versions `logdr`, `lefdr`, `onedr`.

## Main statements

* `MotivicCoaction.Kummer.per_logm`: the period of `log^𝔪` is `ℓ`.
* `MotivicCoaction.Kummer.coaction_logm`: the coaction on the logarithm.
* `MotivicCoaction.Kummer.comul_logdr`, `MotivicCoaction.Kummer.comul_lefdr`: the coproduct on
  the de Rham side.
* `MotivicCoaction.Kummer.per_comp_logm`: the affine action on the logarithm.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

namespace Kummer

open Realization

universe u v

variable (R : Type u) (K : Type v) [CommRing R] [CommRing K] [Algebra R K]

/-- The unit realization `ℚ(0)`: rank one on both sides, with period `1`. -/
noncomputable abbrev unit : Realization.{u, v, u} R K :=
  ofMatrix R ![![(1 : K)]]

variable {K}

/-- The Lefschetz realization `ℚ(-1)`: rank one on both sides, with period `t`. For `t = 2πi`
this is `H¹(𝔾ₘ)`. -/
noncomputable abbrev lefschetz (t : K) : Realization.{u, v, u} R K :=
  ofMatrix R ![![t]]

/-- The Kummer realization with period matrix `!![1, ℓ; 0, t]`. For `ℓ = log x` and `t = 2πi`
this is `H¹(𝔾ₘ, {1, x})`. -/
noncomputable abbrev kummer (ℓ t : K) : Realization.{u, v, u} R K :=
  ofMatrix R ![![1, ℓ], ![0, t]]

/-- The inclusion `ℚ(0) → K_x` of the unit into the Kummer realization. -/
noncomputable def ofUnit (ℓ t : K) : unit R K ⟶ kummer R ℓ t where
  betti := LinearMap.single R (fun _ : Fin 2 => R) 0 ∘ₗ LinearMap.proj 0
  deRham := LinearMap.single R (fun _ : Fin 2 => R) 0 ∘ₗ LinearMap.proj 0
  period_comp γ ω := by
    simp [matrixPairing_apply, Fin.sum_univ_two, Pi.single_apply]

/-- The projection `K_x → ℚ(-1)` of the Kummer realization onto the Lefschetz realization. -/
noncomputable def toLefschetz (ℓ t : K) : kummer R ℓ t ⟶ lefschetz R t where
  betti := LinearMap.single R (fun _ : Fin 1 => R) 0 ∘ₗ LinearMap.proj 1
  deRham := LinearMap.single R (fun _ : Fin 1 => R) 0 ∘ₗ LinearMap.proj 1
  period_comp γ ω := by
    simp [matrixPairing_apply, Fin.sum_univ_two, Pi.single_apply]

variable (K) in
/-- The formal period `1^𝔪 = [ℚ(0), γ, ω]^𝔪`. -/
noncomputable def onem : Periods.{u, v, u} R K :=
  pm (unit R K) (LinearMap.proj 0) (Pi.single 0 1)

/-- The formal Lefschetz period `𝕃^𝔪 = [ℚ(-1), γ, ω]^𝔪`, whose period is `t` (`= 2πi`). -/
noncomputable def lefm (t : K) : Periods.{u, v, u} R K :=
  pm (lefschetz R t) (LinearMap.proj 0) (Pi.single 0 1)

/-- The formal logarithm `log^𝔪 = [K_x, γ₀, ω₁]^𝔪`, whose period is `ℓ` (`= log x`). -/
noncomputable def logm (ℓ t : K) : Periods.{u, v, u} R K :=
  pm (kummer R ℓ t) (LinearMap.proj 0) (Pi.single 1 1)

variable (K) in
/-- The formal de Rham period `1^𝔡𝔯 = [ℚ(0), ω*, ω]^𝔡𝔯`. -/
noncomputable def onedr : DeRhamPeriods.{u, v, u} R K :=
  pdr (unit R K) (LinearMap.proj 0) (Pi.single 0 1)

/-- The formal de Rham Lefschetz period `𝕃^𝔡𝔯 = [ℚ(-1), ω*, ω]^𝔡𝔯`. -/
noncomputable def lefdr (t : K) : DeRhamPeriods.{u, v, u} R K :=
  pdr (lefschetz R t) (LinearMap.proj 0) (Pi.single 0 1)

/-- The formal de Rham logarithm `log^𝔡𝔯 = [K_x, ω₀*, ω₁]^𝔡𝔯`. -/
noncomputable def logdr (ℓ t : K) : DeRhamPeriods.{u, v, u} R K :=
  pdr (kummer R ℓ t) (LinearMap.proj 0) (Pi.single 1 1)

section Periods

variable (K) in
@[simp]
theorem per_onem : per R K (onem R K) = 1 := by
  simp [onem]

@[simp]
theorem per_lefm (t : K) : per R K (lefm R t) = t := by
  simp [lefm]

/-- The period of the formal logarithm is `ℓ`. -/
@[simp]
theorem per_logm (ℓ t : K) : per R K (logm R ℓ t) = ℓ := by
  simp [logm]

end Periods

section Entries

/-! ### The entries of the two period matrices of the Kummer realization

The relations coming from the two morphisms identify three of the four entries of
`P^𝔪 = !![1^𝔪, log^𝔪; 0, 𝕃^𝔪]` and of `P^𝔡𝔯 = !![1^𝔡𝔯, log^𝔡𝔯; 0, 𝕃^𝔡𝔯]`. -/

theorem pm_kummer_zero_zero (ℓ t : K) :
    pm (kummer R ℓ t) (LinearMap.proj 0) (Pi.single 0 1) = onem R K := by
  have h := pm_comp (ofUnit R ℓ t) (LinearMap.proj 0) (Pi.single 0 1)
  have h₁ : (LinearMap.proj 0 : Dual R (kummer R ℓ t).B) ∘ₗ Hom.betti (ofUnit R ℓ t) =
      LinearMap.proj 0 := by
    ext; simp [ofUnit]
  have h₂ : Hom.deRham (ofUnit R ℓ t) (Pi.single 0 1) = Pi.single 0 1 := by
    simp [ofUnit]
  rw [h₁, h₂] at h
  exact h.symm

theorem pm_kummer_one_zero (ℓ t : K) :
    pm (kummer R ℓ t) (LinearMap.proj 1) (Pi.single 0 1) = 0 := by
  have h := pm_comp (ofUnit R ℓ t) (LinearMap.proj 1) (Pi.single 0 1)
  have h₁ : (LinearMap.proj 1 : Dual R (kummer R ℓ t).B) ∘ₗ Hom.betti (ofUnit R ℓ t) = 0 := by
    ext; simp [ofUnit]
  have h₂ : Hom.deRham (ofUnit R ℓ t) (Pi.single 0 1) = Pi.single 0 1 := by
    simp [ofUnit]
  rw [h₁, h₂, pm_zero_left] at h
  exact h.symm

theorem pm_kummer_one_one (ℓ t : K) :
    pm (kummer R ℓ t) (LinearMap.proj 1) (Pi.single 1 1) = lefm R t := by
  have h := pm_comp (toLefschetz R ℓ t) (LinearMap.proj 0) (Pi.single 1 1)
  have h₁ : (LinearMap.proj 0 : Dual R (lefschetz R t).B) ∘ₗ Hom.betti (toLefschetz R ℓ t) =
      LinearMap.proj 1 := by
    ext; simp [toLefschetz]
  have h₂ : Hom.deRham (toLefschetz R ℓ t) (Pi.single 1 1) = Pi.single 0 1 := by
    simp [toLefschetz]
  rw [h₁, h₂] at h
  exact h

theorem pdr_kummer_zero_zero (ℓ t : K) :
    pdr (kummer R ℓ t) (LinearMap.proj 0) (Pi.single 0 1) = onedr R K := by
  have h := pdr_comp (ofUnit R ℓ t) (LinearMap.proj 0) (Pi.single 0 1)
  have h₁ : (LinearMap.proj 0 : Dual R (kummer R ℓ t).dR) ∘ₗ Hom.deRham (ofUnit R ℓ t) =
      LinearMap.proj 0 := by
    ext; simp [ofUnit]
  have h₂ : Hom.deRham (ofUnit R ℓ t) (Pi.single 0 1) = Pi.single 0 1 := by
    simp [ofUnit]
  rw [h₁, h₂] at h
  exact h.symm

theorem pdr_kummer_one_zero (ℓ t : K) :
    pdr (kummer R ℓ t) (LinearMap.proj 1) (Pi.single 0 1) = 0 := by
  have h := pdr_comp (ofUnit R ℓ t) (LinearMap.proj 1) (Pi.single 0 1)
  have h₁ : (LinearMap.proj 1 : Dual R (kummer R ℓ t).dR) ∘ₗ Hom.deRham (ofUnit R ℓ t) = 0 := by
    ext; simp [ofUnit]
  have h₂ : Hom.deRham (ofUnit R ℓ t) (Pi.single 0 1) = Pi.single 0 1 := by
    simp [ofUnit]
  rw [h₁, h₂, pdr_zero_left] at h
  exact h.symm

theorem pdr_kummer_one_one (ℓ t : K) :
    pdr (kummer R ℓ t) (LinearMap.proj 1) (Pi.single 1 1) = lefdr R t := by
  have h := pdr_comp (toLefschetz R ℓ t) (LinearMap.proj 0) (Pi.single 1 1)
  have h₁ : (LinearMap.proj 0 : Dual R (lefschetz R t).dR) ∘ₗ Hom.deRham (toLefschetz R ℓ t) =
      LinearMap.proj 1 := by
    ext; simp [toLefschetz]
  have h₂ : Hom.deRham (toLefschetz R ℓ t) (Pi.single 1 1) = Pi.single 0 1 := by
    simp [toLefschetz]
  rw [h₁, h₂] at h
  exact h

end Entries

section Coaction

/-- **The coaction on the logarithm**: `Δ log^𝔪 = 1^𝔪 ⊗ log^𝔡𝔯 + log^𝔪 ⊗ 𝕃^𝔡𝔯`. -/
theorem coaction_logm (ℓ t : K) :
    coaction R K (logm R ℓ t) =
      onem R K ⊗ₜ[R] logdr R ℓ t + logm R ℓ t ⊗ₜ[R] lefdr R t := by
  rw [logm, coaction_pm_ofMatrix, Fin.sum_univ_two, pm_kummer_zero_zero, pdr_kummer_one_one]
  rfl

/-- The Lefschetz period is group-like for the coaction: `Δ 𝕃^𝔪 = 𝕃^𝔪 ⊗ 𝕃^𝔡𝔯`. -/
theorem coaction_lefm (t : K) :
    coaction R K (lefm R t) = lefm R t ⊗ₜ[R] lefdr R t := by
  rw [lefm, coaction_pm_ofMatrix, Fin.sum_univ_one]
  rfl

variable (K) in
/-- `Δ 1^𝔪 = 1^𝔪 ⊗ 1^𝔡𝔯`. -/
theorem coaction_onem : coaction R K (onem R K) = onem R K ⊗ₜ[R] onedr R K := by
  rw [onem, coaction_pm_ofMatrix, Fin.sum_univ_one]
  rfl

/-- The coproduct of the de Rham logarithm: `Δ log^𝔡𝔯 = 1^𝔡𝔯 ⊗ log^𝔡𝔯 + log^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`. -/
theorem comul_logdr (ℓ t : K) :
    Coalgebra.comul (R := R) (logdr R ℓ t) =
      onedr R K ⊗ₜ[R] logdr R ℓ t + logdr R ℓ t ⊗ₜ[R] lefdr R t := by
  rw [logdr, comul_pdr_ofMatrix, Fin.sum_univ_two, pdr_kummer_zero_zero, pdr_kummer_one_one]

/-- The de Rham Lefschetz period is group-like: `Δ 𝕃^𝔡𝔯 = 𝕃^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`. -/
theorem comul_lefdr (t : K) :
    Coalgebra.comul (R := R) (lefdr R t) = lefdr R t ⊗ₜ[R] lefdr R t := by
  rw [lefdr, comul_pdr_ofMatrix, Fin.sum_univ_one]

@[simp]
theorem counit_logdr (ℓ t : K) : Coalgebra.counit (R := R) (logdr R ℓ t) = 0 := by
  simp [logdr]

@[simp]
theorem counit_lefdr (t : K) : Coalgebra.counit (R := R) (lefdr R t) = 1 := by
  simp [lefdr]

variable (K) in
@[simp]
theorem counit_onedr : Coalgebra.counit (R := R) (onedr R K) = 1 := by
  simp [onedr]

end Coaction

section Twist

/-- **The affine action on the logarithm.** Twisting the period comparison by a point `d` of the
de Rham side changes the period of the logarithm from `ℓ` to `ν + ℓ * λ`, where
`ν = d (log^𝔡𝔯)` and `λ = d (𝕃^𝔡𝔯)`. -/
theorem per_comp_logm (d : Comparison (deRhamFibre.{u, v, u} R K) (deRhamFibre R K) K)
    (ℓ t : K) :
    ((comparison R K).comp d).per (logm R ℓ t) =
      d.per (logdr R ℓ t) + ℓ * d.per (lefdr R t) := by
  rw [per_comp_apply, coaction_logm, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, per_onem, per_logm, one_mul]

/-- Twisting the period comparison by a point `d` of the de Rham side multiplies the period `t`
of the Lefschetz period by `λ = d (𝕃^𝔡𝔯)`. -/
theorem per_comp_lefm (d : Comparison (deRhamFibre.{u, v, u} R K) (deRhamFibre R K) K) (t : K) :
    ((comparison R K).comp d).per (lefm R t) = t * d.per (lefdr R t) := by
  rw [per_comp_apply, coaction_lefm, TensorProduct.map_tmul, LinearMap.mul'_apply, per_lefm]

end Twist

end Kummer

end MotivicCoaction
