/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Examples.Kummer
public import MotivicCoaction.Perfect.SingleValued
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The Kummer periods are integrals

In `MotivicCoaction.Examples.Kummer` the period matrix of `H¹(𝔾ₘ, {1, x})` is the matrix
`!![1, ℓ; 0, t]` with parameters `ℓ` and `t`. This file computes the matrix by integration, for
a real number `x > 0` with `x ≠ 1`, and identifies it with `!![1, log x; 0, 2πi]`.

The two cycles are the segment `γ₀` from `1` to `x`, a relative cycle, and the unit circle `γ₁`,
a loop around `0`. The two forms are the exact form `ω₀ = dz / (x - 1)` and `ω₁ = dz / z`. The
segment lies on the positive real axis, where the line integral of a form `f(z) dz` is the real
integral `∫₁ˣ f(t) dt`. So the period matrix, rows indexed by cycles and columns by forms, is

`∫_{γ₀} ω₀ = ∫₁ˣ dt / (x - 1) = 1`,   `∫_{γ₀} ω₁ = ∫₁ˣ dt / t = log x`,
`∫_{γ₁} ω₀ = ∮ dz / (x - 1) = 0`,   `∫_{γ₁} ω₁ = ∮ dz / z = 2πi`.

The integrals are those of Mathlib: `integral_inv_of_pos` for the logarithm and
`circleIntegral.integral_sub_inv_of_mem_ball` for `2πi`.

What is proved here is the computation of the four numbers. That the two cycles form a basis of
`H₁(𝔾ₘ, {1, x})` and the two forms a basis of the relative algebraic de Rham cohomology is not
formalized, since neither homology group exists in Mathlib in this form.

## Main statements

* `MotivicCoaction.KummerIntegrals.periodMatrix_eq`: the matrix of integrals is
  `!![1, log x; 0, 2πi]`.
* `MotivicCoaction.KummerIntegrals.kummerIntegral_eq`: the realization with that matrix is the
  Kummer realization of `MotivicCoaction.Examples.Kummer` with `ℓ = log x` and `t = 2πi`.
* `MotivicCoaction.KummerIntegrals.per_logm_eq_integral`,
  `MotivicCoaction.KummerIntegrals.per_lefm_eq_circleIntegral`: the periods of the formal
  logarithm and of the formal Lefschetz period are `∫₁ˣ dt / t` and `∮ dz / z`.
* `MotivicCoaction.KummerIntegrals.sv_logdr_eq_integral`: the single-valued period of the formal
  de Rham logarithm is `2 ∫₁ˣ dt / t = log x²`.
-/

@[expose] public section

open Complex MeasureTheory

open scoped Real

namespace MotivicCoaction

open Realization

namespace KummerIntegrals

/-- The integral of `dt / t` along the segment from `1` to `x` is `log x`, for `x > 0`. -/
theorem integral_inv_eq_log {x : ℝ} (hx : 0 < x) : ∫ t in (1 : ℝ)..x, t⁻¹ = Real.log x := by
  rw [integral_inv_of_pos one_pos hx, div_one]

/-- The integral of `dz / z` around the unit circle is `2πi`. -/
theorem circleIntegral_inv : ∮ z in C(0, 1), z⁻¹ = 2 * π * I := by
  have h := circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := 1) (by simp)
  simpa using h

/-- The integral of the constant form `dt / (x - 1)` along the segment from `1` to `x` is `1`. -/
theorem integral_const_inv_sub_one {x : ℝ} (hx : x ≠ 1) : ∫ _ in (1 : ℝ)..x, (x - 1)⁻¹ = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hx)]

/-- The integral of a constant multiple of `dz` around the unit circle is `0`: the form is
exact. -/
theorem circleIntegral_const (a : ℂ) : ∮ _ in C(0, 1), a = 0 := by
  have h := circleIntegral.integral_sub_zpow_of_ne (n := 0) (by norm_num) 0 0 1
  simp only [zpow_zero] at h
  have h' := circleIntegral.integral_const_mul a (fun _ => (1 : ℂ)) 0 1
  simpa [h] using h'

/-- **The period matrix of `H¹(𝔾ₘ, {1, x})` computed by integration.** The rows are the cycles,
the segment from `1` to `x` and the unit circle; the columns are the forms, the exact form
`dz / (x - 1)` and `dz / z`. -/
noncomputable def periodMatrix (x : ℝ) : Fin 2 → Fin 2 → ℂ :=
  ![![((∫ _ in (1 : ℝ)..x, (x - 1)⁻¹ : ℝ) : ℂ), ((∫ t in (1 : ℝ)..x, t⁻¹ : ℝ) : ℂ)],
    ![∮ _ in C(0, 1), ((x : ℂ) - 1)⁻¹, ∮ z in C(0, 1), z⁻¹]]

/-- **The matrix of integrals is the Kummer period matrix** `!![1, log x; 0, 2πi]`, for `x > 0`
and `x ≠ 1`. -/
theorem periodMatrix_eq {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    periodMatrix x = ![![1, (Real.log x : ℂ)], ![0, 2 * π * I]] := by
  rw [periodMatrix, integral_const_inv_sub_one hx1, integral_inv_eq_log hx, circleIntegral_const,
    circleIntegral_inv, Complex.ofReal_one]

/-- The realization whose period matrix is computed by integration. -/
noncomputable abbrev kummerIntegral (x : ℝ) : Realization ℚ ℂ :=
  ofMatrix ℚ (periodMatrix x)

/-- **The realization of integrals is the Kummer realization** with `ℓ = log x` and `t = 2πi`. -/
theorem kummerIntegral_eq {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    kummerIntegral x = Kummer.kummer ℚ (Real.log x : ℂ) (2 * π * I) := by
  rw [kummerIntegral, periodMatrix_eq hx hx1]

/-- The formal period `[K_x, γ₀, ω₁]^𝔪` of the realization of integrals is the formal logarithm
of `MotivicCoaction.Examples.Kummer`. -/
theorem pm_kummerIntegral_eq_logm {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    pm (kummerIntegral x) (LinearMap.proj 0) (Pi.single 1 1) =
      Kummer.logm ℚ (Real.log x : ℂ) (2 * π * I) := by
  change pm (ofMatrix ℚ (periodMatrix x)) (LinearMap.proj 0) (Pi.single 1 1) = _
  rw [periodMatrix_eq hx hx1]
  rfl

/-- **The period of the formal logarithm is the integral of `dz / z` along the segment from `1`
to `x`.** -/
theorem per_logm_eq_integral {x : ℝ} (hx : 0 < x) :
    per ℚ ℂ (Kummer.logm ℚ (Real.log x : ℂ) (2 * π * I)) =
      ((∫ t in (1 : ℝ)..x, t⁻¹ : ℝ) : ℂ) := by
  rw [Kummer.per_logm, integral_inv_eq_log hx]

/-- **The period of the formal Lefschetz period is the integral of `dz / z` around the unit
circle.** -/
theorem per_lefm_eq_circleIntegral :
    per ℚ ℂ (Kummer.lefm ℚ (2 * π * I)) = ∮ z in C(0, 1), z⁻¹ := by
  rw [Kummer.per_lefm, circleIntegral_inv]

/-- **The single-valued period of the formal de Rham logarithm** of the perfect Kummer realization
whose periods are computed by integration is `2 ∫₁ˣ dt / t`, which is `log x²`. -/
theorem sv_logdr_eq_integral (x : ℝ) :
    PerfectRealization.sv PerfectKummer.complexConj
        (PerfectKummer.logdr ℚ ((∫ t in (1 : ℝ)..x, t⁻¹ : ℝ) : ℂ) PerfectKummer.twoPiI) =
      2 * ((∫ t in (1 : ℝ)..x, t⁻¹ : ℝ) : ℂ) := by
  rw [PerfectKummer.sv_logdr ℚ PerfectKummer.complexConj _ PerfectKummer.twoPiI
    PerfectKummer.complexConj_twoPiI, PerfectKummer.complexConj_apply, Complex.conj_ofReal]
  ring

/-- The single-valued logarithm for `x > 0`: `sv log^𝔡𝔯 = log x²`. -/
theorem sv_logdr_eq_log_sq {x : ℝ} (hx : 0 < x) :
    PerfectRealization.sv PerfectKummer.complexConj
        (PerfectKummer.logdr ℚ ((∫ t in (1 : ℝ)..x, t⁻¹ : ℝ) : ℂ) PerfectKummer.twoPiI) =
      (Real.log (x ^ 2) : ℂ) := by
  rw [sv_logdr_eq_integral, integral_inv_eq_log hx, Real.log_pow]
  push_cast
  ring

end KummerIntegrals

end MotivicCoaction
