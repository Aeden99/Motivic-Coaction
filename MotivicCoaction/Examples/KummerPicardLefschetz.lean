/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.PicardLefschetz
public import MotivicCoaction.Examples.KummerMonodromy

/-!
# The discontinuity of the logarithm is of Picard–Lefschetz type

On the Kummer diagram `ℚ(0) → K_x → ℚ(-1)` the variation of the monodromy around `x = 0`
(`MotivicCoaction.Kummer.variation`) sends the path `γ₀` from `1` to `x` to the loop `γ₁` and the
loop to `0`. So `γ ∘ N = γ(e₀) • γ₁` on `K_x`: the variation has Picard–Lefschetz type, with the
loop as vanishing cycle and the coefficient of the path as intersection number. On the two rank
one objects the variation is zero.

The general statements of `MotivicCoaction.PicardLefschetz` then give the discontinuity of every
generator of the diagram at once: `Disc [K_x, γ, ω] = γ(e₀) • [K_x, γ₁, ω]`.

## Main statements

* `MotivicCoaction.Kummer.isPicardLefschetz_variation`: the variation has Picard–Lefschetz type.
* `MotivicCoaction.Kummer.disc_mk_kummer`: the discontinuity of any generator at `K_x`.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

namespace Kummer

open Realization

universe u v

variable (R : Type u) {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

/-- The vanishing cycles of the Kummer diagram: the loop `γ₁` at `K_x`, and `0` at the two rank one
objects. -/
noncomputable def vanishingCycle (ℓ t : K) : ∀ X : Vertex, Dual R ((bettiD R ℓ t).obj X)
  | .unit => 0
  | .kummer => (LinearMap.proj 1 : (Fin 2 → R) →ₗ[R] R)
  | .lefschetz => 0

/-- The intersection numbers with the vanishing cycle: the coefficient `γ(e₀)` of the path at
`K_x`, and `0` at the two rank one objects. -/
noncomputable def intersection (ℓ t : K) : ∀ X : Vertex, Dual R ((bettiD R ℓ t).obj X) →ₗ[R] R
  | .unit => 0
  | .kummer => Dual.eval R (Fin 2 → R) (Pi.single 0 1)
  | .lefschetz => 0

/-- **The variation of the monodromy around `0` has Picard–Lefschetz type**, with the loop as
vanishing cycle. -/
theorem isPicardLefschetz_variation (ℓ t : K) :
    (variation R ℓ t).IsPicardLefschetz (vanishingCycle R ℓ t) (intersection R ℓ t) := by
  intro X γ
  cases X with
  | unit =>
    change γ ∘ₗ (0 : (Fin 1 → R) →ₗ[R] (Fin 1 → R)) = (0 : R) • (0 : (Fin 1 → R) →ₗ[R] R)
    simp
  | lefschetz =>
    change γ ∘ₗ (0 : (Fin 1 → R) →ₗ[R] (Fin 1 → R)) = (0 : R) • (0 : (Fin 1 → R) →ₗ[R] R)
    simp
  | kummer =>
    change γ ∘ₗ (LinearMap.single R (fun _ : Fin 2 => R) 0 ∘ₗ LinearMap.proj 1) =
      γ (Pi.single 0 1) • (LinearMap.proj 1 : (Fin 2 → R) →ₗ[R] R)
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.proj_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- **The discontinuity of any generator at `K_x`**: `Disc [K_x, γ, ω] = γ(e₀) • [K_x, γ₁, ω]`,
the intersection number of `γ` with the loop times the period over the loop. -/
theorem disc_mk_kummer (ℓ t : K) (γ : Dual R (Fin 2 → R)) (ω : Fin 2 → R) :
    disc R ℓ t (MatrixCoeff.mk (bettiD R ℓ t) (deRhamD R ℓ t) Vertex.kummer γ ω) =
      γ (Pi.single 0 1) •
        MatrixCoeff.mk (bettiD R ℓ t) (deRhamD R ℓ t) Vertex.kummer (LinearMap.proj 1) ω :=
  (isPicardLefschetz_variation R ℓ t).mapLeft_mk (deRhamD R ℓ t) Vertex.kummer γ ω

end Kummer

end MotivicCoaction
