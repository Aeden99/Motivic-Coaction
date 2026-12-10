/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Sums over the subwords of a word, weighted by the gaps

This file contains the combinatorics behind Goncharov's coproduct on formal iterated integrals,
in a form that does not mention iterated integrals. The coproduct itself is defined in
`MotivicCoaction.Iterated.Basic`.

Let `w = [a₁, …, aₘ]` be a word in an alphabet `S` and let `b : S`. A set of positions
`i₁ < ⋯ < iₚ` of `w` selects the subword `U = [a_{i₁}, …, a_{iₚ}]` and cuts `w` into the `p + 1`
gaps

`g₀ = [a₁, …, a_{i₁ - 1}]`, `g₁ = [a_{i₁ + 1}, …, a_{i₂ - 1}]`, …, `gₚ = [a_{iₚ + 1}, …, aₘ]`.

The gap `g_q` lies between the selected letters `a_{i_q}` and `a_{i_{q + 1}}`, where the last
gap is closed by `b` and the first gap has no selected letter on its left. Given `R`-algebras `M`
and `N` and functions

`f : List S → M`,  `k : List S → S → N`,  `j : S → List S → S → N`,

the gap sum is the element of `M ⊗[R] N`

`gapSum R j b f k w = ∑ f U ⊗ₜ (k g₀ a_{i₁} * j a_{i₁} g₁ a_{i₂} * ⋯ * j a_{iₚ} gₚ b)`,

the sum being over all `2 ^ m` sets of positions (for the empty set the term is `f [] ⊗ₜ k w b`).
It is defined by recursion on `w`: the first letter `x` of `x :: w` is either left in the first
gap or selected, in which case it closes the first gap and the remaining gaps are those of `w`
with `x` on the left,

`gapSum R j b f k (x :: w) = gapSum R j b f (k (x :: ·)) w
  + (1 ⊗ₜ k [] x) * gapSum R j b (f (x :: ·)) (j x) w`.

Goncharov's coproduct of the formal iterated integral `𝕀(a; w; b)` is the gap sum with
`f U = 𝕀(a; U; b)`, `k g r = 𝕀(a; g; r)` and `j l g r = 𝕀(l; g; r)`.

The reason for keeping `f`, `k` and `j` arbitrary is that both iterated coproducts are again gap
sums, with other functions, and that every statement about gap sums can then be proved by a
plain induction on the word in which `f` and `k` vary.

## Main definitions

* `MotivicCoaction.IteratedIntegral.gapSum`: the sum over all subwords of a word described above.
* `MotivicCoaction.IteratedIntegral.gapSum₂`: the analogous sum over pairs of nested subwords
  `T ⊆ U` of a word, with values in `M ⊗[R] (N ⊗[R] N)`.

## Main statements

* `MotivicCoaction.IteratedIntegral.gapSum_add_left`,
  `MotivicCoaction.IteratedIntegral.gapSum_mul_left`,
  `MotivicCoaction.IteratedIntegral.gapSum_add_right`,
  `MotivicCoaction.IteratedIntegral.gapSum_mul_right`: the gap sum is linear in `f` and in `k`.
* `MotivicCoaction.IteratedIntegral.map_gapSum`: algebra homomorphisms can be moved inside a gap
  sum.
* `MotivicCoaction.IteratedIntegral.gapSum_eq_tmul_of_cons_eq_zero`,
  `MotivicCoaction.IteratedIntegral.gapSum_eq_tmul_one`: if `f` vanishes on nonempty words only
  the empty subword contributes, and if `k` and `j` vanish on nonempty gaps only the full subword
  contributes. These are the two counit identities.
* `MotivicCoaction.IteratedIntegral.assoc_gapSum_gapSum`,
  `MotivicCoaction.IteratedIntegral.gapSum_gapSum`: a gap sum whose function `f` is a gap sum,
  and a gap sum whose functions `k` and `j` are gap sums, are both equal to the same sum over
  pairs of nested subwords. This is coassociativity.
-/

@[expose] public section

open scoped TensorProduct

namespace MotivicCoaction

namespace IteratedIntegral

variable (R : Type*) [CommSemiring R] {S : Type*}
  {M : Type*} [Semiring M] [Algebra R M] {N : Type*} [Semiring N] [Algebra R N]

/-- The sum over all subwords `U` of the word `w`, counted by their sets of positions, of
`f U ⊗ₜ (k g₀ r₀ * j l₁ g₁ r₁ * ⋯ * j lₚ gₚ rₚ)`. Here `g₀, …, gₚ` are the gaps into which the
selected letters cut `w`, the letter `r_q` is the selected letter that follows the gap `g_q`,
or `b` for the last gap, and `l_q` is the selected letter that precedes `g_q`. -/
noncomputable def gapSum (j : S → List S → S → N) (b : S) :
    (List S → M) → (List S → S → N) → List S → M ⊗[R] N
  | f, k, [] => f [] ⊗ₜ[R] k [] b
  | f, k, x :: w => gapSum j b f (fun g => k (x :: g)) w +
      (1 ⊗ₜ[R] k [] x) * gapSum j b (fun U => f (x :: U)) (j x) w

section Basic

variable (j : S → List S → S → N) (b : S) (f f' : List S → M) (k k' : List S → S → N)

@[simp]
theorem gapSum_nil : gapSum R j b f k [] = f [] ⊗ₜ[R] k [] b := rfl

/-- The recursion for the gap sum: the first letter either stays in the first gap or is selected
and closes it. -/
theorem gapSum_cons (x : S) (w : List S) :
    gapSum R j b f k (x :: w) = gapSum R j b f (fun g => k (x :: g)) w +
      (1 ⊗ₜ[R] k [] x) * gapSum R j b (fun U => f (x :: U)) (j x) w := rfl

/-- The gap sum is additive in the function `f` of the selected subword. -/
theorem gapSum_add_left (w : List S) :
    gapSum R j b (fun U => f U + f' U) k w = gapSum R j b f k w + gapSum R j b f' k w := by
  induction w generalizing f f' k with
  | nil => simp [TensorProduct.add_tmul]
  | cons x w ih =>
    simp only [gapSum_cons, ih, mul_add]
    abel

/-- A constant left factor of `f` can be taken out of the gap sum. -/
theorem gapSum_mul_left (m : M) (w : List S) :
    gapSum R j b (fun U => m * f U) k w = (m ⊗ₜ[R] 1) * gapSum R j b f k w := by
  induction w generalizing f k with
  | nil => simp
  | cons x w ih =>
    simp only [gapSum_cons, ih, mul_add, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]

/-- The gap sum vanishes if `f` does. -/
theorem gapSum_zero_left (w : List S) : gapSum R j b (fun _ => (0 : M)) k w = 0 := by
  induction w generalizing k with
  | nil => simp
  | cons x w ih => simp only [gapSum_cons, ih, mul_zero, add_zero]

/-- The gap sum is additive in the function `k` of the first gap. -/
theorem gapSum_add_right (w : List S) :
    gapSum R j b f (fun g r => k g r + k' g r) w = gapSum R j b f k w + gapSum R j b f k' w := by
  induction w generalizing f k k' with
  | nil => simp [TensorProduct.tmul_add]
  | cons x w ih =>
    simp only [gapSum_cons, ih, TensorProduct.tmul_add, add_mul]
    abel

/-- A constant left factor of `k` can be taken out of the gap sum. -/
theorem gapSum_mul_right (n : N) (w : List S) :
    gapSum R j b f (fun g r => n * k g r) w = (1 ⊗ₜ[R] n) * gapSum R j b f k w := by
  induction w generalizing f k with
  | nil => simp
  | cons x w ih =>
    simp only [gapSum_cons, ih, mul_add, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]

/-- The gap sum vanishes if `k` does. -/
theorem gapSum_zero_right (w : List S) : gapSum R j b f (fun _ _ => (0 : N)) w = 0 := by
  induction w generalizing f with
  | nil => simp
  | cons x w ih => simp only [gapSum_cons, ih, TensorProduct.tmul_zero, zero_mul, add_zero]

end Basic

section Map

variable {M' : Type*} [Semiring M'] [Algebra R M'] {N' : Type*} [Semiring N'] [Algebra R N']

/-- Algebra homomorphisms on the two tensor factors can be moved inside a gap sum. -/
theorem map_gapSum (φ : M →ₐ[R] M') (ψ : N →ₐ[R] N') (j : S → List S → S → N) (b : S)
    (f : List S → M) (k : List S → S → N) (w : List S) :
    Algebra.TensorProduct.map φ ψ (gapSum R j b f k w) =
      gapSum R (fun l g r => ψ (j l g r)) b (fun U => φ (f U)) (fun g r => ψ (k g r)) w := by
  induction w generalizing f k with
  | nil => simp
  | cons x w ih => simp only [gapSum_cons, map_add, map_mul, ih, Algebra.TensorProduct.map_tmul,
      map_one]

end Map

section Counit

variable (j : S → List S → S → N) (b : S) (f : List S → M) (k : List S → S → N)

/-- If `f` vanishes on all nonempty words, then only the empty subword contributes to the gap
sum, and the whole word is the only gap. -/
theorem gapSum_eq_tmul_of_cons_eq_zero (hf : ∀ x U, f (x :: U) = 0) (w : List S) :
    gapSum R j b f k w = f [] ⊗ₜ[R] k w b := by
  induction w generalizing k with
  | nil => simp
  | cons x w ih => simp only [gapSum_cons, ih, hf, gapSum_zero_left, mul_zero, add_zero]

/-- If `k` and `j` take the value `1` on the empty gap and vanish on all nonempty gaps, then only
the full subword contributes to the gap sum. -/
theorem gapSum_eq_tmul_one (hj₁ : ∀ l r, j l [] r = 1) (hj₀ : ∀ l x g r, j l (x :: g) r = 0)
    (hk₁ : ∀ r, k [] r = 1) (hk₀ : ∀ x g r, k (x :: g) r = 0) (w : List S) :
    gapSum R j b f k w = f w ⊗ₜ[R] 1 := by
  induction w generalizing f k with
  | nil => simp [hk₁]
  | cons x w ih =>
    have hk : (fun g => k (x :: g)) = fun _ _ => (0 : N) := by
      funext g r
      exact hk₀ x g r
    rw [gapSum_cons, hk, gapSum_zero_right, zero_add, hk₁,
      ih (fun U => f (x :: U)) (j x) (hj₁ x) (hj₀ x), ← Algebra.TensorProduct.one_def, one_mul]

end Counit

section Nested

variable (j : S → List S → S → N) (b : S)

/-- The sum over all pairs of nested subwords `T ⊆ U` of the word `w` of
`f T ⊗ₜ (P ⊗ₜ Q)`. Here `Q` is the product over the gaps of `U` in `w`, as in `gapSum`, with `k₂`
for the first gap and `j` for the others, and `P` is the product over the gaps of `T` in `U`,
with `k₁` for the first gap and `j` for the others. Both iterated gap sums are equal to it. -/
noncomputable def gapSum₂ :
    (List S → M) → (List S → S → N) → (List S → S → N) → List S → M ⊗[R] (N ⊗[R] N)
  | f, k₁, k₂, [] => f [] ⊗ₜ[R] (k₁ [] b ⊗ₜ[R] k₂ [] b)
  | f, k₁, k₂, x :: w =>
    gapSum₂ f k₁ (fun g => k₂ (x :: g)) w +
      (1 ⊗ₜ[R] (1 ⊗ₜ[R] k₂ [] x)) * gapSum₂ f (fun g => k₁ (x :: g)) (j x) w +
      (1 ⊗ₜ[R] (k₁ [] x ⊗ₜ[R] k₂ [] x)) * gapSum₂ (fun U => f (x :: U)) (j x) (j x) w

variable (f : List S → M) (k₁ k₂ : List S → S → N)

@[simp]
theorem gapSum₂_nil : gapSum₂ R j b f k₁ k₂ [] = f [] ⊗ₜ[R] (k₁ [] b ⊗ₜ[R] k₂ [] b) := rfl

/-- The recursion for the sum over nested subwords: the first letter is in neither subword, or
in the larger one only, or in both. -/
theorem gapSum₂_cons (x : S) (w : List S) :
    gapSum₂ R j b f k₁ k₂ (x :: w) = gapSum₂ R j b f k₁ (fun g => k₂ (x :: g)) w +
      (1 ⊗ₜ[R] (1 ⊗ₜ[R] k₂ [] x)) * gapSum₂ R j b f (fun g => k₁ (x :: g)) (j x) w +
      (1 ⊗ₜ[R] (k₁ [] x ⊗ₜ[R] k₂ [] x)) * gapSum₂ R j b (fun U => f (x :: U)) (j x) (j x) w :=
  rfl

/-- A gap sum over the subwords `U` of `w`, whose value on `U` is itself a gap sum over the
subwords `T` of `U`, is the sum over the nested pairs `T ⊆ U`. For Goncharov's coproduct `Δ`
this computes `(Δ ⊗ id) ∘ Δ`. -/
theorem assoc_gapSum_gapSum (w : List S) :
    Algebra.TensorProduct.assoc R R R M N N
      (gapSum R j b (fun U => gapSum R j b f k₁ U) k₂ w) = gapSum₂ R j b f k₁ k₂ w := by
  induction w generalizing f k₁ k₂ with
  | nil => simp
  | cons x w ih =>
    simp only [gapSum_cons, gapSum₂_cons, gapSum_add_left, gapSum_mul_left, map_add, map_mul, ih,
      mul_add, Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, add_assoc]

/-- A gap sum over the subwords `T` of `w`, in which the value of every gap is itself a gap sum
over the subwords of that gap, is the sum over the nested pairs `T ⊆ U`, where `U` is the union
of `T` and of the subwords chosen in the gaps. For Goncharov's coproduct `Δ` this computes
`(id ⊗ Δ) ∘ Δ`. -/
theorem gapSum_gapSum (w : List S) :
    gapSum R (fun l g r => gapSum R j r (fun U => j l U r) (j l) g) b f
      (fun g r => gapSum R j r (fun U => k₁ U r) k₂ g) w = gapSum₂ R j b f k₁ k₂ w := by
  induction w generalizing f k₁ k₂ with
  | nil => simp
  | cons x w ih =>
    rw [gapSum_cons, gapSum₂_cons]
    simp only [gapSum_cons, gapSum_nil, gapSum_add_right, gapSum_mul_right, ih, add_assoc]

end Nested

end IteratedIntegral

end MotivicCoaction
