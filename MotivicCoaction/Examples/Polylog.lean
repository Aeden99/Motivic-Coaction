/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Shuffle.Hopf

/-!
# The words of the classical polylogarithms

On the projective line minus `0`, `1` and `∞`, iterated integrals of the two forms
`ω₀ = dz / z` and `ω₁ = dz / (1 - z)` along a path from `0` to `z` are indexed by words in two
letters. They multiply by the shuffle product, and the unipotent coaction on them is
deconcatenation of words. The classical polylogarithms are among them:

`logᵏ z / k!` is the word `ω₀ ⋯ ω₀` (`k` letters),
`Li_{n+1} z` is the word `ω₁ ω₀ ⋯ ω₀` (`n` letters `ω₀`),

where a word is read with the innermost integration first, so that
`Li₁ z = ∫₀ᶻ dt / (1 - t) = -log (1 - z)` and `Li_{n+1} z = ∫₀ᶻ Li_n t * dt / t`.

This file works in the shuffle Hopf algebra `MotivicCoaction.ShuffleAlgebra R X` on an
arbitrary alphabet `X` with two chosen letters `a` (for `ω₀`) and `b` (for `ω₁`), and computes
the coproduct of these two families of words. With the reading above, deconcatenation into a
prefix and a suffix puts the inner part of an iterated integral in the first factor and the
outer part in the second. The outer part is the one a derivative acts on, and it stands on the
right, in agreement with the convention of this library that the de Rham factor is the second
one. The result is

`Δ Li_{n+1} = 1 ⊗ Li_{n+1} + ∑ k ∈ {0, …, n}, Li_{n+1-k} ⊗ logᵏ / k!`,

that is, `Δ Liₙ = 1 ⊗ Liₙ + Liₙ ⊗ 1 + ∑ k ∈ {1, …, n-1}, Li_{n-k} ⊗ logᵏ / k!`, the formula
for the coaction on the classical polylogarithms used in the physics literature.

Only words are treated here. That these words are the unipotent de Rham periods attached to the
functions named above is the standard dictionary and is not formalized: it needs the de Rham
fundamental groupoid of the punctured line, with a tangential base point at `0`.

## Main definitions

* `MotivicCoaction.ShuffleAlgebra.logWord R a k`: the word `aᵏ`, standing for `logᵏ / k!`.
* `MotivicCoaction.ShuffleAlgebra.liWord R a b n`: the word `b aⁿ`, standing for `Li_{n+1}`.

## Main statements

* `MotivicCoaction.ShuffleAlgebra.of_singleton_pow_eq_logWord`: `(log)ⁿ = n! • (logⁿ / n!)`
  for the shuffle product.
* `MotivicCoaction.ShuffleAlgebra.comul_logWord`: the divided powers of the logarithm form a
  divided power sequence, `Δ (logⁿ / n!) = ∑ k, (logᵏ / k!) ⊗ (logⁿ⁻ᵏ / (n - k)!)`.
* `MotivicCoaction.ShuffleAlgebra.comul_liWord`: the coproduct of the classical polylogarithms.
* `MotivicCoaction.ShuffleAlgebra.of_singleton_mul_liWord`: the shuffle product of the logarithm
  with a classical polylogarithm.
* `MotivicCoaction.ShuffleAlgebra.antipode_logWord`,
  `MotivicCoaction.ShuffleAlgebra.antipode_liWord`: the antipode on these words.
-/

@[expose] public section

open scoped TensorProduct

open Coalgebra

namespace MotivicCoaction

namespace ShuffleAlgebra

variable (R : Type*) [CommRing R] {X : Type*}

/-- The word `aᵏ`. When `a` stands for the form `dz / z` it is the divided power `logᵏ z / k!`
of the logarithm. -/
noncomputable def logWord (a : X) (k : ℕ) : ShuffleAlgebra R X :=
  of R (List.replicate k a)

/-- The word `b aⁿ`. When `a` stands for `dz / z` and `b` for `dz / (1 - z)`, and words are read
with the innermost integration first, it is the classical polylogarithm `Li_{n+1} z`. -/
noncomputable def liWord (a b : X) (n : ℕ) : ShuffleAlgebra R X :=
  of R (b :: List.replicate n a)

@[simp]
theorem logWord_zero (a : X) : logWord R a 0 = 1 :=
  rfl

theorem logWord_one (a : X) : logWord R a 1 = of R [a] :=
  rfl

theorem liWord_zero (a b : X) : liWord R a b 0 = of R [b] :=
  rfl

/-- The word of `Li_{n+1}` is obtained from the word of `logⁿ / n!` by putting the letter `b`
in front. -/
theorem cons_logWord (a b : X) (n : ℕ) : cons b (logWord R a n) = liWord R a b n := by
  rw [logWord, cons_of, liWord]

/-- The `n`-th shuffle power of the one-letter word `a` is `n!` times the word `aⁿ`: the
shuffle power `(log z)ⁿ` is `n!` times the divided power. -/
theorem of_singleton_pow_eq_logWord (a : X) (n : ℕ) :
    of R [a] ^ n = n.factorial • logWord R a n :=
  of_singleton_pow a n

/-- **The divided powers of the logarithm form a divided power sequence**:
`Δ (logⁿ / n!) = ∑ k, (logᵏ / k!) ⊗ (logⁿ⁻ᵏ / (n - k)!)`. -/
theorem comul_logWord (a : X) (n : ℕ) :
    comul (logWord R a n) =
      ∑ k ∈ Finset.range (n + 1), logWord R a k ⊗ₜ[R] logWord R a (n - k) := by
  rw [logWord, comul_of, List.length_replicate]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [List.take_replicate, List.drop_replicate,
    min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rfl

/-- **The coproduct of the classical polylogarithms**:
`Δ Li_{n+1} = 1 ⊗ Li_{n+1} + ∑ k ∈ {0, …, n}, Li_{n+1-k} ⊗ logᵏ / k!`. The term `k = 0` is
`Li_{n+1} ⊗ 1`. -/
theorem comul_liWord (a b : X) (n : ℕ) :
    comul (liWord R a b n) =
      1 ⊗ₜ[R] liWord R a b n +
        ∑ k ∈ Finset.range (n + 1), liWord R a b (n - k) ⊗ₜ[R] logWord R a k := by
  have h : comul (liWord R a b n) =
      1 ⊗ₜ[R] liWord R a b n +
        (cons b).rTensor (ShuffleAlgebra R X) (comul (logWord R a n)) :=
    comul_of_cons b (List.replicate n a)
  rw [h, comul_logWord, map_sum, ← Finset.sum_flip]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [LinearMap.rTensor_tmul, cons_logWord, Nat.sub_sub_self hk']

/-- The coproduct of the dilogarithm: `Δ Li₂ = 1 ⊗ Li₂ + Li₂ ⊗ 1 + Li₁ ⊗ log`. -/
theorem comul_liWord_one (a b : X) :
    comul (liWord R a b 1) =
      1 ⊗ₜ[R] liWord R a b 1 + liWord R a b 1 ⊗ₜ[R] 1 + of R [b] ⊗ₜ[R] of R [a] := by
  rw [comul_liWord, Finset.sum_range_succ, Finset.sum_range_one, add_assoc]
  rfl

/-- **The shuffle product of the logarithm with a classical polylogarithm**:
`a ⧢ b aⁿ = a b aⁿ + (n + 1) • b aⁿ⁺¹`. The second term is `(n + 1) • Li_{n+2}`. -/
theorem of_singleton_mul_liWord (a b : X) (n : ℕ) :
    of R [a] * liWord R a b n =
      of R (a :: b :: List.replicate n a) + (n + 1) • liWord R a b (n + 1) := by
  have h₁ : of R [a] = cons a (1 : ShuffleAlgebra R X) := by rw [one_def, cons_of]
  have h₂ : ∀ k, liWord R a b k = cons b (of R (List.replicate k a)) := fun k => by
    rw [liWord, cons_of]
  rw [h₂ n, h₁, cons_mul_cons, one_mul, ← h₁, of_singleton_mul_of_replicate, map_nsmul, ← h₂,
    ← h₂, liWord, cons_of]

/-- The antipode on the divided powers of the logarithm: `S (logⁿ / n!) = (-1)ⁿ logⁿ / n!`. -/
theorem antipode_logWord (a : X) (n : ℕ) :
    HopfAlgebraStruct.antipode R (logWord R a n) = (-1 : R) ^ n • logWord R a n := by
  rw [logWord, antipode_of, List.length_replicate, List.reverse_replicate]

/-- The antipode on the word of a classical polylogarithm: the reversed word `aⁿ b`, with the
sign `(-1)ⁿ⁺¹`. -/
theorem antipode_liWord (a b : X) (n : ℕ) :
    HopfAlgebraStruct.antipode R (liWord R a b n) =
      (-1 : R) ^ (n + 1) • of R (List.replicate n a ++ [b]) := by
  rw [liWord, antipode_of, List.length_cons, List.length_replicate, List.reverse_cons,
    List.reverse_replicate]

end ShuffleAlgebra

end MotivicCoaction
