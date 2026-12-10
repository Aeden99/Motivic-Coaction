/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Shuffle.Coalgebra
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Coalgebra.Primitive

/-!
# The shuffle bialgebra

The shuffle product and the deconcatenation coproduct on `ShuffleAlgebra R X` are compatible:
the coproduct and the counit are algebra homomorphisms,

`Δ (p * q) = Δ p * Δ q`,  `ε (p * q) = ε p * ε q`,

so the shuffle algebra is a commutative bialgebra. In terms of words, cutting a shuffle of `u`
and `v` in two is the same as shuffling a cut of `u` with a cut of `v`.

The proof is an induction on the two words, from the recursions
`a p * b q = a (p * b q) + b (a p * q)` and `Δ (a p) = 1 ⊗ a p + (a ⊗ 1) Δ p`.

## Main definitions

* `MotivicCoaction.ShuffleAlgebra.instBialgebra`: the bialgebra structure on the shuffle algebra.

## Main statements

* `MotivicCoaction.ShuffleAlgebra.comul_of_mul_of`: the coproduct is multiplicative on words.
* `MotivicCoaction.ShuffleAlgebra.counit_of_mul_of`: the counit is multiplicative on words.
* `MotivicCoaction.ShuffleAlgebra.isPrimitiveElem_of_singleton`: one-letter words are primitive.
-/

@[expose] public section

open scoped TensorProduct

open Coalgebra

namespace MotivicCoaction

namespace ShuffleAlgebra

variable {R : Type*} [CommSemiring R] {X : Type*}

/-- The counit is multiplicative on words: a shuffle of two words is empty only if both are. -/
theorem counit_of_mul_of (u v : List X) :
    counit (R := R) (of R u * of R v) = counit (of R u) * counit (of R v) := by
  cases u with
  | nil => rw [of_nil, one_mul, counit_one, one_mul]
  | cons a u =>
    cases v with
    | nil => rw [of_nil, mul_one, counit_one, mul_one]
    | cons b v =>
      rw [of_cons a u, of_cons b v, cons_mul_cons, map_add, counit_cons, counit_cons, counit_cons,
        add_zero, zero_mul]

/-- Prepending a letter to the first tensor factor commutes with right multiplication by an
element of the second tensor factor. -/
theorem rTensor_cons_mul_one_tmul (a : X) (P : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X)
    (q : ShuffleAlgebra R X) :
    (cons a).rTensor (ShuffleAlgebra R X) (P * (1 ⊗ₜ[R] q)) =
      (cons a).rTensor (ShuffleAlgebra R X) P * (1 ⊗ₜ[R] q) := by
  induction P with
  | tmul x y => simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add P₁ P₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]

/-- Prepending a letter to the first tensor factor commutes with left multiplication by an
element of the second tensor factor. -/
theorem rTensor_cons_one_tmul_mul (b : X) (q : ShuffleAlgebra R X)
    (P : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X) :
    (cons b).rTensor (ShuffleAlgebra R X) ((1 ⊗ₜ[R] q) * P) =
      (1 ⊗ₜ[R] q) * (cons b).rTensor (ShuffleAlgebra R X) P := by
  induction P with
  | tmul x y => simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add P₁ P₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]

/-- The recursion `a p * b q = a (p * b q) + b (a p * q)` of the shuffle product, in the first
factor of a tensor square. -/
theorem rTensor_cons_mul_rTensor_cons (a b : X)
    (P Q : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X) :
    (cons a).rTensor (ShuffleAlgebra R X) P * (cons b).rTensor (ShuffleAlgebra R X) Q =
      (cons a).rTensor (ShuffleAlgebra R X) (P * (cons b).rTensor (ShuffleAlgebra R X) Q) +
        (cons b).rTensor (ShuffleAlgebra R X) ((cons a).rTensor (ShuffleAlgebra R X) P * Q) := by
  induction P with
  | tmul x y =>
    induction Q with
    | tmul x' y' =>
      simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, cons_mul_cons,
        TensorProduct.add_tmul]
    | add Q₁ Q₂ h₁ h₂ =>
      simp only [mul_add, map_add, h₁, h₂]
      abel
  | add P₁ P₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂]
    abel

/-- The deconcatenation coproduct is multiplicative on words: the cuts of the shuffles of `u`
and `v` are the shuffles of the cuts of `u` with the cuts of `v`. -/
theorem comul_of_mul_of (u v : List X) :
    comul (R := R) (of R u * of R v) = comul (R := R) (of R u) * comul (R := R) (of R v) := by
  induction u generalizing v with
  | nil => rw [of_nil, one_mul, comul_one, ← Algebra.TensorProduct.one_def, one_mul]
  | cons a u ihu =>
    induction v with
    | nil => rw [of_nil, mul_one, comul_one, ← Algebra.TensorProduct.one_def, mul_one]
    | cons b v ihv =>
      have h₁ := ihu (b :: v)
      rw [of_cons b v] at h₁
      rw [of_cons a u] at ihv
      rw [of_cons a u, of_cons b v]
      generalize of R u = x at h₁ ihv ⊢
      generalize of R v = y at h₁ ihv ⊢
      rw [cons_mul_cons, map_add, comul_cons a (x * cons b y), comul_cons b (cons a x * y), h₁,
        ihv, comul_cons a x, comul_cons b y]
      simp only [mul_add, add_mul, map_add, rTensor_cons_mul_one_tmul, rTensor_cons_one_tmul_mul,
        rTensor_cons_mul_rTensor_cons, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        cons_mul_cons, TensorProduct.tmul_add]
      abel

/-- The shuffle algebra, with the shuffle product and the deconcatenation coproduct, is a
bialgebra. -/
noncomputable instance instBialgebra : Bialgebra R (ShuffleAlgebra R X) where
  counit_one := counit_one
  mul_compr₂_counit := hom_ext fun u => hom_ext fun v => counit_of_mul_of u v
  comul_one := comul_one.trans Algebra.TensorProduct.one_def.symm
  mul_compr₂_comul := hom_ext fun u => hom_ext fun v => comul_of_mul_of u v

/-- The coproduct of a one-letter word. -/
theorem comul_of_singleton (x : X) :
    comul (of R [x]) = 1 ⊗ₜ[R] of R [x] + of R [x] ⊗ₜ[R] 1 := by
  rw [comul_of_cons, of_nil, comul_one, LinearMap.rTensor_tmul, ← of_nil (R := R), cons_of]

/-- Every one-letter word is a primitive element of the shuffle bialgebra. (Mathlib's
`Bialgebra.IsPrimitiveElem R a` unfolds to this statement.) -/
theorem isPrimitiveElem_of_singleton (x : X) : IsSkewPrimitiveElem R 1 1 (of R [x]) :=
  ⟨counit_of_cons x [], comul_of_singleton x⟩

end ShuffleAlgebra

end MotivicCoaction
