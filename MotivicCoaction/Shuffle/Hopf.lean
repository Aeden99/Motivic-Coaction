/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Shuffle.Bialgebra
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The shuffle Hopf algebra

The shuffle bialgebra `ShuffleAlgebra R X` over a commutative ring `R` is a Hopf algebra. Its
antipode reverses a word and multiplies it by the sign of its length,

`S w = (-1) ^ |w| • w̄`.

For iterated integrals this is the reversal of paths, `∫_{γ⁻¹} w = (-1) ^ |w| ∫_γ w̄`.

The first antipode axiom `∑ S u * v = ε w`, the sum being over the cuts `w = u ++ v`, is proved
by a telescoping induction on `w`, for which the statement is generalized to the maps
`u ↦ (-1) ^ |u| • (ū ++ r)`. The second axiom follows from the first one because `S` is an
involutive algebra homomorphism. That `S` is multiplicative comes from the fact that the shuffle
product can also be computed from the last letters,
`p a * q b = (p * q b) a + (p a * q) b` (`ShuffleAlgebra.snoc_mul_snoc`).

## Main definitions

* `MotivicCoaction.ShuffleAlgebra.snoc a`: the linear map that appends the letter `a`.
* `MotivicCoaction.ShuffleAlgebra.reverseAppend c r`: the linear map `u ↦ c ^ |u| • (ū ++ r)`.
* `MotivicCoaction.ShuffleAlgebra.scaledReverse c`: the algebra endomorphism `w ↦ c ^ |w| • w̄`.
* `MotivicCoaction.ShuffleAlgebra.reverse`: reversal of words, an algebra automorphism.
* `MotivicCoaction.ShuffleAlgebra.instHopfAlgebra`: the Hopf algebra structure.

## Main statements

* `MotivicCoaction.ShuffleAlgebra.snoc_mul_snoc`: the recursion for the shuffle product from the
  last letters.
* `MotivicCoaction.ShuffleAlgebra.antipode_of`: the antipode on words.
* `MotivicCoaction.ShuffleAlgebra.antipode_mul`, `MotivicCoaction.ShuffleAlgebra.antipode_antipode`:
  the antipode is multiplicative and an involution.
-/

@[expose] public section

open scoped TensorProduct

open Coalgebra

namespace MotivicCoaction

namespace ShuffleAlgebra

section Semiring

variable {R : Type*} [CommSemiring R] {X : Type*}

/-- Appending the letter `a` to every word, as a linear endomorphism of the shuffle algebra. -/
noncomputable def snoc (a : X) : ShuffleAlgebra R X →ₗ[R] ShuffleAlgebra R X :=
  lift fun w => of R (w ++ [a])

@[simp]
theorem snoc_of (a : X) (w : List X) : snoc a (of R w) = of R (w ++ [a]) :=
  lift_of _ w

theorem snoc_one (a : X) : snoc a (1 : ShuffleAlgebra R X) = cons a 1 := by
  rw [← of_nil, snoc_of, cons_of, List.nil_append]

/-- Appending a letter commutes with prepending a letter. -/
theorem snoc_cons (a c : X) (p : ShuffleAlgebra R X) : snoc a (cons c p) = cons c (snoc a p) := by
  induction p using induction_on with
  | of w => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | smul r p h => simp only [map_smul, h]

theorem snoc_of_mul_snoc_of (a b : X) (u v : List X) :
    snoc a (of R u) * snoc b (of R v) =
      snoc a (of R u * snoc b (of R v)) + snoc b (snoc a (of R u) * of R v) := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil =>
      simp only [of_nil, one_mul, mul_one, snoc_one, snoc_cons, cons_mul_cons]
      abel
    | cons d v ihv =>
      rw [of_cons d v]
      generalize of R v = y at ihv ⊢
      simp only [of_nil, one_mul, snoc_one, snoc_cons] at ihv ⊢
      simp only [cons_mul_cons, one_mul, map_add, snoc_cons, ihv]
      abel
  | cons c u ihu =>
    induction v with
    | nil =>
      have h := ihu []
      rw [of_cons c u]
      generalize of R u = x at h ⊢
      simp only [of_nil, mul_one, snoc_one, snoc_cons] at h ⊢
      simp only [cons_mul_cons, mul_one, map_add, snoc_cons, h]
      abel
    | cons d v ihv =>
      have h := ihu (d :: v)
      rw [of_cons d v] at h
      rw [of_cons c u] at ihv
      rw [of_cons c u, of_cons d v]
      generalize of R u = x at h ihv ⊢
      generalize of R v = y at h ihv ⊢
      simp only [snoc_cons] at h ihv ⊢
      simp only [cons_mul_cons, map_add, snoc_cons, h, ihv]
      abel

/-- The shuffle product can be computed from the last letters as well as from the first ones:
`p a * q b = (p * q b) a + (p a * q) b`. -/
theorem snoc_mul_snoc (a b : X) (p q : ShuffleAlgebra R X) :
    snoc a p * snoc b q = snoc a (p * snoc b q) + snoc b (snoc a p * q) := by
  induction p using induction_on with
  | of u =>
    induction q using induction_on with
    | of v => exact snoc_of_mul_snoc_of a b u v
    | add q₁ q₂ h₁ h₂ =>
      simp only [map_add, mul_add, h₁, h₂]
      abel
    | smul r q h => simp only [map_smul, mul_smul_comm, h, smul_add]
  | add p₁ p₂ h₁ h₂ =>
    simp only [map_add, add_mul, h₁, h₂]
    abel
  | smul r p h => simp only [map_smul, smul_mul_assoc, h, smul_add]

/-- The linear endomorphism of the shuffle algebra that reverses a word `u`, multiplies it by
`c ^ |u|` and appends the word `r`. For `r = []` it is an algebra homomorphism, see
`MotivicCoaction.ShuffleAlgebra.scaledReverse`. The antipode is the case `c = -1`, `r = []`,
and the other words `r` occur in the proof of the antipode axiom. -/
noncomputable def reverseAppend (c : R) (r : List X) :
    ShuffleAlgebra R X →ₗ[R] ShuffleAlgebra R X :=
  lift fun u => c ^ u.length • of R (u.reverse ++ r)

@[simp]
theorem reverseAppend_of (c : R) (r u : List X) :
    reverseAppend c r (of R u) = c ^ u.length • of R (u.reverse ++ r) :=
  lift_of _ u

theorem reverseAppend_one (c : R) (r : List X) :
    reverseAppend c r (1 : ShuffleAlgebra R X) = of R r := by
  rw [← of_nil, reverseAppend_of]
  simp

theorem reverseAppend_comp_cons (c : R) (r : List X) (a : X) :
    reverseAppend c r ∘ₗ cons a = c • reverseAppend c (a :: r) :=
  hom_ext fun u => by simp [pow_succ', mul_smul]

theorem reverseAppend_cons (c : R) (r : List X) (a : X) (p : ShuffleAlgebra R X) :
    reverseAppend c r (cons a p) = c • reverseAppend c (a :: r) p :=
  congr($(reverseAppend_comp_cons c r a) p)

theorem reverseAppend_nil_cons (c : R) (a : X) (p : ShuffleAlgebra R X) :
    reverseAppend c [] (cons a p) = c • snoc a (reverseAppend c [] p) := by
  induction p using induction_on with
  | of u => simp [pow_succ', mul_smul]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]
  | smul s p h => simp only [map_smul, h, smul_comm c s]

theorem reverseAppend_nil_of_mul_of (c : R) (u v : List X) :
    reverseAppend c [] (of R u * of R v) =
      reverseAppend c [] (of R u) * reverseAppend c [] (of R v) := by
  induction u generalizing v with
  | nil => rw [of_nil, one_mul, reverseAppend_one, of_nil, one_mul]
  | cons a u ihu =>
    induction v with
    | nil => rw [of_nil, mul_one, reverseAppend_one, of_nil, mul_one]
    | cons b v ihv =>
      have h := ihu (b :: v)
      rw [of_cons b v] at h
      rw [of_cons a u] at ihv
      rw [of_cons a u, of_cons b v]
      generalize of R u = x at h ihv ⊢
      generalize of R v = y at h ihv ⊢
      rw [cons_mul_cons, map_add, reverseAppend_nil_cons, reverseAppend_nil_cons, h, ihv]
      simp only [reverseAppend_nil_cons, mul_smul_comm, smul_mul_assoc, map_smul, snoc_mul_snoc,
        smul_add]

/-- Reversal of words composed with multiplication by `c ^ length` is multiplicative for the
shuffle product, because the shuffle product is homogeneous for the length and can be computed
from either end of the words. -/
theorem reverseAppend_nil_mul (c : R) (p q : ShuffleAlgebra R X) :
    reverseAppend c [] (p * q) = reverseAppend c [] p * reverseAppend c [] q := by
  induction p using induction_on with
  | of u =>
    induction q using induction_on with
    | of v => exact reverseAppend_nil_of_mul_of c u v
    | add q₁ q₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
    | smul r q h => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, h]
  | add p₁ p₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
  | smul r p h => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, h]

/-- The algebra endomorphism `w ↦ c ^ |w| • w̄` of the shuffle algebra: reversal of words
composed with the action of the scalar `c` through the grading by length. -/
noncomputable def scaledReverse (c : R) : ShuffleAlgebra R X →ₐ[R] ShuffleAlgebra R X :=
  AlgHom.ofLinearMap (reverseAppend c []) (reverseAppend_one c []) (reverseAppend_nil_mul c)

@[simp]
theorem scaledReverse_of (c : R) (w : List X) :
    scaledReverse c (of R w) = c ^ w.length • of R w.reverse := by
  simp [scaledReverse]

theorem scaledReverse_apply (c : R) (p : ShuffleAlgebra R X) :
    scaledReverse c p = reverseAppend c [] p := rfl

theorem scaledReverse_cons (c : R) (a : X) (p : ShuffleAlgebra R X) :
    scaledReverse c (cons a p) = c • snoc a (scaledReverse c p) :=
  reverseAppend_nil_cons c a p

/-- Two scaled reversals compose to the identity when the product of the scalars is `1`. -/
theorem scaledReverse_scaledReverse {c d : R} (h : c * d = 1) (p : ShuffleAlgebra R X) :
    scaledReverse c (scaledReverse d p) = p := by
  induction p using induction_on with
  | of w => simp [smul_smul, ← mul_pow, mul_comm d c, h]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | smul r p hp => rw [map_smul, map_smul, hp]

/-- Reversal of words is an algebra automorphism of the shuffle algebra. -/
noncomputable def reverse : ShuffleAlgebra R X ≃ₐ[R] ShuffleAlgebra R X :=
  AlgEquiv.ofAlgHom (scaledReverse 1) (scaledReverse 1)
    (AlgHom.ext fun p => scaledReverse_scaledReverse (one_mul 1) p)
    (AlgHom.ext fun p => scaledReverse_scaledReverse (one_mul 1) p)

@[simp]
theorem reverse_of (w : List X) : reverse (of R w) = of R w.reverse := by
  simp [reverse]

@[simp]
theorem reverse_reverse (p : ShuffleAlgebra R X) : reverse (reverse p) = p :=
  scaledReverse_scaledReverse (one_mul 1) p

end Semiring

section Ring

variable {R : Type*} [CommRing R] {X : Type*}

/-- The antipode of the shuffle algebra is `w ↦ (-1) ^ |w| • w̄`. The Hopf algebra axioms are
proved in `MotivicCoaction.ShuffleAlgebra.instHopfAlgebra`. -/
noncomputable instance instHopfAlgebraStruct : HopfAlgebraStruct R (ShuffleAlgebra R X) where
  antipode := (scaledReverse (-1)).toLinearMap

theorem antipode_apply (p : ShuffleAlgebra R X) :
    HopfAlgebraStruct.antipode R p = scaledReverse (-1) p := rfl

/-- The antipode of a word is the reversed word, with the sign of the length. -/
@[simp]
theorem antipode_of (w : List X) :
    HopfAlgebraStruct.antipode R (of R w) = (-1 : R) ^ w.length • of R w.reverse := by
  rw [antipode_apply, scaledReverse_of]

/-- The antipode of the shuffle algebra is multiplicative. -/
theorem antipode_mul (p q : ShuffleAlgebra R X) :
    HopfAlgebraStruct.antipode R (p * q) =
      HopfAlgebraStruct.antipode R p * HopfAlgebraStruct.antipode R q := by
  simp only [antipode_apply, map_mul]

/-- The antipode of the shuffle algebra is an involution. -/
@[simp]
theorem antipode_antipode (p : ShuffleAlgebra R X) :
    HopfAlgebraStruct.antipode R (HopfAlgebraStruct.antipode R p) = p :=
  scaledReverse_scaledReverse (by simp) p

theorem antipode_cons (a : X) (p : ShuffleAlgebra R X) :
    HopfAlgebraStruct.antipode R (cons a p) = -snoc a (HopfAlgebraStruct.antipode R p) := by
  rw [antipode_apply, scaledReverse_cons, neg_one_smul, antipode_apply]

/-- The telescoping identity behind the antipode axiom. For a letter `c` and words `r` and `w`,
the sum over the cuts `w = u ++ v` of `(-1) ^ |u| • (ū ++ c r) * v` is the part of the shuffle
product `c r * w` that begins with `c`. -/
theorem mul_reverseAppend_rTensor_comul_of (w : List X) (c : X) (r : List X) :
    LinearMap.mul' R (ShuffleAlgebra R X)
        ((reverseAppend (-1) (c :: r)).rTensor (ShuffleAlgebra R X) (comul (of R w))) =
      cons c (of R r * of R w) := by
  induction w generalizing c r with
  | nil =>
    rw [of_nil, comul_one, LinearMap.rTensor_tmul, LinearMap.mul'_apply, reverseAppend_one,
      mul_one, mul_one, cons_of]
  | cons a w ih =>
    rw [comul_of_cons, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      reverseAppend_one, ← LinearMap.rTensor_comp_apply, reverseAppend_comp_cons,
      LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, ih, of_cons c r, of_cons a w,
      cons_mul_cons, neg_one_smul, cons_of]
    abel

/-- The first antipode axiom on words: the sum of `S u * v` over the cuts `w = u ++ v` is `1` for
the empty word and `0` otherwise. -/
theorem mul_antipode_rTensor_comul_of (w : List X) :
    LinearMap.mul' R (ShuffleAlgebra R X)
        ((HopfAlgebraStruct.antipode R).rTensor (ShuffleAlgebra R X) (comul (of R w))) =
      algebraMap R (ShuffleAlgebra R X) (counit (of R w)) := by
  have hS : (HopfAlgebraStruct.antipode R : ShuffleAlgebra R X →ₗ[R] ShuffleAlgebra R X) =
      reverseAppend (-1) [] := rfl
  cases w with
  | nil =>
    rw [of_nil, comul_one, LinearMap.rTensor_tmul, LinearMap.mul'_apply, hS, reverseAppend_one,
      of_nil, mul_one, counit_one, map_one]
  | cons a w =>
    rw [comul_of_cons, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.mul'_apply, hS,
      reverseAppend_one, ← LinearMap.rTensor_comp_apply, reverseAppend_comp_cons,
      LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul,
      mul_reverseAppend_rTensor_comul_of, of_nil, one_mul, one_mul, cons_of, neg_one_smul,
      add_neg_cancel, counit_of_cons, map_zero]

/-- Applying the antipode to `∑ S x * y` gives `∑ x * S y`, because the antipode is an
involutive algebra homomorphism. -/
theorem antipode_mul_antipode_rTensor (t : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X) :
    HopfAlgebraStruct.antipode R (LinearMap.mul' R (ShuffleAlgebra R X)
        ((HopfAlgebraStruct.antipode R).rTensor (ShuffleAlgebra R X) t)) =
      LinearMap.mul' R (ShuffleAlgebra R X)
        ((HopfAlgebraStruct.antipode R).lTensor (ShuffleAlgebra R X) t) := by
  induction t with
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      LinearMap.mul'_apply, antipode_mul, antipode_antipode]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The shuffle algebra over a commutative ring is a Hopf algebra, with antipode
`w ↦ (-1) ^ |w| • w̄`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (ShuffleAlgebra R X) where
  mul_antipode_rTensor_comul := hom_ext fun w => mul_antipode_rTensor_comul_of w
  mul_antipode_lTensor_comul := by
    have key : LinearMap.mul' R (ShuffleAlgebra R X) ∘ₗ
        (HopfAlgebraStruct.antipode R).rTensor (ShuffleAlgebra R X) ∘ₗ comul =
        Algebra.linearMap R (ShuffleAlgebra R X) ∘ₗ counit :=
      hom_ext fun w => mul_antipode_rTensor_comul_of w
    refine LinearMap.ext fun p => ?_
    have hp := congr(HopfAlgebraStruct.antipode R ($key p))
    simp only [LinearMap.comp_apply, antipode_mul_antipode_rTensor, Algebra.linearMap_apply]
      at hp ⊢
    rw [hp, algebraMap_apply, map_smul, antipode_apply, map_one]

end Ring

end ShuffleAlgebra

end MotivicCoaction
