/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Shuffle.Basic
public import Mathlib.RingTheory.Coalgebra.Basic

/-!
# The deconcatenation coalgebra on words

The module underlying the shuffle algebra `ShuffleAlgebra R X` is a coalgebra for the
*deconcatenation coproduct*, which cuts a word in two in all possible ways,

`Δ w = ∑ u ⊗ v`  over all pairs with  `w = u ++ v`,

with counit the coefficient of the empty word. For iterated integrals this is the path
deconcatenation formula `∫_{γδ} w = ∑ ∫_γ u ∫_δ v`.

The coproduct is defined by the recursion `Δ (a w) = 1 ⊗ a w + (a ⊗ 1) Δ w`, which makes the
proofs by induction on words short. The closed formula with `List.take` and `List.drop` is
`ShuffleAlgebra.comul_of`.

## Main definitions

* `MotivicCoaction.ShuffleAlgebra.deconcat R w`: the deconcatenation of a word.
* `MotivicCoaction.ShuffleAlgebra.instCoalgebra`: the coalgebra structure on `ShuffleAlgebra R X`.

## Main statements

* `MotivicCoaction.ShuffleAlgebra.comul_cons`: the recursion
  `Δ (a p) = 1 ⊗ a p + (a ⊗ 1) Δ p` for an arbitrary element `p`.
* `MotivicCoaction.ShuffleAlgebra.comul_of`: `Δ w = ∑ i, take i w ⊗ drop i w`.
* `MotivicCoaction.ShuffleAlgebra.counit_of_cons`: the counit kills the nonempty words.
-/

@[expose] public section

open scoped TensorProduct

open Coalgebra

namespace MotivicCoaction

section TensorProduct

variable {R : Type*} [CommSemiring R]
variable {M N P Q : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [AddCommMonoid Q]
variable [Module R M] [Module R N] [Module R P] [Module R Q]

/-- A map applied to the left factor commutes with a map applied to the right factor. -/
theorem lTensor_rTensor_comm (f : M →ₗ[R] P) (g : N →ₗ[R] Q) (t : M ⊗[R] N) :
    g.lTensor P (f.rTensor N t) = f.rTensor Q (g.lTensor M t) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

/-- The associator is natural in its first variable. -/
theorem assoc_rTensor_rTensor (f : M →ₗ[R] N) (x : (M ⊗[R] P) ⊗[R] Q) :
    TensorProduct.assoc R N P Q ((f.rTensor P).rTensor Q x) =
      f.rTensor (P ⊗[R] Q) (TensorProduct.assoc R M P Q x) := by
  rw [LinearMap.rTensor_tensor]
  simp

end TensorProduct

namespace ShuffleAlgebra

variable {R : Type*} [CommSemiring R] {X : Type*}

variable (R) in
/-- The deconcatenation of a word `w`: the sum of `u ⊗ v` over all ways of cutting `w` into a
prefix `u` and a suffix `v`. It is defined by recursion on `w`, the first summand being the cut
with empty prefix. -/
noncomputable def deconcat : List X → ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X
  | [] => 1 ⊗ₜ[R] 1
  | a :: w => 1 ⊗ₜ[R] of R (a :: w) + (cons a).rTensor (ShuffleAlgebra R X) (deconcat w)

/-- The comultiplication of the shuffle algebra is deconcatenation of words, and the counit is
the coefficient of the empty word. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (ShuffleAlgebra R X) where
  comul := lift (deconcat R)
  counit := coeff []

theorem comul_of_eq_deconcat (w : List X) : comul (of R w) = deconcat R w :=
  lift_of _ w

/-- The coproduct of the empty word. -/
theorem comul_one : comul (R := R) (1 : ShuffleAlgebra R X) = 1 ⊗ₜ[R] 1 :=
  lift_of _ []

/-- The recursion for the deconcatenation coproduct of a word: the cuts of `a w` are the cut
with empty prefix and the cuts of `w` with `a` put in front of the prefix. -/
theorem comul_of_cons (a : X) (w : List X) :
    comul (of R (a :: w)) =
      1 ⊗ₜ[R] of R (a :: w) + (cons a).rTensor (ShuffleAlgebra R X) (comul (of R w)) := by
  rw [comul_of_eq_deconcat, comul_of_eq_deconcat, deconcat]

/-- The recursion for the deconcatenation coproduct, for an arbitrary element `p` in place of a
word: `Δ (a p) = 1 ⊗ a p + (a ⊗ 1) Δ p`. -/
theorem comul_cons (a : X) (p : ShuffleAlgebra R X) :
    comul (cons a p) = 1 ⊗ₜ[R] cons a p + (cons a).rTensor (ShuffleAlgebra R X) (comul p) := by
  induction p using induction_on with
  | of w => rw [cons_of, comul_of_cons]
  | add p q hp hq =>
    simp only [map_add, hp, hq, TensorProduct.tmul_add]
    abel
  | smul r p h => simp only [map_smul, h, TensorProduct.tmul_smul, smul_add]

/-- The closed formula for the deconcatenation coproduct: the cuts of a word `w` are the pairs
`(w.take i, w.drop i)` for `i` from `0` to the length of `w`. -/
theorem comul_of (w : List X) :
    comul (of R w) =
      ∑ i ∈ Finset.range (w.length + 1), of R (w.take i) ⊗ₜ[R] of R (w.drop i) := by
  induction w with
  | nil => simp [comul_one]
  | cons a w ih =>
    rw [comul_of_cons, ih, map_sum, List.length_cons, Finset.sum_range_succ' _ (w.length + 1)]
    simp [add_comm]

theorem counit_eq_coeff_nil (p : ShuffleAlgebra R X) : counit (R := R) p = coeff [] p := rfl

/-- The counit of the empty word is `1`. -/
theorem counit_one : counit (R := R) (1 : ShuffleAlgebra R X) = 1 :=
  coeff_of_self []

/-- The counit kills every nonempty word. -/
@[simp]
theorem counit_of_cons (a : X) (w : List X) : counit (R := R) (of R (a :: w)) = 0 :=
  coeff_of_ne (by simp)

/-- The counit kills every element whose words all begin with the letter `a`. -/
@[simp]
theorem counit_cons (a : X) (p : ShuffleAlgebra R X) : counit (R := R) (cons a p) = 0 := by
  induction p using induction_on with
  | of w => rw [cons_of, counit_of_cons]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | smul r p h => rw [map_smul, map_smul, h, smul_zero]

theorem counit_comp_cons (a : X) :
    (counit : ShuffleAlgebra R X →ₗ[R] R) ∘ₗ cons a = 0 :=
  LinearMap.ext fun p => counit_cons a p

theorem rTensor_counit_comul_of (w : List X) :
    counit.rTensor (ShuffleAlgebra R X) (comul (of R w)) = 1 ⊗ₜ[R] of R w := by
  cases w with
  | nil => simp [comul_one, counit_one]
  | cons a w =>
    rw [comul_of_cons, map_add, LinearMap.rTensor_tmul, counit_one, ← LinearMap.rTensor_comp_apply,
      counit_comp_cons, LinearMap.rTensor_zero, LinearMap.zero_apply, add_zero]

theorem lTensor_counit_comul_of (w : List X) :
    counit.lTensor (ShuffleAlgebra R X) (comul (of R w)) = of R w ⊗ₜ[R] 1 := by
  induction w with
  | nil => simp [comul_one, counit_one]
  | cons a w ih =>
    rw [comul_of_cons, map_add, LinearMap.lTensor_tmul, counit_of_cons, TensorProduct.tmul_zero,
      zero_add, lTensor_rTensor_comm, ih, LinearMap.rTensor_tmul, cons_of]

/-- How the left-hand side of coassociativity interacts with prepending a letter to the first
tensor factor. -/
theorem assoc_rTensor_comul_rTensor_cons (a : X)
    (t : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X) :
    TensorProduct.assoc R _ _ _
        (comul.rTensor (ShuffleAlgebra R X) ((cons a).rTensor (ShuffleAlgebra R X) t)) =
      1 ⊗ₜ[R] (cons a).rTensor (ShuffleAlgebra R X) t +
        (cons a).rTensor (ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X)
          (TensorProduct.assoc R _ _ _ (comul.rTensor (ShuffleAlgebra R X) t)) := by
  induction t with
  | tmul x y =>
    simp only [LinearMap.rTensor_tmul]
    rw [comul_cons, TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul,
      ← LinearMap.rTensor_tmul _ ((cons a).rTensor (ShuffleAlgebra R X)) y (comul x),
      assoc_rTensor_rTensor]
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂, TensorProduct.tmul_add]
    abel

theorem coassoc_of (w : List X) :
    TensorProduct.assoc R _ _ _ (comul.rTensor (ShuffleAlgebra R X) (comul (of R w))) =
      comul.lTensor (ShuffleAlgebra R X) (comul (of R w)) := by
  induction w with
  | nil => simp [comul_one]
  | cons a w ih =>
    rw [comul_of_cons, map_add, map_add, map_add, LinearMap.rTensor_tmul, comul_one,
      TensorProduct.assoc_tmul, assoc_rTensor_comul_rTensor_cons, ih, LinearMap.lTensor_tmul,
      comul_of_cons, lTensor_rTensor_comm, TensorProduct.tmul_add, add_assoc]

/-- The module of the shuffle algebra is a coalgebra for the deconcatenation coproduct, with
counit the coefficient of the empty word. -/
noncomputable instance instCoalgebra : Coalgebra R (ShuffleAlgebra R X) where
  coassoc := hom_ext fun w => coassoc_of w
  rTensor_counit_comp_comul := hom_ext fun w => rTensor_counit_comul_of w
  lTensor_counit_comp_comul := hom_ext fun w => lTensor_counit_comul_of w

end ShuffleAlgebra

end MotivicCoaction
