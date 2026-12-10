/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.RingTheory.Coalgebra.Primitive
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The free algebra as a Hopf algebra

For a commutative ring `R` and a type `X` of letters, the free algebra `R⟨X⟩ = FreeAlgebra R X`
is the algebra of noncommutative polynomials in the letters, with concatenation of words as
product. It carries exactly one bialgebra structure in which every letter is primitive,

`Δ x = x ⊗ 1 + 1 ⊗ x`,  `ε x = 0`  for `x : X`,

and this bialgebra is a cocommutative Hopf algebra whose antipode is the anti-automorphism with
`S x = -x`, so that `S (x₁ ⋯ xₙ) = (-1) ^ n • xₙ ⋯ x₁`. Its graded dual is the shuffle Hopf
algebra of `MotivicCoaction.ShuffleAlgebra`.

The bialgebra structure only needs a commutative semiring `R`. The antipode needs negation.

## Main definitions

* `MotivicCoaction.FreeAlgebra.instBialgebra`: the bialgebra structure on `FreeAlgebra R X`.
* `MotivicCoaction.FreeAlgebra.instIsCocomm`: it is cocommutative.
* `MotivicCoaction.FreeAlgebra.antipode`: the antipode, as a linear map.
* `MotivicCoaction.FreeAlgebra.instHopfAlgebra`: the Hopf algebra structure.
* `MotivicCoaction.FreeAlgebra.word`: the monomial `x₁ ⋯ xₙ` attached to a word.

## Main statements

* `MotivicCoaction.FreeAlgebra.comul_ι`, `MotivicCoaction.FreeAlgebra.counit_ι`: the coproduct
  and the counit on letters.
* `MotivicCoaction.FreeAlgebra.isPrimitiveElem_ι`: letters are primitive.
* `MotivicCoaction.FreeAlgebra.antipode_ι`, `MotivicCoaction.FreeAlgebra.antipode_mul`: the
  antipode is `-1` on letters and reverses products.
* `MotivicCoaction.FreeAlgebra.antipode_word`: the antipode on monomials.
* `MotivicCoaction.mul_antipode_rTensor_comul_mul`,
  `MotivicCoaction.mul_antipode_lTensor_comul_mul`: in any bialgebra, the set of elements on
  which an anti-multiplicative linear map satisfies an antipode axiom is closed under products.
-/

@[expose] public section

open scoped TensorProduct

open Coalgebra

namespace MotivicCoaction

section AntipodeAxiom

variable {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Bialgebra R A]

/-- Let `S` be a linear endomorphism of a bialgebra with `S (a * b) = S b * S a`. If the antipode
identity `∑ S a₁ * a₂ = ε a` holds for `a` and for `b`, then it holds for `a * b`. So this
identity only has to be checked on algebra generators. -/
theorem mul_antipode_rTensor_comul_mul (S : A →ₗ[R] A) (hS : ∀ a b, S (a * b) = S b * S a)
    {a b : A}
    (ha : LinearMap.mul' R A (S.rTensor A (comul a)) = algebraMap R A (counit a))
    (hb : LinearMap.mul' R A (S.rTensor A (comul b)) = algebraMap R A (counit b)) :
    LinearMap.mul' R A (S.rTensor A (comul (a * b))) = algebraMap R A (counit (a * b)) := by
  have key : ∀ t u : A ⊗[R] A, LinearMap.mul' R A (S.rTensor A (t * u)) =
      LinearMap.mul' R A (S.rTensor A ((1 ⊗ₜ[R] LinearMap.mul' R A (S.rTensor A t)) * u)) := by
    intro t u
    induction t with
    | tmul p q =>
      induction u with
      | tmul x y => simp [hS, mul_assoc]
      | add u₁ u₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | add t₁ t₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, TensorProduct.tmul_add]
  have smul_eq : ∀ (r : R) (u : A ⊗[R] A), (1 ⊗ₜ[R] algebraMap R A r) * u = r • u := by
    intro r u
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
      smul_mul_assoc, one_mul]
  rw [Bialgebra.comul_mul, key, ha, smul_eq, map_smul, map_smul, hb, Bialgebra.counit_mul,
    map_mul, Algebra.smul_def]

/-- Let `S` be a linear endomorphism of a bialgebra with `S (a * b) = S b * S a`. If the antipode
identity `∑ a₁ * S a₂ = ε a` holds for `a` and for `b`, then it holds for `a * b`. -/
theorem mul_antipode_lTensor_comul_mul (S : A →ₗ[R] A) (hS : ∀ a b, S (a * b) = S b * S a)
    {a b : A}
    (ha : LinearMap.mul' R A (S.lTensor A (comul a)) = algebraMap R A (counit a))
    (hb : LinearMap.mul' R A (S.lTensor A (comul b)) = algebraMap R A (counit b)) :
    LinearMap.mul' R A (S.lTensor A (comul (a * b))) = algebraMap R A (counit (a * b)) := by
  have key : ∀ t u : A ⊗[R] A, LinearMap.mul' R A (S.lTensor A (t * u)) =
      LinearMap.mul' R A (S.lTensor A (t * (LinearMap.mul' R A (S.lTensor A u) ⊗ₜ[R] 1))) := by
    intro t u
    induction u with
    | tmul p q =>
      induction t with
      | tmul x y => simp [hS, mul_assoc]
      | add t₁ t₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
    | add u₁ u₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, TensorProduct.add_tmul]
  have smul_eq : ∀ (r : R) (t : A ⊗[R] A), t * (algebraMap R A r ⊗ₜ[R] 1) = r • t := by
    intro r t
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
      ← Algebra.TensorProduct.one_def, mul_smul_comm, mul_one]
  rw [Bialgebra.comul_mul, key, hb, smul_eq, map_smul, map_smul, ha, Bialgebra.counit_mul,
    mul_comm (counit a), map_mul, Algebra.smul_def]

end AntipodeAxiom

namespace FreeAlgebra

section Bialgebra

variable (R : Type*) [CommSemiring R] (X : Type*)

/-- The free algebra `R⟨X⟩` is a bialgebra: the comultiplication is the algebra homomorphism with
`Δ x = x ⊗ 1 + 1 ⊗ x` on letters, and the counit is the algebra homomorphism that kills every
letter. -/
noncomputable instance instBialgebra : Bialgebra R (FreeAlgebra R X) :=
  .ofAlgHom
    (FreeAlgebra.lift R fun x => FreeAlgebra.ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R x)
    FreeAlgebra.algebraMapInv
    (by
      ext x
      simp [Algebra.TensorProduct.one_def, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel)
    (by ext x; simp [FreeAlgebra.algebraMapInv])
    (by ext x; simp [FreeAlgebra.algebraMapInv])

variable {X}

/-- The coproduct of a letter is `x ⊗ 1 + 1 ⊗ x`. -/
@[simp]
theorem comul_ι (x : X) :
    comul (R := R) (FreeAlgebra.ι R x) =
      FreeAlgebra.ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R x :=
  FreeAlgebra.lift_ι_apply _ x

/-- The counit kills every letter. -/
@[simp]
theorem counit_ι (x : X) : counit (R := R) (FreeAlgebra.ι R x) = 0 :=
  FreeAlgebra.lift_ι_apply _ x

variable (X) in
/-- The counit of the free algebra is the algebra homomorphism `FreeAlgebra.algebraMapInv`. -/
@[simp]
theorem counitAlgHom_eq :
    Bialgebra.counitAlgHom R (FreeAlgebra R X) = FreeAlgebra.algebraMapInv := rfl

/-- Every letter of the free algebra is a primitive element: `ε x = 0` and
`Δ x = 1 ⊗ x + x ⊗ 1`. (Mathlib's `Bialgebra.IsPrimitiveElem R a` unfolds to this statement.) -/
theorem isPrimitiveElem_ι (x : X) : IsSkewPrimitiveElem R 1 1 (FreeAlgebra.ι R x) :=
  ⟨counit_ι R x, by rw [comul_ι, add_comm]⟩

variable (X) in
/-- The free algebra with primitive letters is cocommutative. -/
instance instIsCocomm : IsCocomm R (FreeAlgebra R X) where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm R (FreeAlgebra R X) (FreeAlgebra R X)).toAlgHom.comp
        (Bialgebra.comulAlgHom R _) = Bialgebra.comulAlgHom R (FreeAlgebra R X) := by
      ext x
      simp [add_comm]
    exact congr(($h).toLinearMap)

/-- The monomial `x₁ ⋯ xₙ` of the free algebra attached to the word `[x₁, …, xₙ]`. -/
noncomputable def word (w : List X) : FreeAlgebra R X := (w.map (FreeAlgebra.ι R)).prod

@[simp]
theorem word_nil : word R ([] : List X) = 1 := by simp [word]

@[simp]
theorem word_cons (x : X) (w : List X) : word R (x :: w) = FreeAlgebra.ι R x * word R w := by
  simp [word]

theorem word_singleton (x : X) : word R [x] = FreeAlgebra.ι R x := by simp

/-- Concatenation of words is the product of the free algebra. -/
theorem word_append (u v : List X) : word R (u ++ v) = word R u * word R v := by simp [word]

end Bialgebra

section Hopf

variable (R : Type*) [CommRing R] (X : Type*)

/-- The antipode of the free algebra, packaged as an algebra homomorphism to the opposite
algebra. It is determined by `x ↦ -x` on letters. -/
noncomputable def antipodeAlgHom : FreeAlgebra R X →ₐ[R] (FreeAlgebra R X)ᵐᵒᵖ :=
  FreeAlgebra.lift R fun x => MulOpposite.op (-FreeAlgebra.ι R x)

/-- The antipode of the free algebra is the linear map underlying the anti-homomorphism with
`S x = -x` on letters. The Hopf algebra axioms are proved in
`MotivicCoaction.FreeAlgebra.instHopfAlgebra`. -/
noncomputable instance instHopfAlgebraStruct : HopfAlgebraStruct R (FreeAlgebra R X) where
  antipode := (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (antipodeAlgHom R X).toLinearMap

variable {X}

theorem antipode_apply (a : FreeAlgebra R X) :
    HopfAlgebraStruct.antipode R a = (antipodeAlgHom R X a).unop := rfl

/-- The antipode of a letter is its negative. -/
@[simp]
theorem antipode_ι (x : X) :
    HopfAlgebraStruct.antipode R (FreeAlgebra.ι R x) = -FreeAlgebra.ι R x := by
  simp [antipode_apply, antipodeAlgHom]

/-- The antipode of the free algebra reverses products. -/
theorem antipode_mul (a b : FreeAlgebra R X) :
    HopfAlgebraStruct.antipode R (a * b) =
      HopfAlgebraStruct.antipode R b * HopfAlgebraStruct.antipode R a := by
  simp [antipode_apply]

theorem antipode_algebraMap (r : R) :
    HopfAlgebraStruct.antipode R (algebraMap R (FreeAlgebra R X) r) = algebraMap R _ r := by
  simp [antipode_apply]

variable (X) in
/-- The free algebra on `X` with primitive letters is a Hopf algebra, with antipode the
anti-automorphism that sends every letter `x` to `-x`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (FreeAlgebra R X) where
  mul_antipode_rTensor_comul := by
    ext a
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply]
    induction a with
    | grade0 r => simp [antipode_algebraMap]
    | grade1 x => simp [antipode_apply, antipodeAlgHom]
    | mul a b ha hb => exact mul_antipode_rTensor_comul_mul _ (antipode_mul R) ha hb
    | add a b ha hb => simp only [map_add, ha, hb]
  mul_antipode_lTensor_comul := by
    ext a
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply]
    induction a with
    | grade0 r => simp [antipode_apply]
    | grade1 x => simp [antipode_apply, antipodeAlgHom]
    | mul a b ha hb => exact mul_antipode_lTensor_comul_mul _ (antipode_mul R) ha hb
    | add a b ha hb => simp only [map_add, ha, hb]

/-- The antipode of a monomial: `S (x₁ ⋯ xₙ) = (-1) ^ n • xₙ ⋯ x₁`. -/
theorem antipode_word (w : List X) :
    HopfAlgebra.antipode R (word R w) = (-1 : R) ^ w.length • word R w.reverse := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [word_cons, antipode_mul, ih, antipode_ι, List.reverse_cons, word_append, word_singleton,
      List.length_cons, pow_succ, mul_neg_one, neg_smul, smul_mul_assoc, mul_neg, smul_neg]

/-- The antipode of the free algebra is an involution. -/
theorem antipode_antipode (a : FreeAlgebra R X) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R a) = a := by
  induction a with
  | grade0 r => simp [antipode_algebraMap]
  | grade1 x => simp
  | mul a b ha hb => rw [antipode_mul, antipode_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end Hopf

end FreeAlgebra

end MotivicCoaction
