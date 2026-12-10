/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Iterated.Counit
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Coalgebra.Primitive

/-!
# Goncharov's coproduct is coassociative

This file proves that Goncharov's coproduct `Δ` on the algebra of formal iterated integrals is
coassociative, and assembles the bialgebra structure on `IteratedIntegral R S`.

Since `Δ` is a homomorphism of algebras, it is enough to compare the two iterated coproducts on
a generator `𝕀(a; w; b)`. Both are equal to the sum over the pairs of nested subwords
`T ⊆ U ⊆ w` of

`𝕀(a; T; b) ⊗ₜ ∏ 𝕀(letters of U in a gap of T) ⊗ₜ ∏ 𝕀(letters of w in a gap of U)`.

For `(Δ ⊗ id) ∘ Δ` one first chooses `U` in `w` and then `T` in `U`. For `(id ⊗ Δ) ∘ Δ` one
first chooses `T` in `w`. Because `Δ` is multiplicative, `Δ` of the product over the gaps of `T`
is the product of the sums over the subwords of each gap, and choosing a subword in every gap of
`T` is the same as choosing `U` with `T ⊆ U ⊆ w`. In Lean the two steps are the lemmas
`assoc_gapSum_gapSum` and `gapSum_gapSum` of `MotivicCoaction.Iterated.GapSum`.

## Main definitions

* `MotivicCoaction.IteratedIntegral.instBialgebra`: the commutative bialgebra of formal iterated
  integrals, with Goncharov's coproduct.

## Main statements

* `MotivicCoaction.IteratedIntegral.comulAlgHom_coassoc`: Goncharov's coproduct is
  coassociative.
* `MotivicCoaction.IteratedIntegral.comul_I`: Goncharov's formula, for the comultiplication of
  the bialgebra structure.
* `MotivicCoaction.IteratedIntegral.isPrimitiveElem_I_singleton`: the formal iterated integrals
  of length one are primitive.
-/

@[expose] public section

open scoped TensorProduct

open Coalgebra

namespace MotivicCoaction

namespace IteratedIntegral

variable {R : Type*} [CommSemiring R] {S : Type*}

/-- Both iterated coproducts of a formal iterated integral are the sum over the pairs of nested
subwords `T ⊆ U` of the word. This is coassociativity on the generators, with both sides made
explicit. -/
theorem assoc_map_comulAlgHom_comulAlgHom_I (a : S) (w : List S) (b : S) :
    Algebra.TensorProduct.assoc R R R (IteratedIntegral R S) (IteratedIntegral R S)
        (IteratedIntegral R S)
      (Algebra.TensorProduct.map (comulAlgHom R S) (AlgHom.id R (IteratedIntegral R S))
        (comulAlgHom R S (I R a w b))) =
      gapSum₂ R (I R) b (fun U => I R a U b) (I R a) (I R a) w := by
  rw [comulAlgHom_I, map_gapSum]
  simp only [comulAlgHom_I, AlgHom.id_apply]
  exact assoc_gapSum_gapSum R (I R) b (fun U => I R a U b) (I R a) (I R a) w

/-- The second iterated coproduct of a formal iterated integral is the sum over the pairs of
nested subwords `T ⊆ U` of the word. -/
theorem map_id_comulAlgHom_comulAlgHom_I (a : S) (w : List S) (b : S) :
    Algebra.TensorProduct.map (AlgHom.id R (IteratedIntegral R S)) (comulAlgHom R S)
        (comulAlgHom R S (I R a w b)) =
      gapSum₂ R (I R) b (fun U => I R a U b) (I R a) (I R a) w := by
  rw [comulAlgHom_I, map_gapSum]
  simp only [comulAlgHom_I, AlgHom.id_apply]
  exact gapSum_gapSum R (I R) b (fun U => I R a U b) (I R a) (I R a) w

/-- **Goncharov's coproduct is coassociative.** -/
theorem comulAlgHom_coassoc :
    (Algebra.TensorProduct.assoc R R R (IteratedIntegral R S) (IteratedIntegral R S)
        (IteratedIntegral R S)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulAlgHom R S) (AlgHom.id R (IteratedIntegral R S))).comp
        (comulAlgHom R S)) =
      (Algebra.TensorProduct.map (AlgHom.id R (IteratedIntegral R S)) (comulAlgHom R S)).comp
        (comulAlgHom R S) := by
  refine algHom_ext_I fun a x w b => ?_
  exact (assoc_map_comulAlgHom_comulAlgHom_I a (x :: w) b).trans
    (map_id_comulAlgHom_comulAlgHom_I a (x :: w) b).symm

variable (R S) in
/-- The algebra of formal iterated integrals is a bialgebra. Its comultiplication is Goncharov's
coproduct and its counit sends every generator to zero. It is commutative, and it is not
cocommutative in general. -/
noncomputable instance instBialgebra : Bialgebra R (IteratedIntegral R S) :=
  .ofAlgHom (comulAlgHom R S) (counitAlgHom R S) comulAlgHom_coassoc
    map_counitAlgHom_comp_comulAlgHom map_id_counitAlgHom_comp_comulAlgHom

variable (R S) in
/-- The comultiplication of the bialgebra of formal iterated integrals is Goncharov's coproduct
`comulAlgHom R S`. -/
@[simp]
theorem comulAlgHom_eq :
    Bialgebra.comulAlgHom R (IteratedIntegral R S) = comulAlgHom R S := rfl

variable (R S) in
/-- The counit of the bialgebra of formal iterated integrals is `counitAlgHom R S`. -/
@[simp]
theorem counitAlgHom_eq :
    Bialgebra.counitAlgHom R (IteratedIntegral R S) = counitAlgHom R S := rfl

theorem comul_apply (p : IteratedIntegral R S) : comul (R := R) p = comulAlgHom R S p := rfl

theorem counit_apply (p : IteratedIntegral R S) : counit (R := R) p = counitAlgHom R S p := rfl

/-- **Goncharov's formula** for the comultiplication of the bialgebra of formal iterated
integrals: `Δ 𝕀(a; w; b)` is the sum over the subwords `U` of `w` of `𝕀(a; U; b)` tensor the
product of the formal iterated integrals of the gaps of `U`. -/
theorem comul_I (a : S) (w : List S) (b : S) :
    comul (R := R) (I R a w b) = gapSum R (I R) b (fun U => I R a U b) (I R a) w :=
  comulAlgHom_I a w b

/-- The coproduct of a formal iterated integral of length one. -/
theorem comul_I_singleton (a x b : S) :
    comul (R := R) (I R a [x] b) = 1 ⊗ₜ[R] I R a [x] b + I R a [x] b ⊗ₜ[R] 1 :=
  comulAlgHom_I_singleton a x b

/-- The coproduct of a formal iterated integral of length two. -/
theorem comul_I_pair (a x y b : S) :
    comul (R := R) (I R a [x, y] b) =
      1 ⊗ₜ[R] I R a [x, y] b + I R a [x] b ⊗ₜ[R] I R x [y] b +
        I R a [y] b ⊗ₜ[R] I R a [x] y + I R a [x, y] b ⊗ₜ[R] 1 :=
  comulAlgHom_I_pair a x y b

/-- The counit of the formal iterated integral of the empty word is `1`. -/
theorem counit_I_nil (a b : S) : counit (R := R) (I R a [] b) = 1 :=
  counitAlgHom_I_nil a b

/-- The counit vanishes on the formal iterated integrals of nonempty words. -/
@[simp]
theorem counit_I_cons (a x : S) (w : List S) (b : S) :
    counit (R := R) (I R a (x :: w) b) = 0 :=
  counitAlgHom_I_cons a x w b

/-- The formal iterated integrals of length one are primitive elements of the bialgebra of
formal iterated integrals. (Mathlib's `Bialgebra.IsPrimitiveElem R a` unfolds to this
statement.) -/
theorem isPrimitiveElem_I_singleton (a x b : S) : IsSkewPrimitiveElem R 1 1 (I R a [x] b) :=
  ⟨counit_I_cons a x [] b, comul_I_singleton a x b⟩

end IteratedIntegral

end MotivicCoaction
