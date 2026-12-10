/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The module of words underlying the shuffle algebra

Let `R` be a commutative ring and `X` a type of letters. This file defines the type
`ShuffleAlgebra R X`, the free `R`-module on the words in `X`, and the linear algebra needed to
work with it. The shuffle product is defined in `MotivicCoaction.Shuffle.Basic`, the
deconcatenation coproduct in `MotivicCoaction.Shuffle.Coalgebra`.

The underlying module is `List X →₀ R`, the finitely supported functions on words. It is wrapped
in a structure with one field, as Mathlib does for monoid algebras, because `List X →₀ R` already
carries other structures in Mathlib: a coalgebra structure in which every word is group-like, and
through `MonoidAlgebra R (FreeMonoid X)` the concatenation product. The intended interface
consists of the basis vectors `ShuffleAlgebra.of R w`, the universal property
`ShuffleAlgebra.lift` and `ShuffleAlgebra.hom_ext`, the induction principle
`ShuffleAlgebra.induction_on`, the coefficients `ShuffleAlgebra.coeff w`, and the operator
`ShuffleAlgebra.cons a` that prepends a letter.

## Main definitions

* `MotivicCoaction.ShuffleAlgebra R X`: the shuffle algebra, as a type.
* `MotivicCoaction.ShuffleAlgebra.of R w`: the basis vector attached to the word `w`.
* `MotivicCoaction.ShuffleAlgebra.lift f`: the linear map with prescribed values on words.
* `MotivicCoaction.ShuffleAlgebra.coeff w`: the coefficient of the word `w`, as a linear form.
* `MotivicCoaction.ShuffleAlgebra.basis R X`: the basis of words.
* `MotivicCoaction.ShuffleAlgebra.cons a`: the linear map that prepends the letter `a`.

## Main statements

* `MotivicCoaction.ShuffleAlgebra.hom_ext`: linear maps that agree on words are equal.
* `MotivicCoaction.ShuffleAlgebra.induction_on`: induction on elements from words, sums and
  scalar multiples.
-/

@[expose] public section

open Module

namespace MotivicCoaction

/-- The shuffle algebra on the alphabet `X` over `R`: the free `R`-module on the words in `X`,
with the shuffle product. It is a structure with one field around `List X →₀ R`. -/
structure ShuffleAlgebra (R : Type*) (X : Type*) [CommSemiring R] where
  /-- The element of the shuffle algebra with given coefficients. -/
  ofFinsupp ::
  /-- The coefficients of an element of the shuffle algebra, as a finitely supported function on
  words. -/
  toFinsupp : List X →₀ R

namespace ShuffleAlgebra

section Module

variable {R : Type*} [CommSemiring R] {X : Type*} {M : Type*} [AddCommMonoid M] [Module R M]

/-- `ShuffleAlgebra.toFinsupp` as an equivalence. -/
def toFinsuppEquiv : ShuffleAlgebra R X ≃ (List X →₀ R) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl

/-- The addition of the shuffle algebra is that of finitely supported functions on words. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (ShuffleAlgebra R X) :=
  toFinsuppEquiv.addCommMonoid

/-- `ShuffleAlgebra.toFinsupp` as an additive equivalence. -/
noncomputable def toFinsuppAddEquiv : ShuffleAlgebra R X ≃+ (List X →₀ R) :=
  toFinsuppEquiv.addEquiv

/-- The `R`-module structure of the shuffle algebra is that of finitely supported functions on
words. -/
noncomputable instance instModule : Module R (ShuffleAlgebra R X) :=
  toFinsuppAddEquiv.module R

/-- `ShuffleAlgebra.toFinsupp` as a linear equivalence. -/
noncomputable def toFinsuppLinearEquiv : ShuffleAlgebra R X ≃ₗ[R] (List X →₀ R) :=
  toFinsuppAddEquiv.linearEquiv R

@[simp]
theorem toFinsuppLinearEquiv_apply (p : ShuffleAlgebra R X) :
    toFinsuppLinearEquiv p = p.toFinsupp := rfl

@[simp]
theorem toFinsuppLinearEquiv_symm_apply (f : List X →₀ R) :
    toFinsuppLinearEquiv.symm f = ofFinsupp f := rfl

@[simp] theorem toFinsupp_zero : (0 : ShuffleAlgebra R X).toFinsupp = 0 := rfl

@[simp] theorem ofFinsupp_zero : (ofFinsupp 0 : ShuffleAlgebra R X) = 0 := rfl

@[simp]
theorem toFinsupp_add (p q : ShuffleAlgebra R X) :
    (p + q).toFinsupp = p.toFinsupp + q.toFinsupp := rfl

@[simp]
theorem ofFinsupp_add (f g : List X →₀ R) :
    (ofFinsupp (f + g) : ShuffleAlgebra R X) = ofFinsupp f + ofFinsupp g := rfl

@[simp]
theorem toFinsupp_smul (r : R) (p : ShuffleAlgebra R X) :
    (r • p).toFinsupp = r • p.toFinsupp := rfl

@[simp]
theorem ofFinsupp_smul (r : R) (f : List X →₀ R) :
    (ofFinsupp (r • f) : ShuffleAlgebra R X) = r • ofFinsupp f := rfl

/-- The shuffle algebra is inhabited by zero. -/
noncomputable instance instInhabited : Inhabited (ShuffleAlgebra R X) := ⟨0⟩

variable (R) in
/-- The basis vector of the shuffle algebra attached to the word `w`. -/
noncomputable def of (w : List X) : ShuffleAlgebra R X := ofFinsupp (Finsupp.single w 1)

@[simp]
theorem toFinsupp_of (w : List X) : (of R w).toFinsupp = Finsupp.single w 1 := rfl

/-- The linear map out of the shuffle algebra with prescribed values on the words. -/
noncomputable def lift (f : List X → M) : ShuffleAlgebra R X →ₗ[R] M :=
  Finsupp.linearCombination R f ∘ₗ toFinsuppLinearEquiv.toLinearMap

@[simp]
theorem lift_of (f : List X → M) (w : List X) : lift f (of R w) = f w := by
  simp [lift]

/-- Two linear maps out of the shuffle algebra are equal if they agree on all words. -/
@[ext]
theorem hom_ext {f g : ShuffleAlgebra R X →ₗ[R] M} (h : ∀ w, f (of R w) = g (of R w)) : f = g := by
  have key : f ∘ₗ toFinsuppLinearEquiv.symm.toLinearMap =
      g ∘ₗ toFinsuppLinearEquiv.symm.toLinearMap :=
    Finsupp.lhom_ext fun w r => by
      have hw : toFinsuppLinearEquiv.symm (Finsupp.single w r) = r • of R w := by
        rw [← Finsupp.smul_single_one, map_smul, toFinsuppLinearEquiv_symm_apply, of]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hw, map_smul, h]
  ext p
  simpa using congr($key (toFinsuppLinearEquiv p))

theorem lift_comp_of (f : ShuffleAlgebra R X →ₗ[R] M) : lift (fun w => f (of R w)) = f :=
  hom_ext fun w => lift_of _ w

/-- To prove a property of all elements of the shuffle algebra it suffices to prove it for the
words and to show that it is preserved by sums and by scalar multiples. -/
@[elab_as_elim]
theorem induction_on {motive : ShuffleAlgebra R X → Prop} (p : ShuffleAlgebra R X)
    (of : ∀ w, motive (of R w)) (add : ∀ p q, motive p → motive q → motive (p + q))
    (smul : ∀ (r : R) (p), motive p → motive (r • p)) : motive p := by
  obtain ⟨f⟩ := p
  induction f using Finsupp.induction_linear with
  | zero => simpa using smul 0 _ (of [])
  | add f g hf hg => exact add _ _ hf hg
  | single w r =>
    rw [← Finsupp.smul_single_one, ofFinsupp_smul]
    exact smul r _ (of w)

/-- The coefficient of the word `w` in an element of the shuffle algebra, as a linear form. -/
noncomputable def coeff (w : List X) : ShuffleAlgebra R X →ₗ[R] R :=
  Finsupp.lapply w ∘ₗ toFinsuppLinearEquiv.toLinearMap

theorem coeff_apply (w : List X) (p : ShuffleAlgebra R X) : coeff w p = p.toFinsupp w := rfl

@[simp]
theorem coeff_of_self (w : List X) : coeff w (of R w) = 1 := by
  simp [coeff_apply]

theorem coeff_of_ne {w w' : List X} (h : w ≠ w') : coeff w (of R w') = 0 := by
  simp [coeff_apply, Finsupp.single_eq_of_ne h]

theorem coeff_of [DecidableEq X] (w w' : List X) :
    coeff w (of R w') = if w = w' then 1 else 0 := by
  split_ifs with h
  · rw [h, coeff_of_self]
  · exact coeff_of_ne h

/-- An element of the shuffle algebra is determined by its coefficients. -/
theorem ext_coeff {p q : ShuffleAlgebra R X} (h : ∀ w, coeff w p = coeff w q) : p = q :=
  toFinsuppEquiv.injective (Finsupp.ext h)

variable (R X) in
/-- The words form a basis of the shuffle algebra. -/
noncomputable def basis : Basis (List X) R (ShuffleAlgebra R X) := .ofRepr toFinsuppLinearEquiv

@[simp]
theorem basis_apply (w : List X) : basis R X w = of R w := rfl

@[simp]
theorem basis_repr_apply (p : ShuffleAlgebra R X) (w : List X) :
    (basis R X).repr p w = coeff w p := rfl

/-- The shuffle algebra is a free module, with the words as a basis. -/
instance instFree : Module.Free R (ShuffleAlgebra R X) := Module.Free.of_basis (basis R X)

/-- Prepending the letter `a` to every word, as a linear endomorphism of the shuffle algebra. -/
noncomputable def cons (a : X) : ShuffleAlgebra R X →ₗ[R] ShuffleAlgebra R X :=
  lift fun w => of R (a :: w)

@[simp]
theorem cons_of (a : X) (w : List X) : cons a (of R w) = of R (a :: w) :=
  lift_of _ w

theorem of_cons (a : X) (w : List X) : of R (a :: w) = cons a (of R w) :=
  (cons_of a w).symm

end Module

end ShuffleAlgebra

end MotivicCoaction
