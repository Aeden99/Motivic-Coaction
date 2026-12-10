/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Iterated.GapSum
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Formal iterated integrals and Goncharov's coproduct

Let `S` be a type, the alphabet of points, and let `R` be a commutative semiring. For `a b : S`
and a word `w = [a₁, …, aₘ]` in `S` there is a formal iterated integral `𝕀(a; a₁, …, aₘ; b)`.
It stands for the iterated integral from `a` to `b` of the differential forms
`dt / (t - a₁), …, dt / (t - aₘ)`, and `𝕀(a; b) = 1` for the empty word. The algebra
`IteratedIntegral R S` is the free commutative `R`-algebra on the formal iterated integrals with
`m ≥ 1`. It is a polynomial ring over `R`.

Goncharov's coproduct is the homomorphism of algebras `Δ` from `IteratedIntegral R S` to its
tensor square that is given on the generators by

`Δ 𝕀(a₀; a₁, …, aₘ; aₘ₊₁) = ∑ 𝕀(a₀; a_{i₁}, …, a_{iₚ}; aₘ₊₁) ⊗ₜ
    (𝕀(a_{i₀}; a_{i₀ + 1}, …, a_{i₁ - 1}; a_{i₁}) * ⋯ * 𝕀(a_{iₚ}; a_{iₚ + 1}, …, aₘ; aₘ₊₁))`,

where the sum is over all sequences `0 = i₀ < i₁ < ⋯ < iₚ < iₚ₊₁ = m + 1` with `p ≥ 0`, that is
over all subsets of `{1, …, m}`. The left factor is the iterated integral of the selected
letters, and the right factor is the product of the iterated integrals of the gaps between
consecutive selected letters. The counit sends every generator to zero. This is the convention
of Goncharov, *Galois symmetries of fundamental groupoids and noncommutative geometry*,
Section 2. The quotient of this algebra by the shuffle relations and the path composition
relations, which is the Hopf algebra that Goncharov maps to motivic iterated integrals, is not
constructed here.

In Lean the sum over subsets is the gap sum of `MotivicCoaction.Iterated.GapSum`, so that the
formula for the coproduct reads

`Δ 𝕀(a; w; b) = gapSum R (I R) b (fun U => I R a U b) (I R a) w`,

and it unfolds along the word with `gapSum_nil` and `gapSum_cons`. Coassociativity and the
bialgebra structure are in `MotivicCoaction.Iterated.Coassoc`.

## Main definitions

* `MotivicCoaction.IteratedIntegral R S`: the algebra of formal iterated integrals.
* `MotivicCoaction.IteratedIntegral.I R a w b`: the formal iterated integral `𝕀(a; w; b)`, equal
  to `1` for the empty word.
* `MotivicCoaction.IteratedIntegral.lift`: the homomorphism out of `IteratedIntegral R S` with
  prescribed values on the generators.
* `MotivicCoaction.IteratedIntegral.comulAlgHom R S`: Goncharov's coproduct.
* `MotivicCoaction.IteratedIntegral.counitAlgHom R S`: the counit.

## Main statements

* `MotivicCoaction.IteratedIntegral.comulAlgHom_I`: Goncharov's formula for the coproduct of
  `𝕀(a; w; b)`, for every word `w`.
* `MotivicCoaction.IteratedIntegral.comulAlgHom_I_singleton`,
  `MotivicCoaction.IteratedIntegral.comulAlgHom_I_pair`,
  `MotivicCoaction.IteratedIntegral.comulAlgHom_I_triple`: the formula for words of length one,
  two and three.
* `MotivicCoaction.IteratedIntegral.counitAlgHom_I_nil`,
  `MotivicCoaction.IteratedIntegral.counitAlgHom_I_cons`: the counit on `𝕀(a; w; b)`.
-/

@[expose] public section

open scoped TensorProduct

namespace MotivicCoaction

universe u v

/-- The type that indexes the generators of the algebra of formal iterated integrals. The index
with fields `a`, `x`, `w`, `b` stands for the formal iterated integral `𝕀(a; x, w; b)` of the
nonempty word `x :: w`. -/
@[ext]
structure IteratedIntegral.Index (S : Type v) : Type v where
  /-- The lower endpoint of the formal iterated integral. -/
  left : S
  /-- The first letter of the word. -/
  head : S
  /-- The word without its first letter. -/
  tail : List S
  /-- The upper endpoint of the formal iterated integral. -/
  right : S

/-- The algebra of formal iterated integrals on the alphabet `S` over `R`: the free commutative
`R`-algebra on the formal iterated integrals `𝕀(a; w; b)` with `a b : S` and `w` a nonempty word
in `S`. It is the polynomial ring over `R` in the variables `IteratedIntegral.Index S`. -/
def IteratedIntegral (R : Type u) (S : Type v) [CommSemiring R] : Type max u v :=
  MvPolynomial (IteratedIntegral.Index S) R

namespace IteratedIntegral

section Instances

variable (R : Type u) (S : Type v)

/-- The algebra of formal iterated integrals is a commutative semiring, as a polynomial ring. -/
noncomputable instance instCommSemiring [CommSemiring R] : CommSemiring (IteratedIntegral R S) :=
  inferInstanceAs (CommSemiring (MvPolynomial (Index S) R))

/-- The algebra of formal iterated integrals is an algebra over the ring of coefficients. -/
noncomputable instance instAlgebra [CommSemiring R] : Algebra R (IteratedIntegral R S) :=
  inferInstanceAs (Algebra R (MvPolynomial (Index S) R))

/-- The algebra of formal iterated integrals over a commutative ring is a commutative ring. -/
noncomputable instance instCommRing [CommRing R] : CommRing (IteratedIntegral R S) :=
  inferInstanceAs (CommRing (MvPolynomial (Index S) R))

/-- The algebra of formal iterated integrals is inhabited by zero. -/
noncomputable instance instInhabited [CommSemiring R] : Inhabited (IteratedIntegral R S) := ⟨0⟩

end Instances

variable {R : Type u} [CommSemiring R] {S : Type v}

section Generators

variable (R) in
/-- The generator of the algebra of formal iterated integrals attached to an index. -/
noncomputable def gen (i : Index S) : IteratedIntegral R S := MvPolynomial.X i

variable (R) in
/-- The formal iterated integral `𝕀(a; w; b)` of the word `w` from `a` to `b`. It is a generator
of `IteratedIntegral R S` if `w` is nonempty, and it is `1` if `w` is empty. -/
noncomputable def I (a : S) : List S → S → IteratedIntegral R S
  | [], _ => 1
  | x :: w, b => gen R ⟨a, x, w, b⟩

/-- The formal iterated integral of the empty word is `1`. -/
@[simp]
theorem I_nil (a b : S) : I R a [] b = 1 := rfl

theorem I_cons (a x : S) (w : List S) (b : S) : I R a (x :: w) b = gen R ⟨a, x, w, b⟩ := rfl

/-- Every generator is the formal iterated integral of a nonempty word. -/
theorem gen_eq_I (i : Index S) : gen R i = I R i.left (i.head :: i.tail) i.right := rfl

variable {B : Type*} [CommSemiring B] [Algebra R B]

/-- The homomorphism of algebras out of `IteratedIntegral R S` with prescribed values on the
generators. This is the universal property of the free commutative algebra. -/
noncomputable def lift (f : Index S → B) : IteratedIntegral R S →ₐ[R] B := MvPolynomial.aeval f

@[simp]
theorem lift_gen (f : Index S → B) (i : Index S) : lift f (gen R i) = f i :=
  MvPolynomial.aeval_X f i

@[simp]
theorem lift_I_cons (f : Index S → B) (a x : S) (w : List S) (b : S) :
    lift f (I R a (x :: w) b) = f ⟨a, x, w, b⟩ :=
  lift_gen f _

/-- Two homomorphisms of algebras out of `IteratedIntegral R S` are equal if they agree on the
generators. The target does not have to be commutative. -/
@[ext]
theorem algHom_ext {C : Type*} [Semiring C] [Algebra R C] {φ ψ : IteratedIntegral R S →ₐ[R] C}
    (h : ∀ i, φ (gen R i) = ψ (gen R i)) : φ = ψ :=
  MvPolynomial.algHom_ext h

/-- Two homomorphisms of algebras out of `IteratedIntegral R S` are equal if they agree on the
formal iterated integrals of nonempty words. -/
theorem algHom_ext_I {C : Type*} [Semiring C] [Algebra R C] {φ ψ : IteratedIntegral R S →ₐ[R] C}
    (h : ∀ a x w b, φ (I R a (x :: w) b) = ψ (I R a (x :: w) b)) : φ = ψ :=
  algHom_ext fun i => h i.left i.head i.tail i.right

/-- Induction on the elements of `IteratedIntegral R S`: a property holds for all elements if it
holds for the scalars, is stable under sums, and is stable under multiplication by a generator. -/
@[elab_as_elim]
theorem induction_on {motive : IteratedIntegral R S → Prop} (p : IteratedIntegral R S)
    (algebraMap : ∀ r, motive (algebraMap R (IteratedIntegral R S) r))
    (add : ∀ p q, motive p → motive q → motive (p + q))
    (mul_gen : ∀ p i, motive p → motive (p * gen R i)) : motive p :=
  MvPolynomial.induction_on p algebraMap add mul_gen

end Generators

section Comul

variable (R S)

/-- Goncharov's coproduct on formal iterated integrals: the homomorphism of algebras with
`Δ 𝕀(a; w; b) = ∑ 𝕀(a; U; b) ⊗ₜ ∏ 𝕀(gap)`, where `U` runs over the subwords of `w` and the
product is over the gaps between consecutive letters of `U`. See `comulAlgHom_I`. -/
noncomputable def comulAlgHom :
    IteratedIntegral R S →ₐ[R] IteratedIntegral R S ⊗[R] IteratedIntegral R S :=
  lift fun i => gapSum R (I R) i.right (fun U => I R i.left U i.right) (I R i.left)
    (i.head :: i.tail)

/-- The counit of the algebra of formal iterated integrals: the homomorphism of algebras that
sends every generator to zero. -/
noncomputable def counitAlgHom : IteratedIntegral R S →ₐ[R] R :=
  lift fun _ => 0

variable {R S}

/-- **Goncharov's formula** for the coproduct of a formal iterated integral, as a sum over the
subwords `U` of the word `w`. It holds for the empty word as well, where both sides are `1`. -/
theorem comulAlgHom_I (a : S) (w : List S) (b : S) :
    comulAlgHom R S (I R a w b) = gapSum R (I R) b (fun U => I R a U b) (I R a) w := by
  cases w with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons x w => exact lift_gen _ _

/-- The coproduct of a formal iterated integral of length one: it is primitive. -/
theorem comulAlgHom_I_singleton (a x b : S) :
    comulAlgHom R S (I R a [x] b) = 1 ⊗ₜ[R] I R a [x] b + I R a [x] b ⊗ₜ[R] 1 := by
  simp [comulAlgHom_I, gapSum_cons]

/-- The coproduct of a formal iterated integral of length two. -/
theorem comulAlgHom_I_pair (a x y b : S) :
    comulAlgHom R S (I R a [x, y] b) =
      1 ⊗ₜ[R] I R a [x, y] b + I R a [x] b ⊗ₜ[R] I R x [y] b +
        I R a [y] b ⊗ₜ[R] I R a [x] y + I R a [x, y] b ⊗ₜ[R] 1 := by
  simp only [comulAlgHom_I, gapSum_cons, gapSum_nil, I_nil, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, mul_add]
  abel

/-- The coproduct of a formal iterated integral of length three. The term of the subword `[y]`
is the first one whose right factor is a product of two generators. -/
theorem comulAlgHom_I_triple (a x y z b : S) :
    comulAlgHom R S (I R a [x, y, z] b) =
      1 ⊗ₜ[R] I R a [x, y, z] b + I R a [x] b ⊗ₜ[R] I R x [y, z] b +
        I R a [y] b ⊗ₜ[R] (I R a [x] y * I R y [z] b) + I R a [z] b ⊗ₜ[R] I R a [x, y] z +
        I R a [x, y] b ⊗ₜ[R] I R y [z] b + I R a [x, z] b ⊗ₜ[R] I R x [y] z +
        I R a [y, z] b ⊗ₜ[R] I R a [x] y + I R a [x, y, z] b ⊗ₜ[R] 1 := by
  simp only [comulAlgHom_I, gapSum_cons, gapSum_nil, I_nil, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, mul_add]
  abel

/-- The counit of the formal iterated integral of the empty word is `1`. -/
theorem counitAlgHom_I_nil (a b : S) : counitAlgHom R S (I R a [] b) = 1 := by simp

/-- The counit vanishes on the formal iterated integrals of nonempty words. -/
@[simp]
theorem counitAlgHom_I_cons (a x : S) (w : List S) (b : S) :
    counitAlgHom R S (I R a (x :: w) b) = 0 :=
  lift_gen _ _

end Comul

end IteratedIntegral

end MotivicCoaction
