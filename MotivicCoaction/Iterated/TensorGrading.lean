/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The grading on a tensor product of two graded modules

Let `M` and `N` be modules over a commutative semiring `R`, with families of submodules
`𝒜 : ι → Submodule R M` and `ℬ : ι → Submodule R N` indexed by an additive commutative monoid.
The component of degree `n` of `M ⊗[R] N` is the submodule `tensorGrading 𝒜 ℬ n` spanned by the
pure tensors `x ⊗ₜ y` with `x ∈ 𝒜 p`, `y ∈ ℬ q` and `p + q = n`. It is the sum of the images of
the `𝒜 p ⊗[R] ℬ q` with `p + q = n`.

This file only contains what is needed to say that a coproduct `A → A ⊗[R] A` respects a grading
of `A`, and to work with such coproducts. No direct sum decomposition of the tensor product is
constructed.

## Main definitions

* `MotivicCoaction.tensorGrading 𝒜 ℬ n`: the component of degree `n` of the tensor product.

## Main statements

* `MotivicCoaction.tmul_mem_tensorGrading`: a pure tensor of homogeneous elements is homogeneous.
* `MotivicCoaction.eqOn_tensorGrading`: two linear maps that agree on the pure tensors of
  homogeneous elements of total degree `n` agree on the component of degree `n`.
* `MotivicCoaction.mul_mem_tensorGrading`: for graded algebras, the components of the tensor
  product multiply as in a graded algebra.
-/

@[expose] public section

open scoped TensorProduct

namespace MotivicCoaction

variable {ι : Type*} [AddCommMonoid ι] {R : Type*} [CommSemiring R]

section Module

variable {M : Type*} [AddCommMonoid M] [Module R M] {N : Type*} [AddCommMonoid N] [Module R N]
  (𝒜 : ι → Submodule R M) (ℬ : ι → Submodule R N)

/-- The component of degree `n` of the tensor product of two graded modules: the submodule of
`M ⊗[R] N` spanned by the pure tensors `x ⊗ₜ y` with `x ∈ 𝒜 p`, `y ∈ ℬ q` and `p + q = n`. -/
def tensorGrading (n : ι) : Submodule R (M ⊗[R] N) :=
  Submodule.span R {t | ∃ p q, p + q = n ∧ ∃ x ∈ 𝒜 p, ∃ y ∈ ℬ q, x ⊗ₜ[R] y = t}

variable {𝒜 ℬ}

/-- A pure tensor of homogeneous elements of degrees `p` and `q` is homogeneous of degree
`p + q`. -/
theorem tmul_mem_tensorGrading {p q n : ι} {x : M} {y : N} (hx : x ∈ 𝒜 p) (hy : y ∈ ℬ q)
    (h : p + q = n) : x ⊗ₜ[R] y ∈ tensorGrading 𝒜 ℬ n :=
  Submodule.subset_span ⟨p, q, h, x, hx, y, hy, rfl⟩

/-- Two linear maps out of `M ⊗[R] N` that agree on the pure tensors `x ⊗ₜ y` with `x ∈ 𝒜 p`,
`y ∈ ℬ q` and `p + q = n` agree on the component of degree `n`. -/
theorem eqOn_tensorGrading {P : Type*} [AddCommMonoid P] [Module R P] {F G : M ⊗[R] N →ₗ[R] P}
    {n : ι} (h : ∀ p q, p + q = n → ∀ x ∈ 𝒜 p, ∀ y ∈ ℬ q, F (x ⊗ₜ[R] y) = G (x ⊗ₜ[R] y))
    {t : M ⊗[R] N} (ht : t ∈ tensorGrading 𝒜 ℬ n) : F t = G t := by
  refine LinearMap.eqOn_span ?_ ht
  rintro _ ⟨p, q, hpq, x, hx, y, hy, rfl⟩
  exact h p q hpq x hx y hy

end Module

section Algebra

variable {M : Type*} [Semiring M] [Algebra R M] {N : Type*} [Semiring N] [Algebra R N]
  {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N}
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]

/-- The unit of the tensor product of two graded algebras is homogeneous of degree `0`. -/
theorem one_mem_tensorGrading : (1 : M ⊗[R] N) ∈ tensorGrading 𝒜 ℬ 0 :=
  tmul_mem_tensorGrading SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem (add_zero 0)

/-- The components of the tensor product of two graded algebras multiply as in a graded
algebra: the product of elements of degrees `m` and `n` has degree `m + n`. -/
theorem mul_mem_tensorGrading {m n e : ι} {s t : M ⊗[R] N} (hs : s ∈ tensorGrading 𝒜 ℬ m)
    (ht : t ∈ tensorGrading 𝒜 ℬ n) (h : m + n = e) : s * t ∈ tensorGrading 𝒜 ℬ e := by
  subst h
  have key : tensorGrading 𝒜 ℬ m * tensorGrading 𝒜 ℬ n ≤ tensorGrading 𝒜 ℬ (m + n) := by
    rw [tensorGrading, tensorGrading, Submodule.span_mul_span]
    refine Submodule.span_le.mpr (Set.mul_subset_iff.mpr ?_)
    rintro _ ⟨p, q, rfl, x, hx, y, hy, rfl⟩ _ ⟨p', q', rfl, x', hx', y', hy', rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_tensorGrading (SetLike.mul_mem_graded hx hx') (SetLike.mul_mem_graded hy hy')
      (add_add_add_comm p p' q q')
  exact key (Submodule.mul_mem_mul hs ht)

end Algebra

end MotivicCoaction
