/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Iterated.TensorGrading
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Connected graded bialgebras are Hopf algebras

Let `A` be a bialgebra over a commutative ring `R`, graded by the natural numbers through
submodules `𝒜 n`, such that the coproduct respects the grading and such that the component of
degree `0` consists of the scalars. Then `A` has an antipode. This file constructs it.

The construction is Takeuchi's. Linear endomorphisms of `A` form a ring under the convolution
product `f * g = μ ∘ (f ⊗ g) ∘ Δ`, with unit `η ∘ ε`. An antipode is a two-sided inverse of the
identity map in this ring. Put `u = η ∘ ε - id`. On the component of degree `0` the map `u`
vanishes, because that component is spanned by `1`. Since the coproduct respects the grading, it
follows by induction that the convolution power `u ^ k` vanishes on `𝒜 n` for `n < k`. The
geometric series

`S = ∑ k, u ^ k`

is therefore a finite sum on every element, and it is inverse to `id = η ∘ ε - u`. In Lean `S`
is defined on `𝒜 n` as the finite sum `∑ k ∈ Finset.range (n + 1), u ^ k` and extended to `A` by
the direct sum decomposition.

The grading is only used through the decomposition of `A` into the `𝒜 n`. Compatibility of the
grading with the product, the unit or the counit is not needed.

## Main definitions

* `MotivicCoaction.ConnectedGraded.antipode 𝒜`: the antipode of a connected graded bialgebra.
* `MotivicCoaction.ConnectedGraded.hopfAlgebra 𝒜 h_comul h_zero`: the Hopf algebra structure.

## Main statements

* `MotivicCoaction.ConnectedGraded.pow_oneSubId_apply_eq_zero`: the convolution power `u ^ k`
  vanishes on the components of degree less than `k`.
* `MotivicCoaction.ConnectedGraded.antipode_convMul_id`,
  `MotivicCoaction.ConnectedGraded.id_convMul_antipode`: the two antipode identities.
-/

@[expose] public section

open scoped TensorProduct

open Coalgebra WithConv

namespace MotivicCoaction

namespace ConnectedGraded

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Bialgebra R A]

variable (R A) in
/-- The element `u = η ∘ ε - id` of the convolution ring of a bialgebra. An antipode is an
inverse of `id = 1 - u`. -/
noncomputable def oneSubId : WithConv (A →ₗ[R] A) := 1 - toConv LinearMap.id

theorem oneSubId_apply (x : A) :
    (oneSubId R A).ofConv x = algebraMap R A (counit (R := R) x) - x := rfl

/-- The map `u = η ∘ ε - id` vanishes on the scalars. -/
theorem oneSubId_apply_algebraMap (r : R) : (oneSubId R A).ofConv (algebraMap R A r) = 0 := by
  rw [oneSubId_apply, Bialgebra.counit_algebraMap, sub_self]

theorem toConv_id_eq : (toConv LinearMap.id : WithConv (A →ₗ[R] A)) = 1 - oneSubId R A := by
  rw [oneSubId, sub_sub_cancel]

variable (𝒜 : ℕ → Submodule R A)

section Vanishing

variable {𝒜} (h_comul : ∀ n, ∀ x ∈ 𝒜 n, comul (R := R) x ∈ tensorGrading 𝒜 𝒜 n)
  (h_zero : 𝒜 0 ≤ 1)

include h_comul h_zero

/-- In a connected graded bialgebra the convolution power `u ^ k` of `u = η ∘ ε - id` vanishes on
the homogeneous elements of degree less than `k`. -/
theorem pow_oneSubId_apply_eq_zero {k n : ℕ} (hn : n < k) {x : A} (hx : x ∈ 𝒜 n) :
    (oneSubId R A ^ k).ofConv x = 0 := by
  induction k generalizing n x with
  | zero => exact absurd hn (Nat.not_lt_zero n)
  | succ k ih =>
    rw [pow_succ]
    change LinearMap.mul' R A
      (TensorProduct.map (oneSubId R A ^ k).ofConv (oneSubId R A).ofConv (comul x)) = 0
    rw [eqOn_tensorGrading (G := 0) ?_ (h_comul n x hx), LinearMap.zero_apply, map_zero]
    intro p q hpq y hy z hz
    rw [TensorProduct.map_tmul, LinearMap.zero_apply]
    cases q with
    | zero =>
      obtain ⟨r, rfl⟩ := Submodule.mem_one.mp (h_zero hz)
      rw [oneSubId_apply_algebraMap, TensorProduct.tmul_zero]
    | succ q => rw [ih (by omega) hy, TensorProduct.zero_tmul]

/-- On a homogeneous element of degree `n`, the partial sums of the geometric series of
`u = η ∘ ε - id` are constant from the `n`-th one on. -/
theorem sum_pow_oneSubId_apply {n N : ℕ} (hN : n ≤ N) {x : A} (hx : x ∈ 𝒜 n) :
    (∑ k ∈ Finset.range (N + 1), oneSubId R A ^ k).ofConv x =
      (∑ k ∈ Finset.range (n + 1), oneSubId R A ^ k).ofConv x := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ofConv_add, LinearMap.add_apply, ih,
      pow_oneSubId_apply_eq_zero h_comul h_zero (Nat.lt_succ_of_le hN) hx, add_zero]

end Vanishing

variable [DirectSum.Decomposition 𝒜]

/-- The antipode of a connected graded bialgebra, by Takeuchi's formula: on a homogeneous element
of degree `n` it is the finite sum `∑ k ∈ Finset.range (n + 1), u ^ k` of convolution powers of
`u = η ∘ ε - id`, and it is extended to all elements by the direct sum decomposition. -/
noncomputable def antipode : A →ₗ[R] A :=
  DirectSum.toModule R ℕ A
      (fun n => (∑ k ∈ Finset.range (n + 1), oneSubId R A ^ k).ofConv ∘ₗ (𝒜 n).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

variable {𝒜}

theorem antipode_apply_of_mem {n : ℕ} {x : A} (hx : x ∈ 𝒜 n) :
    antipode 𝒜 x = (∑ k ∈ Finset.range (n + 1), oneSubId R A ^ k).ofConv x := by
  rw [antipode, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem 𝒜 hx, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

section Axioms

variable (h_comul : ∀ n, ∀ x ∈ 𝒜 n, comul (R := R) x ∈ tensorGrading 𝒜 𝒜 n)
  (h_zero : 𝒜 0 ≤ 1)

include h_comul h_zero

/-- On a homogeneous element of degree at most `n`, the antipode is the `n`-th partial sum of
the geometric series of `u = η ∘ ε - id`. -/
theorem antipode_apply_of_mem_of_le {p n : ℕ} (hpn : p ≤ n) {x : A} (hx : x ∈ 𝒜 p) :
    antipode 𝒜 x = (∑ k ∈ Finset.range (n + 1), oneSubId R A ^ k).ofConv x := by
  rw [antipode_apply_of_mem hx, sum_pow_oneSubId_apply h_comul h_zero hpn hx]

/-- The first antipode identity `S * id = η ∘ ε` for the antipode of a connected graded
bialgebra, in the convolution ring. -/
theorem antipode_convMul_id :
    (toConv (antipode 𝒜) * toConv LinearMap.id : WithConv (A →ₗ[R] A)) = 1 := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous n x =>
    have hx := x.2
    change LinearMap.mul' R A
      (TensorProduct.map (antipode 𝒜) LinearMap.id (comul (x : A))) = _
    rw [eqOn_tensorGrading
      (G := TensorProduct.map (∑ k ∈ Finset.range (n + 1), oneSubId R A ^ k).ofConv LinearMap.id)
      ?_ (h_comul n x hx)]
    · change ((∑ k ∈ Finset.range (n + 1), oneSubId R A ^ k) * toConv LinearMap.id).ofConv
        (x : A) = _
      rw [toConv_id_eq, geom_sum_mul_neg, ofConv_sub, LinearMap.sub_apply,
        pow_oneSubId_apply_eq_zero h_comul h_zero (Nat.lt_succ_self n) hx, sub_zero]
    · intro p q hpq y hy z _
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
        antipode_apply_of_mem_of_le h_comul h_zero (n := n) (by omega) hy]

/-- The second antipode identity `id * S = η ∘ ε` for the antipode of a connected graded
bialgebra, in the convolution ring. -/
theorem id_convMul_antipode :
    (toConv LinearMap.id * toConv (antipode 𝒜) : WithConv (A →ₗ[R] A)) = 1 := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous n x =>
    have hx := x.2
    change LinearMap.mul' R A
      (TensorProduct.map LinearMap.id (antipode 𝒜) (comul (x : A))) = _
    rw [eqOn_tensorGrading
      (G := TensorProduct.map LinearMap.id (∑ k ∈ Finset.range (n + 1), oneSubId R A ^ k).ofConv)
      ?_ (h_comul n x hx)]
    · change (toConv LinearMap.id * ∑ k ∈ Finset.range (n + 1), oneSubId R A ^ k).ofConv
        (x : A) = _
      rw [toConv_id_eq, mul_neg_geom_sum, ofConv_sub, LinearMap.sub_apply,
        pow_oneSubId_apply_eq_zero h_comul h_zero (Nat.lt_succ_self n) hx, sub_zero]
    · intro p q hpq y _ z hz
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
        antipode_apply_of_mem_of_le h_comul h_zero (n := n) (by omega) hz]

end Axioms

variable (𝒜) in
/-- **A connected graded bialgebra is a Hopf algebra.** Let `A` be a bialgebra over a commutative
ring `R` that is the direct sum of submodules `𝒜 n` indexed by the natural numbers. If the
coproduct sends `𝒜 n` into the sum of the `𝒜 p ⊗ 𝒜 q` with `p + q = n`, and if `𝒜 0` consists
of the scalars, then `A` is a Hopf algebra, with the antipode `ConnectedGraded.antipode 𝒜`. -/
noncomputable abbrev hopfAlgebra
    (h_comul : ∀ n, ∀ x ∈ 𝒜 n, comul (R := R) x ∈ tensorGrading 𝒜 𝒜 n) (h_zero : 𝒜 0 ≤ 1) :
    HopfAlgebra R A where
  antipode := antipode 𝒜
  mul_antipode_rTensor_comul := congrArg ofConv (antipode_convMul_id h_comul h_zero)
  mul_antipode_lTensor_comul := congrArg ofConv (id_convMul_antipode h_comul h_zero)

end ConnectedGraded

end MotivicCoaction
