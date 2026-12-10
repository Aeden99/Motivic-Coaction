/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Iterated.Coassoc
public import MotivicCoaction.Iterated.TensorGrading
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading by length on formal iterated integrals

The algebra `IteratedIntegral R S` is graded by the length of words: the formal iterated
integral `𝕀(a; a₁, …, aₘ; b)` has degree `m`, and a product of generators has the sum of their
degrees. This file constructs the grading and shows that it makes `IteratedIntegral R S` a
connected graded bialgebra:

* the homogeneous components form a graded algebra, an instance of Mathlib's `GradedAlgebra`;
* the component of degree `0` consists of the scalars;
* Goncharov's coproduct sends the component of degree `n` into the sum of the tensor products
  of the components of degrees `p` and `q` with `p + q = n`;
* the counit vanishes on the components of positive degree.

The third statement holds because a subword `U` of `w` and the gaps that it cuts out have total
length `|w| - |U|`, the selected letters being the only letters of `w` that are in no gap.

## Main definitions

* `MotivicCoaction.IteratedIntegral.Index.length`: the length of the word of a generator.
* `MotivicCoaction.IteratedIntegral.grading R S n`: the submodule of `IteratedIntegral R S`
  spanned by the products of generators of total length `n`.
* `MotivicCoaction.IteratedIntegral.instGradedAlgebra`: the graded algebra structure.

## Main statements

* `MotivicCoaction.IteratedIntegral.I_mem_grading`: the formal iterated integral `𝕀(a; w; b)`
  is homogeneous of degree `|w|`.
* `MotivicCoaction.IteratedIntegral.grading_zero`: the component of degree `0` is the image of
  `R`, so the graded bialgebra is connected.
* `MotivicCoaction.IteratedIntegral.comul_mem_tensorGrading`: the coproduct is homogeneous of
  degree `0`.
* `MotivicCoaction.IteratedIntegral.counit_eq_zero_of_mem_grading`: the counit vanishes in
  positive degrees.
-/

@[expose] public section

open scoped TensorProduct

open Coalgebra

namespace MotivicCoaction

namespace IteratedIntegral

section GapSum

variable {R : Type*} [CommSemiring R] {S : Type*}
  {M : Type*} [Semiring M] [Algebra R M] {N : Type*} [Semiring N] [Algebra R N]
  {𝒜 : ℕ → Submodule R M} {ℬ : ℕ → Submodule R N}

/-- A gap sum is homogeneous if its three functions are: if `f U` has degree `c + |U|`, if
`k g r` has degree `d + |g|` and if `j l g r` has degree `|g|`, then the gap sum over the
subwords of `w` has degree `c + d + |w|`. -/
theorem gapSum_mem_tensorGrading [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
    {j : S → List S → S → N} (hj : ∀ l g r, j l g r ∈ ℬ g.length) (b : S)
    {f : List S → M} {c : ℕ} (hf : ∀ U, f U ∈ 𝒜 (c + U.length))
    {k : List S → S → N} {d : ℕ} (hk : ∀ g r, k g r ∈ ℬ (d + g.length)) (w : List S) {n : ℕ}
    (h : c + d + w.length = n) : gapSum R j b f k w ∈ tensorGrading 𝒜 ℬ n := by
  induction w generalizing f c k d n with
  | nil => exact tmul_mem_tensorGrading (hf []) (hk [] b) (by simpa using h)
  | cons x w ih =>
    rw [gapSum_cons]
    refine add_mem ?_ ?_
    · refine ih (c := c) hf (d := d + 1) (fun g r => ?_) (by simp at h; omega)
      have := hk (x :: g) r
      rwa [List.length_cons, ← add_assoc, add_right_comm] at this
    · refine mul_mem_tensorGrading
        (tmul_mem_tensorGrading SetLike.GradedOne.one_mem (hk [] x) rfl)
        (ih (c := c + 1) (fun U => ?_) (d := 0) (fun g r => ?_) rfl) (by simp at h ⊢; omega)
      · have := hf (x :: U)
        rwa [List.length_cons, ← add_assoc, add_right_comm] at this
      · simpa using hj x g r

end GapSum

variable {R : Type*} [CommSemiring R] {S : Type*}

/-- The length of the word of a generator: the generator `𝕀(a; a₁, …, aₘ; b)` has length `m`. -/
def Index.length (i : Index S) : ℕ := i.tail.length + 1

variable (R S) in
/-- The homogeneous component of degree `n` of the algebra of formal iterated integrals, for the
grading by length: the submodule spanned by the products of generators whose words have total
length `n`. -/
noncomputable def grading (n : ℕ) : Submodule R (IteratedIntegral R S) :=
  Submodule.span R
    {p | ∃ l : List (Index S), (l.map Index.length).sum = n ∧ (l.map (gen R)).prod = p}

/-- A product of generators is homogeneous of degree the total length of their words. -/
theorem prod_gen_mem_grading (l : List (Index S)) :
    (l.map (gen R)).prod ∈ grading R S (l.map Index.length).sum :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

theorem one_mem_grading : (1 : IteratedIntegral R S) ∈ grading R S 0 :=
  prod_gen_mem_grading []

/-- A generator is homogeneous of degree the length of its word. -/
theorem gen_mem_grading (i : Index S) : gen R i ∈ grading R S i.length := by
  simpa using prod_gen_mem_grading (R := R) [i]

/-- The formal iterated integral `𝕀(a; w; b)` is homogeneous of degree the length of `w`. -/
theorem I_mem_grading (a : S) (w : List S) (b : S) : I R a w b ∈ grading R S w.length := by
  cases w with
  | nil => exact one_mem_grading
  | cons x w => exact gen_mem_grading ⟨a, x, w, b⟩

theorem mul_mem_grading {m n : ℕ} {p q : IteratedIntegral R S} (hp : p ∈ grading R S m)
    (hq : q ∈ grading R S n) : p * q ∈ grading R S (m + n) := by
  have key : grading R S m * grading R S n ≤ grading R S (m + n) := by
    rw [grading, grading, Submodule.span_mul_span]
    refine Submodule.span_le.mpr (Set.mul_subset_iff.mpr ?_)
    rintro _ ⟨l, rfl, rfl⟩ _ ⟨l', rfl, rfl⟩
    exact Submodule.subset_span ⟨l ++ l', by simp, by simp⟩
  exact key (Submodule.mul_mem_mul hp hq)

variable (R S) in
/-- The homogeneous components of the algebra of formal iterated integrals contain `1` in
degree `0` and are stable under products, with addition of the degrees. -/
instance instGradedMonoid : SetLike.GradedMonoid (grading R S) where
  one_mem := one_mem_grading
  mul_mem _ _ _ _ := mul_mem_grading

section GradedAlgebra

open DirectSum

variable (R S) in
/-- The decomposition of an element of the algebra of formal iterated integrals into its
homogeneous components, as a homomorphism of algebras to the direct sum of the components. It
sends a generator to itself, placed in the degree given by the length of its word. -/
noncomputable def decomposeAlgHom : IteratedIntegral R S →ₐ[R] ⨁ n, grading R S n :=
  lift fun i => DirectSum.of (fun n => grading R S n) i.length ⟨gen R i, gen_mem_grading i⟩

@[simp]
theorem decomposeAlgHom_gen (i : Index S) :
    decomposeAlgHom R S (gen R i) =
      DirectSum.of (fun n => grading R S n) i.length ⟨gen R i, gen_mem_grading i⟩ :=
  lift_gen _ i

theorem decomposeAlgHom_prod_gen (l : List (Index S)) :
    decomposeAlgHom R S (l.map (gen R)).prod =
      DirectSum.of (fun n => grading R S n) (l.map Index.length).sum
        ⟨(l.map (gen R)).prod, prod_gen_mem_grading l⟩ := by
  induction l with
  | nil => exact map_one (decomposeAlgHom R S)
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, decomposeAlgHom_gen, ih,
      DirectSum.of_mul_of]
    rfl

theorem decomposeAlgHom_of_mem {n : ℕ} {p : IteratedIntegral R S} (hp : p ∈ grading R S n) :
    decomposeAlgHom R S p = DirectSum.of (fun n => grading R S n) n ⟨p, hp⟩ := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, rfl, rfl⟩ := hp
    exact decomposeAlgHom_prod_gen l
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add p q hp hq ihp ihq =>
    rw [map_add, ihp, ihq, ← map_add]
    rfl
  | smul r p hp ihp =>
    rw [map_smul, ihp, ← DirectSum.of_smul]
    rfl

variable (R S) in
/-- The algebra of formal iterated integrals is a graded algebra for the grading by length. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (grading R S) :=
  GradedAlgebra.ofAlgHom (grading R S) (decomposeAlgHom R S)
    (algHom_ext fun i => by simp)
    (fun _ p => decomposeAlgHom_of_mem p.2)

end GradedAlgebra

section Connected

theorem eq_nil_of_sum_length_eq_zero {l : List (Index S)} (h : (l.map Index.length).sum = 0) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons i l => simp [Index.length] at h

variable (R S) in
/-- The algebra of formal iterated integrals is connected: its component of degree `0` consists
of the scalars. -/
theorem grading_zero : grading R S 0 = 1 := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.one_le.mpr one_mem_grading)
  rintro _ ⟨l, hl, rfl⟩
  rw [eq_nil_of_sum_length_eq_zero hl]
  exact Submodule.one_le.mp le_rfl

/-- An element of the algebra of formal iterated integrals is homogeneous of degree `0` if and
only if it is a scalar. -/
theorem mem_grading_zero_iff {p : IteratedIntegral R S} :
    p ∈ grading R S 0 ↔ ∃ r : R, algebraMap R (IteratedIntegral R S) r = p := by
  rw [grading_zero, Submodule.mem_one]

end Connected

section Coalgebra

/-- The coproduct of a product of generators is homogeneous of the same degree. -/
theorem comul_prod_gen_mem_tensorGrading (l : List (Index S)) :
    comul (R := R) (l.map (gen R)).prod ∈
      tensorGrading (grading R S) (grading R S) (l.map Index.length).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def]
    exact tmul_mem_tensorGrading one_mem_grading one_mem_grading rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Bialgebra.comul_mul]
    refine mul_mem_tensorGrading ?_ ih rfl
    rw [gen_eq_I, comul_I]
    exact gapSum_mem_tensorGrading I_mem_grading i.right (c := 0) (d := 0)
      (fun U => by simpa using I_mem_grading i.left U i.right)
      (fun g r => by simpa using I_mem_grading i.left g r) _ (by simp [Index.length])

/-- **Goncharov's coproduct is homogeneous for the grading by length**: it sends the component
of degree `n` into the sum of the tensor products of the components of degrees `p` and `q` with
`p + q = n`. -/
theorem comul_mem_tensorGrading {n : ℕ} {p : IteratedIntegral R S} (hp : p ∈ grading R S n) :
    comul (R := R) p ∈ tensorGrading (grading R S) (grading R S) n := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, rfl, rfl⟩ := hp
    exact comul_prod_gen_mem_tensorGrading l
  | zero => simp
  | add p q _ _ ihp ihq =>
    rw [map_add]
    exact add_mem ihp ihq
  | smul r p _ ihp =>
    rw [map_smul]
    exact Submodule.smul_mem _ r ihp

/-- The counit vanishes on the homogeneous elements of positive degree. -/
theorem counit_eq_zero_of_mem_grading {n : ℕ} (hn : n ≠ 0) {p : IteratedIntegral R S}
    (hp : p ∈ grading R S n) : counit (R := R) p = 0 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, rfl, rfl⟩ := hp
    cases l with
    | nil => simp at hn
    | cons i l =>
      simp only [List.map_cons, List.prod_cons, Bialgebra.counit_mul]
      rw [gen_eq_I, counit_I_cons, zero_mul]
  | zero => simp
  | add p q _ _ ihp ihq => rw [map_add, ihp, ihq, add_zero]
  | smul r p _ ihp => rw [map_smul, ihp, smul_zero]

end Coalgebra

end IteratedIntegral

end MotivicCoaction
