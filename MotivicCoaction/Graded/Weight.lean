/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Graded.Realization
public import MotivicCoaction.Iterated.TensorGrading

/-!
# The weight grading on formal de Rham periods

Let `X` be a graded realization (`MotivicCoaction.GradedRealization`). If `ω` lies in the piece of
weight `b` of the de Rham module and `η` is a functional of weight `a`, that is, `η` vanishes on
every piece of weight different from `a`, the generator `[X, η, ω]^𝔡𝔯` is said to have weight
`b - a`. This file shows that this defines a grading of the formal de Rham periods
`𝒫^𝔡𝔯 = GradedRealization.DeRhamPeriods R K`, for which the coproduct is homogeneous and the
counit vanishes outside weight `0`.

**The weight submodules.** `weight R K n` is the submodule of `𝒫^𝔡𝔯` spanned by the generators of
weight `n`.

**The decomposition.** Every generator splits into homogeneous ones. With `πₙ` the projection of
the de Rham module onto its piece of weight `n`,

`[X, η, ω]^𝔡𝔯 = ∑ a b, [X, η ∘ πₐ, π_b ω]^𝔡𝔯`,

and the term with indices `a`, `b` has weight `b - a`. The sums are finite, because only finitely
many pieces of `X` are nonzero. Placing every term in its weight defines, on generators, a map
`𝒫^𝔡𝔯 → ⨁ n, weight n`. It respects the relations: for a morphism `f : X ⟶ Y` of graded
realizations, `f πₙ = πₙ f`, so the relation `[X, γ ∘ f, v] = [Y, γ, f v]` holds between the
homogeneous parts of both sides separately. This is the place where it matters that only
morphisms preserving the weight pieces are allowed: the relations of formal matrix coefficients
are homogeneous. The map is constructed with `MatrixCoeff.lift`, and it is inverse to the sum
map, so `𝒫^𝔡𝔯` is the direct sum of the `weight n` (`GradedRealization.isInternal_weight`).

**The coproduct.** For any basis `(eᵢ)` of the de Rham module of `X`,

`Δ [X, η, ω]^𝔡𝔯 = ∑ p ∑ i, [X, η, πₚ eᵢ]^𝔡𝔯 ⊗ [X, eᵢ* ∘ πₚ, ω]^𝔡𝔯`,

by the dinaturality of the coevaluation applied to `πₚ`. If `η` has weight `a` and `ω` weight
`b`, the two factors have weights `p - a` and `b - p`, whose sum is `b - a`. So `Δ` sends
`weight n` into `∑_{p + q = n} weight p ⊗ weight q`, the component `tensorGrading` of
`MotivicCoaction.Iterated.TensorGrading`. The proof needs no basis made of homogeneous vectors,
and no assumption on the weight pieces beyond the direct sum decomposition.

**The counit.** `ε [X, η, ω]^𝔡𝔯 = η ω`, which vanishes when `η` has weight `a`, `ω` has weight
`b` and `a ≠ b`.

In the motivic setting the de Rham periods of mixed Tate motives are concentrated in weights
`≥ 0`: for `η` of weight `a > b` and `ω` of weight `b`, the relation attached to the inclusion of
the sub-object `W_b X` into `X` makes `[X, η, ω]^𝔡𝔯` vanish. A graded realization need not have
such sub-objects, since it carries no weight filtration on the Betti side, so no positivity
statement is made here.

## Main definitions

* `MotivicCoaction.GradedRealization.weight`: the formal de Rham periods of weight `n`.
* `MotivicCoaction.GradedRealization.decomposeWeight`: the decomposition into weights.
* `MotivicCoaction.GradedRealization.instDecompositionWeight`: the grading, an instance of
  `DirectSum.Decomposition`.

## Main statements

* `MotivicCoaction.GradedRealization.pdr_mem_weight`: a generator `[X, η, ω]^𝔡𝔯` with `η` of
  weight `a` and `ω` of weight `b` has weight `b - a`.
* `MotivicCoaction.GradedRealization.decomposeWeight_of_mem`: the decomposition of a homogeneous
  element is the element itself.
* `MotivicCoaction.GradedRealization.isInternal_weight`: the formal de Rham periods are the
  direct sum of the weight submodules.
* `MotivicCoaction.GradedRealization.comul_pdr_eq_sum_proj`: the coproduct of a generator as a
  sum of tensor products of homogeneous generators.
* `MotivicCoaction.GradedRealization.tmul_mem_tensorGrading_of_basis`: in a basis made of
  homogeneous vectors, every term of the coproduct of a homogeneous generator is homogeneous.
* `MotivicCoaction.GradedRealization.comul_mem_tensorGrading`: the coproduct is homogeneous.
* `MotivicCoaction.GradedRealization.counit_eq_zero_of_mem_weight`: the counit vanishes in
  nonzero weight.
-/

@[expose] public section

open scoped TensorProduct DirectSum

open Module CategoryTheory

namespace MotivicCoaction

namespace GradedRealization

universe u v w

variable {R : Type u} {K : Type v} [CommRing R] [AddCommGroup K] [Module R K]

section Weight

variable (R K) in
/-- The formal de Rham periods of weight `n`: the submodule spanned by the generators
`[X, η, ω]^𝔡𝔯` with `ω` of weight `b` and `η` a functional of weight `a`, where `b - a = n`. -/
noncomputable def weight (n : ℤ) : Submodule R (DeRhamPeriods.{u, v, w} R K) :=
  Submodule.span R {x | ∃ (X : GradedRealization.{u, v, w} R K) (a b : ℤ) (η : Dual R X.dR)
    (ω : X.dR), η ∈ X.dualWt a ∧ ω ∈ X.wt b ∧ b - a = n ∧ pdr X η ω = x}

/-- **A generator `[X, η, ω]^𝔡𝔯` with `η` of weight `a` and `ω` of weight `b` has weight
`b - a`.** -/
theorem pdr_mem_weight {X : GradedRealization.{u, v, w} R K} {a b n : ℤ} {η : Dual R X.dR}
    {ω : X.dR} (hη : η ∈ X.dualWt a) (hω : ω ∈ X.wt b) (h : b - a = n) :
    pdr X η ω ∈ weight R K n :=
  Submodule.subset_span ⟨X, a, b, η, ω, hη, hω, h, rfl⟩

end Weight

section Decomposition

/-! ### The decomposition of the generators of one graded realization -/

variable (X : GradedRealization.{u, v, w} R K)

/-- The part of weight `b - a` of the generators of `X`, as a linear map to the formal de Rham
periods of weight `b - a`: `η ⊗ ω ↦ [X, η ∘ πₐ, π_b ω]^𝔡𝔯`. -/
noncomputable def homog (a b : ℤ) : Dual R X.dR ⊗[R] X.dR →ₗ[R] weight R K (b - a) :=
  LinearMap.codRestrict (weight R K (b - a))
    (MatrixCoeff.of (deRhamFibre R K) (deRhamFibre R K) X ∘ₗ
      TensorProduct.map (X.proj a).dualMap (X.proj b)) fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul η ω =>
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.dualMap_apply',
        MatrixCoeff.of_tmul]
      exact pdr_mem_weight (X.comp_proj_mem_dualWt η a) (X.proj_mem b ω) rfl
    | add s t hs ht => rw [map_add]; exact add_mem hs ht

@[simp]
theorem coe_homog_tmul (a b : ℤ) (η : Dual R X.dR) (ω : X.dR) :
    (X.homog a b (η ⊗ₜ[R] ω) : DeRhamPeriods R K) = pdr X (η ∘ₗ X.proj a) (X.proj b ω) := by
  rw [homog, LinearMap.codRestrict_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.dualMap_apply', MatrixCoeff.of_tmul]
  rfl

/-- The part of weight `b - a` of the generators of `X`, placed in the direct sum of the weight
submodules. -/
noncomputable def term (a b : ℤ) : Dual R X.dR ⊗[R] X.dR →ₗ[R] ⨁ n, weight R K n :=
  DirectSum.lof R ℤ (fun n => weight R K n) (b - a) ∘ₗ X.homog a b

theorem term_tmul (a b : ℤ) (η : Dual R X.dR) (ω : X.dR) :
    X.term a b (η ⊗ₜ[R] ω) =
      DirectSum.lof R ℤ (fun n => weight R K n) (b - a) (X.homog a b (η ⊗ₜ[R] ω)) :=
  rfl

theorem term_eq_zero_of_left {a : ℤ} (ha : a ∉ X.weights) (b : ℤ) : X.term a b = 0 := by
  refine TensorProduct.ext' fun η ω => ?_
  rw [term_tmul, LinearMap.zero_apply]
  have h : X.homog a b (η ⊗ₜ[R] ω) = 0 := Subtype.ext <| by simp [X.proj_eq_zero ha]
  rw [h, map_zero]

theorem term_eq_zero_of_right (a : ℤ) {b : ℤ} (hb : b ∉ X.weights) : X.term a b = 0 := by
  refine TensorProduct.ext' fun η ω => ?_
  rw [term_tmul, LinearMap.zero_apply]
  have h : X.homog a b (η ⊗ₜ[R] ω) = 0 := Subtype.ext <| by simp [X.proj_eq_zero hb]
  rw [h, map_zero]

/-- The decomposition of the generators of `X` into homogeneous parts,
`η ⊗ ω ↦ ∑ a b, [X, η ∘ πₐ, π_b ω]^𝔡𝔯`, with the term of indices `a`, `b` placed in weight
`b - a`. The sums run over the finite set `X.weights`. -/
noncomputable def decompAt : Dual R X.dR ⊗[R] X.dR →ₗ[R] ⨁ n, weight R K n :=
  ∑ a ∈ X.weights, ∑ b ∈ X.weights, X.term a b

/-- The decomposition of the generators of `X` can be computed over any finite set of weights
containing `X.weights`. -/
theorem decompAt_eq {s : Finset ℤ} (hs : X.weights ⊆ s) :
    X.decompAt = ∑ a ∈ s, ∑ b ∈ s, X.term a b := by
  rw [decompAt]
  calc ∑ a ∈ X.weights, ∑ b ∈ X.weights, X.term a b
      = ∑ a ∈ X.weights, ∑ b ∈ s, X.term a b :=
        Finset.sum_congr rfl fun a _ =>
          Finset.sum_subset hs fun b _ hb => X.term_eq_zero_of_right a hb
    _ = ∑ a ∈ s, ∑ b ∈ s, X.term a b :=
        Finset.sum_subset hs fun a _ ha =>
          Finset.sum_eq_zero fun b _ => X.term_eq_zero_of_left ha b

/-- The decomposition of generators respects the relation attached to every morphism of graded
realizations, because morphisms commute with the projections onto the weight pieces. -/
theorem decompAt_compat (X Y : GradedRealization.{u, v, w} R K) (f : X ⟶ Y)
    (γ : Dual R Y.dR) (v : X.dR) :
    X.decompAt ((γ ∘ₗ Realization.Hom.deRham (Hom.toHom f)) ⊗ₜ[R] v) =
      Y.decompAt (γ ⊗ₜ[R] Realization.Hom.deRham (Hom.toHom f) v) := by
  have hX : X.weights ⊆ X.weights ∪ Y.weights := Finset.subset_union_left
  have hY : Y.weights ⊆ X.weights ∪ Y.weights := Finset.subset_union_right
  rw [X.decompAt_eq hX, Y.decompAt_eq hY]
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [term_tmul, term_tmul]
  congr 1
  refine Subtype.ext ?_
  have h : (γ ∘ₗ Realization.Hom.deRham (Hom.toHom f)) ∘ₗ X.proj a =
      (γ ∘ₗ Y.proj a) ∘ₗ Realization.Hom.deRham (Hom.toHom f) :=
    LinearMap.ext fun x => by simp only [LinearMap.comp_apply, deRham_proj]
  rw [coe_homog_tmul, coe_homog_tmul, h, pdr_comp, deRham_proj]

end Decomposition

section Grading

variable (R K) in
/-- **The decomposition of formal de Rham periods by weight**, a linear map to the direct sum of
the weight submodules. It is defined on generators with `MatrixCoeff.lift`:
`[X, η, ω]^𝔡𝔯 ↦ ∑ a b, [X, η ∘ πₐ, π_b ω]^𝔡𝔯`, with the term of indices `a`, `b` placed in
weight `b - a`. -/
noncomputable def decomposeWeight : DeRhamPeriods.{u, v, w} R K →ₗ[R] ⨁ n, weight R K n :=
  MatrixCoeff.lift (F := deRhamFibre R K) (G := deRhamFibre R K) (fun X => X.decompAt)
    fun X Y f γ v => by exact decompAt_compat X Y f γ v

theorem decomposeWeight_pdr (X : GradedRealization.{u, v, w} R K) (η : Dual R X.dR)
    (ω : X.dR) : decomposeWeight R K (pdr X η ω) = X.decompAt (η ⊗ₜ[R] ω) := by
  rw [decomposeWeight, pdr, MatrixCoeff.lift_mk]

/-- The decomposition of a homogeneous generator is the generator itself, placed in its
weight. -/
theorem decomposeWeight_pdr_of_mem {X : GradedRealization.{u, v, w} R K} {a b : ℤ}
    {η : Dual R X.dR} {ω : X.dR} (hη : η ∈ X.dualWt a) (hω : ω ∈ X.wt b) :
    decomposeWeight R K (pdr X η ω) =
      DirectSum.lof R ℤ (fun n => weight R K n) (b - a) ⟨pdr X η ω, pdr_mem_weight hη hω rfl⟩ := by
  set s := insert a (insert b X.weights)
  have hs : X.weights ⊆ s := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have ha : a ∈ s := Finset.mem_insert_self _ _
  have hb : b ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h₁ : ∀ a' ∈ s, a' ≠ a → ∑ b' ∈ s, X.term a' b' (η ⊗ₜ[R] ω) = 0 := by
    intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    have h : X.homog a' b' (η ⊗ₜ[R] ω) = 0 :=
      Subtype.ext <| by simp [comp_proj_eq_zero_of_mem_dualWt hη ha']
    rw [term_tmul, h, map_zero]
  have h₂ : ∀ b' ∈ s, b' ≠ b → X.term a b' (η ⊗ₜ[R] ω) = 0 := by
    intro b' _ hb'
    have h : X.homog a b' (η ⊗ₜ[R] ω) = 0 :=
      Subtype.ext <| by simp [proj_of_mem_ne hω (Ne.symm hb')]
    rw [term_tmul, h, map_zero]
  rw [decomposeWeight_pdr, X.decompAt_eq hs]
  simp only [LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem a ha h₁, Finset.sum_eq_single_of_mem b hb h₂, term_tmul]
  congr 1
  exact Subtype.ext <| by simp [comp_proj_of_mem_dualWt hη, proj_of_mem hω]

/-- **The decomposition of a homogeneous element of weight `n` is the element itself, placed in
weight `n`.** -/
theorem decomposeWeight_of_mem {n : ℤ} {x : DeRhamPeriods.{u, v, w} R K}
    (hx : x ∈ weight R K n) :
    decomposeWeight R K x = DirectSum.lof R ℤ (fun n => weight R K n) n ⟨x, hx⟩ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, a, b, η, ω, hη, hω, rfl, rfl⟩ := hx
    exact decomposeWeight_pdr_of_mem hη hω
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy ihx ihy =>
    rw [map_add, ihx, ihy, ← map_add]
    rfl
  | smul r x hx ihx =>
    rw [map_smul, ihx, ← map_smul]
    rfl

/-- Summing the homogeneous components of the decomposition gives back the formal de Rham
period: a generator is the sum of its homogeneous parts. -/
theorem coeLinearMap_comp_decomposeWeight :
    DirectSum.coeLinearMap (weight.{u, v, w} R K) ∘ₗ decomposeWeight R K = LinearMap.id := by
  refine MatrixCoeff.hom_ext fun X η ω => ?_
  change DirectSum.coeLinearMap _ (decomposeWeight R K (pdr X η ω)) = pdr X η ω
  rw [decomposeWeight_pdr, decompAt]
  simp only [LinearMap.sum_apply, map_sum, term_tmul, DirectSum.lof_eq_of,
    DirectSum.coeLinearMap_of, coe_homog_tmul]
  simp only [← pdr_sum_right, X.sum_proj subset_rfl, ← pdr_sum_left, X.sum_comp_proj subset_rfl]

/-- Decomposing a sum of homogeneous elements gives back the summands. -/
theorem decomposeWeight_comp_coeLinearMap :
    decomposeWeight R K ∘ₗ DirectSum.coeLinearMap (weight.{u, v, w} R K) = LinearMap.id := by
  refine DirectSum.linearMap_ext R fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of,
    DirectSum.coeLinearMap_of]
  exact decomposeWeight_of_mem x.2

variable (R K) in
/-- **The formal de Rham periods of graded realizations are graded by weight**: they are the
direct sum of the weight submodules, with the decomposition `decomposeWeight`. -/
noncomputable instance instDecompositionWeight :
    DirectSum.Decomposition (weight.{u, v, w} R K) :=
  DirectSum.Decomposition.ofLinearMap _ (decomposeWeight R K) coeLinearMap_comp_decomposeWeight
    decomposeWeight_comp_coeLinearMap

theorem decompose_weight_eq (x : DeRhamPeriods.{u, v, w} R K) :
    DirectSum.decompose (weight R K) x = decomposeWeight R K x :=
  rfl

variable (R K) in
/-- The formal de Rham periods of graded realizations are the internal direct sum of the weight
submodules. -/
theorem isInternal_weight : DirectSum.IsInternal (weight.{u, v, w} R K) :=
  DirectSum.Decomposition.isInternal _

end Grading

section Coalgebra

variable (X : GradedRealization.{u, v, w} R K)

/-- The dinaturality of the coevaluation for the projection `πₚ`, in the form used for the
coproduct: in the expansion of `Δ [X, η, πₚ v]^𝔡𝔯` the dual basis can be replaced by its
components of weight `p`. -/
theorem sum_pdr_proj_tmul {ι : Type*} [Fintype ι] (e : Basis ι R X.dR) (η : Dual R X.dR)
    (ω : X.dR) (p : ℤ) :
    ∑ i, pdr X η (X.proj p (e i)) ⊗ₜ[R] pdr X (e.coord i) ω =
      ∑ i, pdr X η (X.proj p (e i)) ⊗ₜ[R] pdr X (e.coord i ∘ₗ X.proj p) ω := by
  have key := congrArg
    (TensorProduct.map
      ((MatrixCoeff.of (deRhamFibre R K) (deRhamFibre R K) X ∘ₗ
        TensorProduct.mk R (Dual R X.dR) X.dR η) ∘ₗ X.proj p)
      (MatrixCoeff.of (deRhamFibre R K) (deRhamFibre R K) X ∘ₗ
        (TensorProduct.mk R (Dual R X.dR) X.dR).flip ω))
    (sum_map_tmul_coord e e (X.proj p))
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
    LinearMap.flip_apply, proj_proj] at key
  exact key

/-- **The coproduct of a generator, in homogeneous pieces.** For any finite basis `(eᵢ)` of the
de Rham module,
`Δ [X, η, ω]^𝔡𝔯 = ∑ p ∑ i, [X, η, πₚ eᵢ]^𝔡𝔯 ⊗ [X, eᵢ* ∘ πₚ, ω]^𝔡𝔯`,
where `p` runs over `X.weights`. The vectors `πₚ eᵢ` have weight `p` and the functionals
`eᵢ* ∘ πₚ` have weight `p`, so if `η` has weight `a` and `ω` weight `b`, the two factors have
weights `p - a` and `b - p`. -/
theorem comul_pdr_eq_sum_proj {ι : Type*} [Fintype ι] (e : Basis ι R X.dR) (η : Dual R X.dR)
    (ω : X.dR) :
    Coalgebra.comul (R := R) (pdr X η ω) =
      ∑ p ∈ X.weights, ∑ i, pdr X η (X.proj p (e i)) ⊗ₜ[R] pdr X (e.coord i ∘ₗ X.proj p) ω := by
  rw [comul_pdr X e]
  calc ∑ i, pdr X η (e i) ⊗ₜ[R] pdr X (e.coord i) ω
      = ∑ i, ∑ p ∈ X.weights, pdr X η (X.proj p (e i)) ⊗ₜ[R] pdr X (e.coord i) ω := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← X.sum_proj subset_rfl (e i)]
        rw [pdr_sum_right, TensorProduct.sum_tmul]
    _ = ∑ p ∈ X.weights, ∑ i, pdr X η (X.proj p (e i)) ⊗ₜ[R] pdr X (e.coord i) ω :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun p _ => X.sum_pdr_proj_tmul e η ω p

/-- **The coproduct of a homogeneous generator is homogeneous**: if `η` has weight `a` and `ω`
has weight `b`, then `Δ [X, η, ω]^𝔡𝔯` lies in `∑_{p + q = b - a} weight p ⊗ weight q`. -/
theorem comul_pdr_mem_tensorGrading {a b : ℤ} {η : Dual R X.dR} {ω : X.dR}
    (hη : η ∈ X.dualWt a) (hω : ω ∈ X.wt b) :
    Coalgebra.comul (R := R) (pdr X η ω) ∈ tensorGrading (weight R K) (weight R K) (b - a) := by
  rw [X.comul_pdr_eq_sum_proj (Free.chooseBasis R X.dR)]
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun i _ => ?_
  exact tmul_mem_tensorGrading (pdr_mem_weight hη (X.proj_mem p _) rfl)
    (pdr_mem_weight (X.comp_proj_mem_dualWt _ p) hω rfl) (by omega)

/-- **The coproduct in a homogeneous basis.** If every vector `eᵢ` of a basis of the de Rham
module has weight `dᵢ`, every term of `Δ [X, η, ω]^𝔡𝔯 = ∑ i, [X, η, eᵢ]^𝔡𝔯 ⊗ [X, eᵢ*, ω]^𝔡𝔯` is
homogeneous: for `η` of weight `a` and `ω` of weight `b` the two factors have weights `dᵢ - a`
and `b - dᵢ`, because the dual basis is homogeneous too. -/
theorem tmul_mem_tensorGrading_of_basis {ι : Type*} (e : Basis ι R X.dR) {d : ι → ℤ}
    (he : ∀ i, e i ∈ X.wt (d i)) {a b : ℤ} {η : Dual R X.dR} {ω : X.dR} (hη : η ∈ X.dualWt a)
    (hω : ω ∈ X.wt b) (i : ι) :
    pdr X η (e i) ⊗ₜ[R] pdr X (e.coord i) ω ∈ tensorGrading (weight R K) (weight R K) (b - a) :=
  tmul_mem_tensorGrading (pdr_mem_weight hη (he i) rfl)
    (pdr_mem_weight (X.coord_mem_dualWt e he i) hω rfl) (by omega)

variable {X}

/-- **The coproduct of formal de Rham periods is homogeneous for the weight**: it sends the
formal de Rham periods of weight `n` into `∑_{p + q = n} weight p ⊗ weight q`. -/
theorem comul_mem_tensorGrading {n : ℤ} {x : DeRhamPeriods.{u, v, w} R K}
    (hx : x ∈ weight R K n) :
    Coalgebra.comul (R := R) x ∈ tensorGrading (weight R K) (weight R K) n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, a, b, η, ω, hη, hω, rfl, rfl⟩ := hx
    exact X.comul_pdr_mem_tensorGrading hη hω
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- **The counit vanishes in nonzero weight**: `ε [X, η, ω]^𝔡𝔯 = η ω` is zero when `η` and `ω`
have different weights. -/
theorem counit_eq_zero_of_mem_weight {n : ℤ} (hn : n ≠ 0) {x : DeRhamPeriods.{u, v, w} R K}
    (hx : x ∈ weight R K n) : Coalgebra.counit (R := R) x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, a, b, η, ω, hη, hω, rfl, rfl⟩ := hx
    rw [counit_pdr]
    exact apply_eq_zero_of_mem_dualWt hη hω fun h => hn (by omega)
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

end Coalgebra

end GradedRealization

end MotivicCoaction
