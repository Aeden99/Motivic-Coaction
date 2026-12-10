/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Graded.Weight
public import MotivicCoaction.Realization.TensorHom
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Tensor products of graded realizations

**The tensor product of two decompositions.** Let `M` and `N` be modules with direct sum
decompositions `M = ⨁ p, 𝒜 p` and `N = ⨁ q, ℬ q`, indexed by an additive commutative monoid. The
component of degree `n` of `M ⊗ N` is the submodule `tensorGrading 𝒜 ℬ n` spanned by the pure
tensors `x ⊗ y` with `x ∈ 𝒜 p`, `y ∈ ℬ q` and `p + q = n`
(`MotivicCoaction.Iterated.TensorGrading`). This file shows that `M ⊗ N` is the direct sum of
these components. The decomposition sends `x ⊗ y` to `∑ p q, πₚ x ⊗ π_q y`, with the term of
indices `p`, `q` placed in degree `p + q`, where `πₚ` and `π_q` are the projections onto the
pieces. It is built from the isomorphism `(⨁ p, 𝒜 p) ⊗ (⨁ q, ℬ q) ≅ ⨁ (p, q), 𝒜 p ⊗ ℬ q` of
Mathlib (`TensorProduct.directSum`), so no finiteness is needed. Its two defining properties are
checked on homogeneous elements: the decomposition of `x ⊗ y`, for `x` of degree `p` and `y` of
degree `q`, is `x ⊗ y` itself placed in degree `p + q`, and both `M` and `N` are spanned by
homogeneous elements. When `M` and `N` are graded algebras, so is `M ⊗ N`.

**Graded realizations.** For graded realizations `X` and `Y` (`MotivicCoaction.GradedRealization`)
the tensor product realization `X ⊗ Y` (`MotivicCoaction.Realization.tensor`) has de Rham module
`X.dR ⊗ Y.dR`, and it is graded by `tensorGrading X.wt Y.wt`: the form `ω ⊗ ω'` has weight
`p + q` when `ω` has weight `p` and `ω'` has weight `q`. The unit realization, with both modules
equal to `R`, is graded with everything in weight `0`. The structure morphisms of
`MotivicCoaction.Realization.TensorHom` (the whiskerings of a morphism by a realization, the
associator, the two unitors and the braiding) preserve these gradings, so they are morphisms of
graded realizations. The verification is the same for all of them: a linear map out of `M ⊗ N`
sends the component of degree `n` into a submodule as soon as it does so on the pure tensors
`x ⊗ y` of homogeneous elements of total degree `n`.

## Main definitions

* `MotivicCoaction.decomposeTensorGrading`: the decomposition of `M ⊗ N` into the components
  `tensorGrading 𝒜 ℬ n`.
* `MotivicCoaction.instDecompositionTensorGrading`: the tensor product of two decompositions, an
  instance of `DirectSum.Decomposition`.
* `MotivicCoaction.instGradedAlgebraTensorGrading`: the tensor product of two graded algebras.
* `MotivicCoaction.GradedRealization.tensor`: the tensor product of two graded realizations.
* `MotivicCoaction.GradedRealization.unitWt`, `MotivicCoaction.GradedRealization.tensorUnit`: the
  grading of `R` concentrated in weight `0`, and the graded unit realization.
* `MotivicCoaction.GradedRealization.whiskerRight`, `MotivicCoaction.GradedRealization.whiskerLeft`,
  `MotivicCoaction.GradedRealization.associator`, `MotivicCoaction.GradedRealization.leftUnitor`,
  `MotivicCoaction.GradedRealization.rightUnitor`, `MotivicCoaction.GradedRealization.braiding`:
  the structure morphisms, as morphisms of graded realizations.

## Main statements

* `MotivicCoaction.decomposeTensorGrading_tmul_of_mem`: the decomposition of a pure tensor of
  homogeneous elements of degrees `p` and `q` is the tensor itself, placed in degree `p + q`.
* `MotivicCoaction.decomposeTensorGrading_of_mem`: the decomposition of a homogeneous element is
  the element itself, placed in its degree.
* `MotivicCoaction.isInternal_tensorGrading`: `M ⊗ N` is the internal direct sum of the
  components `tensorGrading 𝒜 ℬ n`.
* `MotivicCoaction.apply_mem_of_mem_tensorGrading`: a linear map out of `M ⊗ N` sends the
  component of degree `n` into a submodule if it does so on pure tensors of homogeneous elements.
* `MotivicCoaction.map_mem_tensorGrading`, `MotivicCoaction.assoc_mem_tensorGrading`,
  `MotivicCoaction.comm_mem_tensorGrading`: tensor products of graded maps, the associativity
  and the symmetry isomorphisms preserve the gradings.
* `MotivicCoaction.GradedRealization.decompose_tensor_tmul`: the decomposition of `ω ⊗ ω'` by
  weight is `∑ p q, πₚ ω ⊗ π_q ω'`, with the term of indices `p`, `q` in weight `p + q`.
* `MotivicCoaction.GradedRealization.proj_tensor_tmul`: the projection of `ω ⊗ ω'` onto weight `n`
  is `∑ p, πₚ ω ⊗ π_{n - p} ω'`.
-/

@[expose] public section

open scoped TensorProduct DirectSum

open Module CategoryTheory

namespace MotivicCoaction

section TensorDecomposition

/-! ### The tensor product of two decompositions -/

variable {ι : Type*} [AddCommMonoid ι] {R : Type*} [CommSemiring R]
variable {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable (𝒜 : ι → Submodule R M) (ℬ : ι → Submodule R N)

variable {𝒜 ℬ} in
/-- A linear map out of `M ⊗ N` sends the component of degree `n` into a submodule `S` as soon as
it sends into `S` the pure tensors `x ⊗ y` with `x ∈ 𝒜 p`, `y ∈ ℬ q` and `p + q = n`. -/
theorem apply_mem_of_mem_tensorGrading {P : Type*} [AddCommMonoid P] [Module R P]
    (φ : M ⊗[R] N →ₗ[R] P) {S : Submodule R P} {n : ι}
    (h : ∀ p q, p + q = n → ∀ x ∈ 𝒜 p, ∀ y ∈ ℬ q, φ (x ⊗ₜ[R] y) ∈ S) {t : M ⊗[R] N}
    (ht : t ∈ tensorGrading 𝒜 ℬ n) : φ t ∈ S := by
  have key : tensorGrading 𝒜 ℬ n ≤ S.comap φ := Submodule.span_le.mpr <| by
    rintro _ ⟨p, q, hpq, x, hx, y, hy, rfl⟩
    exact h p q hpq x hx y hy
  exact key ht

/-- The map `𝒜 p ⊗ ℬ q → tensorGrading 𝒜 ℬ (p + q)` induced by the two inclusions. -/
noncomputable def tensorGradingIncl (p q : ι) : 𝒜 p ⊗[R] ℬ q →ₗ[R] tensorGrading 𝒜 ℬ (p + q) :=
  LinearMap.codRestrict (tensorGrading 𝒜 ℬ (p + q))
    (TensorProduct.map (𝒜 p).subtype (ℬ q).subtype) fun t => by
      induction t with
      | tmul x y => exact tmul_mem_tensorGrading x.2 y.2 rfl
      | add s t hs ht => rw [map_add]; exact add_mem hs ht

theorem coe_tensorGradingIncl_tmul {p q : ι} (x : 𝒜 p) (y : ℬ q) :
    (tensorGradingIncl 𝒜 ℬ p q (x ⊗ₜ[R] y) : M ⊗[R] N) = (x : M) ⊗ₜ[R] (y : N) :=
  rfl

variable [DecidableEq ι] [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]

/-- **The decomposition of a tensor product of two graded modules**: the linear map
`M ⊗ N → ⨁ n, tensorGrading 𝒜 ℬ n` sending `x ⊗ y` to `∑ p q, πₚ x ⊗ π_q y`, with the term of
indices `p`, `q` placed in degree `p + q`. It is the composite of the tensor product of the two
decompositions, of the isomorphism `(⨁ p, 𝒜 p) ⊗ (⨁ q, ℬ q) ≅ ⨁ (p, q), 𝒜 p ⊗ ℬ q`, and of the
maps `𝒜 p ⊗ ℬ q → tensorGrading 𝒜 ℬ (p + q)`. -/
noncomputable def decomposeTensorGrading : M ⊗[R] N →ₗ[R] ⨁ n, tensorGrading 𝒜 ℬ n :=
  DirectSum.toModule R (ι × ι) (⨁ n, tensorGrading 𝒜 ℬ n)
      (fun i => DirectSum.lof R ι (fun n => tensorGrading 𝒜 ℬ n) (i.1 + i.2) ∘ₗ
        tensorGradingIncl 𝒜 ℬ i.1 i.2) ∘ₗ
    (TensorProduct.directSum R R (fun p => 𝒜 p) (fun q => ℬ q)).toLinearMap ∘ₗ
      TensorProduct.map (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
        (DirectSum.decomposeLinearEquiv ℬ).toLinearMap

variable {𝒜 ℬ}

/-- **The decomposition of a pure tensor of homogeneous elements**: if `x` has degree `p` and `y`
has degree `q`, the decomposition of `x ⊗ y` is `x ⊗ y` itself, placed in degree `p + q`. -/
theorem decomposeTensorGrading_tmul_of_mem {p q : ι} {x : M} {y : N} (hx : x ∈ 𝒜 p)
    (hy : y ∈ ℬ q) :
    decomposeTensorGrading 𝒜 ℬ (x ⊗ₜ[R] y) =
      DirectSum.lof R ι (fun n => tensorGrading 𝒜 ℬ n) (p + q)
        ⟨x ⊗ₜ[R] y, tmul_mem_tensorGrading hx hy rfl⟩ := by
  have h𝒜 : DirectSum.decomposeLinearEquiv 𝒜 x = DirectSum.lof R ι (fun p => 𝒜 p) p ⟨x, hx⟩ :=
    DirectSum.decompose_of_mem 𝒜 hx
  have hℬ : DirectSum.decomposeLinearEquiv ℬ y = DirectSum.lof R ι (fun q => ℬ q) q ⟨y, hy⟩ :=
    DirectSum.decompose_of_mem ℬ hy
  simp only [decomposeTensorGrading, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, h𝒜, hℬ, TensorProduct.directSum_lof_tmul_lof, DirectSum.toModule_lof]
  rfl

/-- **The decomposition of a homogeneous element of degree `n` is the element itself, placed in
degree `n`.** -/
theorem decomposeTensorGrading_of_mem {n : ι} {t : M ⊗[R] N} (ht : t ∈ tensorGrading 𝒜 ℬ n) :
    decomposeTensorGrading 𝒜 ℬ t = DirectSum.lof R ι (fun n => tensorGrading 𝒜 ℬ n) n ⟨t, ht⟩ := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, q, rfl, x, hx, y, hy, rfl⟩ := ht
    exact decomposeTensorGrading_tmul_of_mem hx hy
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add s t _ _ ihs iht =>
    rw [map_add, ihs, iht, ← map_add]
    rfl
  | smul r t _ iht =>
    rw [map_smul, iht, ← map_smul]
    rfl

variable (𝒜 ℬ)

/-- Summing the components of the decomposition of an element of `M ⊗ N` gives back the
element. It suffices to check this on `x ⊗ y` with `x` and `y` homogeneous. -/
theorem coeLinearMap_comp_decomposeTensorGrading :
    DirectSum.coeLinearMap (tensorGrading 𝒜 ℬ) ∘ₗ decomposeTensorGrading 𝒜 ℬ =
      LinearMap.id := by
  refine TensorProduct.ext' fun x y => ?_
  refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ x
  · simp
  · intro p x
    refine DirectSum.Decomposition.inductionOn ℬ ?_ ?_ ?_ y
    · simp
    · intro q y
      rw [LinearMap.comp_apply, decomposeTensorGrading_tmul_of_mem x.2 y.2, DirectSum.lof_eq_of,
        DirectSum.coeLinearMap_of, LinearMap.id_apply]
    · intro y y' hy hy'
      rw [TensorProduct.tmul_add, map_add, hy, hy', map_add]
  · intro x x' hx hx'
    rw [TensorProduct.add_tmul, map_add, hx, hx', map_add]

/-- Decomposing a sum of homogeneous elements of `M ⊗ N` gives back the summands. -/
theorem decomposeTensorGrading_comp_coeLinearMap :
    decomposeTensorGrading 𝒜 ℬ ∘ₗ DirectSum.coeLinearMap (tensorGrading 𝒜 ℬ) =
      LinearMap.id := by
  refine DirectSum.linearMap_ext R fun n => LinearMap.ext fun t => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of,
    DirectSum.coeLinearMap_of]
  exact decomposeTensorGrading_of_mem t.2

/-- **The tensor product of two graded modules is graded**: `M ⊗ N` is the direct sum of the
components `tensorGrading 𝒜 ℬ n`, with the decomposition `decomposeTensorGrading`. -/
noncomputable instance instDecompositionTensorGrading :
    DirectSum.Decomposition (tensorGrading 𝒜 ℬ) :=
  DirectSum.Decomposition.ofLinearMap _ (decomposeTensorGrading 𝒜 ℬ)
    (coeLinearMap_comp_decomposeTensorGrading 𝒜 ℬ) (decomposeTensorGrading_comp_coeLinearMap 𝒜 ℬ)

theorem decompose_tensorGrading_eq (t : M ⊗[R] N) :
    DirectSum.decompose (tensorGrading 𝒜 ℬ) t = decomposeTensorGrading 𝒜 ℬ t :=
  rfl

/-- The tensor product of two graded modules is the internal direct sum of its components. -/
theorem isInternal_tensorGrading : DirectSum.IsInternal (tensorGrading 𝒜 ℬ) :=
  DirectSum.Decomposition.isInternal _

end TensorDecomposition

section TensorAlgebra

/-! ### The tensor product of two graded algebras -/

variable {ι : Type*} [AddCommMonoid ι] {R : Type*} [CommSemiring R]
variable {A B : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
variable (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B)

/-- The components of the tensor product of two graded algebras contain `1` in degree `0` and
multiply with addition of the degrees. -/
instance instGradedMonoidTensorGrading [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] :
    SetLike.GradedMonoid (tensorGrading 𝒜 ℬ) where
  one_mem := one_mem_tensorGrading
  mul_mem _ _ _ _ hs ht := mul_mem_tensorGrading hs ht rfl

/-- **The tensor product of two graded algebras is a graded algebra**, with the component of
degree `n` spanned by the `x ⊗ y` with `x` of degree `p`, `y` of degree `q` and `p + q = n`. A
coproduct `A → A ⊗ A` that sends the component of degree `n` into this component is a
homomorphism of graded algebras when it is multiplicative. -/
noncomputable instance instGradedAlgebraTensorGrading [DecidableEq ι] [GradedAlgebra 𝒜]
    [GradedAlgebra ℬ] : GradedAlgebra (tensorGrading 𝒜 ℬ) :=
  { instGradedMonoidTensorGrading 𝒜 ℬ, instDecompositionTensorGrading 𝒜 ℬ with }

end TensorAlgebra

section StructureMaps

/-! ### The structure maps of tensor products preserve the gradings -/

variable {ι : Type*} [AddCommMonoid ι] {R : Type*} [CommSemiring R]
variable {M N P : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable [AddCommMonoid P] [Module R P]
variable {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N}

/-- The tensor product of two linear maps that preserve the gradings preserves the gradings of
the tensor products. -/
theorem map_mem_tensorGrading {M' N' : Type*} [AddCommMonoid M'] [Module R M'] [AddCommMonoid N']
    [Module R N'] {𝒜' : ι → Submodule R M'} {ℬ' : ι → Submodule R N'} (f : M →ₗ[R] M')
    (g : N →ₗ[R] N') (hf : ∀ p, ∀ x ∈ 𝒜 p, f x ∈ 𝒜' p) (hg : ∀ q, ∀ y ∈ ℬ q, g y ∈ ℬ' q)
    {n : ι} {t : M ⊗[R] N} (ht : t ∈ tensorGrading 𝒜 ℬ n) :
    TensorProduct.map f g t ∈ tensorGrading 𝒜' ℬ' n :=
  apply_mem_of_mem_tensorGrading (TensorProduct.map f g) (fun p q hpq x hx y hy => by
    rw [TensorProduct.map_tmul]
    exact tmul_mem_tensorGrading (hf p x hx) (hg q y hy) hpq) ht

/-- The associativity isomorphism `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` preserves the gradings. -/
theorem assoc_mem_tensorGrading (𝒞 : ι → Submodule R P) {n : ι} {t : (M ⊗[R] N) ⊗[R] P}
    (ht : t ∈ tensorGrading (tensorGrading 𝒜 ℬ) 𝒞 n) :
    TensorProduct.assoc R M N P t ∈ tensorGrading 𝒜 (tensorGrading ℬ 𝒞) n := by
  refine apply_mem_of_mem_tensorGrading (TensorProduct.assoc R M N P).toLinearMap
    (fun p q hpq s hs z hz => ?_) ht
  refine apply_mem_of_mem_tensorGrading
    ((TensorProduct.assoc R M N P).toLinearMap ∘ₗ (TensorProduct.mk R (M ⊗[R] N) P).flip z)
    (fun a b hab x hx y hy => ?_) hs
  rw [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul]
  exact tmul_mem_tensorGrading hx (tmul_mem_tensorGrading hy hz rfl)
    (by rw [← hpq, ← hab, add_assoc])

/-- The symmetry isomorphism `M ⊗ N ≅ N ⊗ M` preserves the gradings, because the monoid of
degrees is commutative. -/
theorem comm_mem_tensorGrading {n : ι} {t : M ⊗[R] N}
    (ht : t ∈ tensorGrading 𝒜 ℬ n) : TensorProduct.comm R M N t ∈ tensorGrading ℬ 𝒜 n :=
  apply_mem_of_mem_tensorGrading (TensorProduct.comm R M N).toLinearMap
    (fun p q hpq x hx y hy => by
      rw [LinearEquiv.coe_coe, TensorProduct.comm_tmul]
      exact tmul_mem_tensorGrading hy hx (by rw [add_comm, hpq])) ht

end StructureMaps

namespace GradedRealization

universe u v w

section Unit

/-! ### The grading of the unit -/

variable (R : Type u) [CommRing R]

/-- The grading of `R` concentrated in weight `0`: the piece of weight `0` is `R` and the other
pieces vanish. -/
def unitWt (n : ℤ) : Submodule R R where
  carrier := {r | n ≠ 0 → r = 0}
  add_mem' {r s} hr hs hn := by rw [hr hn, hs hn, add_zero]
  zero_mem' _ := rfl
  smul_mem' c r hr hn := by rw [hr hn, smul_zero]

variable {R}

theorem mem_unitWt_zero (r : R) : r ∈ unitWt R 0 :=
  fun h => absurd rfl h

theorem eq_zero_of_mem_unitWt {n : ℤ} {r : R} (hr : r ∈ unitWt R n) (hn : n ≠ 0) : r = 0 :=
  hr hn

variable (R)

/-- The decomposition of `R` for the grading concentrated in weight `0`: every element is placed
in weight `0`. -/
noncomputable def decomposeUnitWt : R →ₗ[R] ⨁ n, unitWt R n :=
  DirectSum.lof R ℤ (fun n => unitWt R n) 0 ∘ₗ
    LinearMap.codRestrict (unitWt R 0) LinearMap.id mem_unitWt_zero

theorem coeLinearMap_comp_decomposeUnitWt :
    DirectSum.coeLinearMap (unitWt R) ∘ₗ decomposeUnitWt R = LinearMap.id := by
  refine LinearMap.ext fun r => ?_
  rw [LinearMap.comp_apply, decomposeUnitWt, LinearMap.comp_apply, DirectSum.lof_eq_of,
    DirectSum.coeLinearMap_of]
  rfl

theorem decomposeUnitWt_comp_coeLinearMap :
    decomposeUnitWt R ∘ₗ DirectSum.coeLinearMap (unitWt R) = LinearMap.id := by
  refine DirectSum.linearMap_ext R fun n => LinearMap.ext fun r => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of,
    DirectSum.coeLinearMap_of]
  by_cases hn : n = 0
  · subst hn
    rfl
  · have hr : r = 0 := Subtype.ext (r.2 hn)
    rw [hr, ZeroMemClass.coe_zero, map_zero, map_zero]

/-- The grading of `R` concentrated in weight `0`, as a direct sum decomposition. -/
noncomputable instance instDecompositionUnitWt : DirectSum.Decomposition (unitWt R) :=
  DirectSum.Decomposition.ofLinearMap _ (decomposeUnitWt R) (coeLinearMap_comp_decomposeUnitWt R)
    (decomposeUnitWt_comp_coeLinearMap R)

end Unit

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

section Objects

/-! ### The tensor product and the unit -/

/-- **The tensor product of two graded realizations**: the tensor product of the underlying
realizations, whose de Rham module `X.dR ⊗ Y.dR` is graded by `tensorGrading X.wt Y.wt`, so that
`ω ⊗ ω'` has weight `p + q` when `ω` has weight `p` and `ω'` has weight `q`. -/
noncomputable abbrev tensor (X Y : GradedRealization.{u, v, w} R K) :
    GradedRealization.{u, v, w} R K where
  toRealization := X.toRealization.tensor Y.toRealization
  wt := tensorGrading X.wt Y.wt

variable (R K) in
/-- The graded unit realization: the unit realization, with both modules equal to `R`, and its
de Rham module concentrated in weight `0`. -/
noncomputable abbrev tensorUnit : GradedRealization.{u, v, u} R K where
  toRealization := Realization.tensorUnit R K
  wt := unitWt R

/-- If `ω` has weight `p` and `ω'` has weight `q`, then `ω ⊗ ω'` has weight `p + q`. -/
theorem tmul_mem_wt_tensor {X Y : GradedRealization.{u, v, w} R K} {p q : ℤ} {ω : X.dR}
    {ω' : Y.dR} (hω : ω ∈ X.wt p) (hω' : ω' ∈ Y.wt q) :
    (ω ⊗ₜ[R] ω' : (X.tensor Y).dR) ∈ (X.tensor Y).wt (p + q) :=
  tmul_mem_tensorGrading hω hω' rfl

/-- The vector `1` of the de Rham module of the graded unit realization has weight `0`. -/
theorem one_mem_wt_tensorUnit : (1 : R) ∈ (tensorUnit R K).wt 0 :=
  mem_unitWt_zero 1

/-- **The decomposition of `ω ⊗ ω'` by weight** is `∑ p q, πₚ ω ⊗ π_q ω'`, with the term of
indices `p`, `q` placed in weight `p + q`. The sums run over the finite sets of weights of `X`
and of `Y`. -/
theorem decompose_tensor_tmul (X Y : GradedRealization.{u, v, w} R K) (ω : X.dR) (ω' : Y.dR) :
    DirectSum.decompose (X.tensor Y).wt (ω ⊗ₜ[R] ω') =
      ∑ p ∈ X.weights, ∑ q ∈ Y.weights, DirectSum.of (fun n => (X.tensor Y).wt n) (p + q)
        ⟨X.proj p ω ⊗ₜ[R] Y.proj q ω', tmul_mem_wt_tensor (X.proj_mem p ω) (Y.proj_mem q ω')⟩ := by
  conv_lhs => rw [← X.sum_proj subset_rfl ω, ← Y.sum_proj subset_rfl ω']
  rw [TensorProduct.sum_tmul, DirectSum.decompose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [TensorProduct.tmul_sum, DirectSum.decompose_sum]
  exact Finset.sum_congr rfl fun q _ =>
    DirectSum.decompose_of_mem _ (tmul_mem_wt_tensor (X.proj_mem p ω) (Y.proj_mem q ω'))

/-- **The projection of `ω ⊗ ω'` onto weight `n`** is `∑ p, πₚ ω ⊗ π_{n - p} ω'`, the sum running
over the finite set of weights of `X`. -/
theorem proj_tensor_tmul (X Y : GradedRealization.{u, v, w} R K) (n : ℤ) (ω : X.dR)
    (ω' : Y.dR) :
    (X.tensor Y).proj n (ω ⊗ₜ[R] ω') = ∑ p ∈ X.weights, X.proj p ω ⊗ₜ[R] Y.proj (n - p) ω' := by
  conv_lhs => rw [← X.sum_proj subset_rfl ω, ← Y.sum_proj subset_rfl ω']
  rw [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  have key : ∀ q, (X.tensor Y).proj n (X.proj p ω ⊗ₜ[R] Y.proj q ω') =
      if q = n - p then X.proj p ω ⊗ₜ[R] Y.proj q ω' else 0 := by
    intro q
    split_ifs with h
    · exact proj_of_mem (X := X.tensor Y)
        (tmul_mem_tensorGrading (X.proj_mem p ω) (Y.proj_mem q ω') (by omega))
    · exact proj_of_mem_ne (X := X.tensor Y)
        (tmul_mem_tensorGrading (X.proj_mem p ω) (Y.proj_mem q ω') rfl) (by omega)
  simp only [key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Y.proj_eq_zero h, LinearMap.zero_apply, TensorProduct.tmul_zero]

end Objects

section Morphisms

/-! ### The structure morphisms are morphisms of graded realizations -/

variable {X X' Y Y' : GradedRealization.{u, v, w} R K}

/-- Tensoring a morphism of graded realizations with a graded realization on the right. -/
def whiskerRight (f : X ⟶ X') (Y : GradedRealization.{u, v, w} R K) :
    X.tensor Y ⟶ X'.tensor Y where
  toHom := Realization.whiskerRight (Hom.toHom f) Y.toRealization
  map_wt _ _ ht := map_mem_tensorGrading (Realization.Hom.deRham (Hom.toHom f)) LinearMap.id
    (Hom.map_wt f) (fun _ _ hy => hy) ht

/-- Tensoring a morphism of graded realizations with a graded realization on the left. -/
def whiskerLeft (X : GradedRealization.{u, v, w} R K) (g : Y ⟶ Y') :
    X.tensor Y ⟶ X.tensor Y' where
  toHom := Realization.whiskerLeft X.toRealization (Hom.toHom g)
  map_wt _ _ ht := map_mem_tensorGrading LinearMap.id (Realization.Hom.deRham (Hom.toHom g))
    (fun _ _ hx => hx) (Hom.map_wt g) ht

/-- The associativity morphism `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` of graded realizations. -/
def associator (X Y Z : GradedRealization.{u, v, w} R K) :
    (X.tensor Y).tensor Z ⟶ X.tensor (Y.tensor Z) where
  toHom := Realization.associator X.toRealization Y.toRealization Z.toRealization
  map_wt _ _ ht := assoc_mem_tensorGrading Z.wt ht

/-- The symmetry morphism `X ⊗ Y ⟶ Y ⊗ X` of graded realizations. -/
def braiding (X Y : GradedRealization.{u, v, w} R K) : X.tensor Y ⟶ Y.tensor X where
  toHom := Realization.braiding X.toRealization Y.toRealization
  map_wt _ _ ht := comm_mem_tensorGrading ht

/-- The left unit morphism `𝟙 ⊗ X ⟶ X` of graded realizations: `r ⊗ ω ↦ r • ω` preserves the
weights, because `r` has weight `0`. -/
def leftUnitor (X : GradedRealization.{u, v, u} R K) : (tensorUnit R K).tensor X ⟶ X where
  toHom := Realization.leftUnitor X.toRealization
  map_wt n _ ht := apply_mem_of_mem_tensorGrading (TensorProduct.lid R X.dR).toLinearMap
    (fun p q hpq r hr x hx => by
      rw [LinearEquiv.coe_coe, TensorProduct.lid_tmul]
      by_cases hp : p = 0
      · subst hp
        rw [zero_add] at hpq
        subst hpq
        exact Submodule.smul_mem _ r hx
      · rw [eq_zero_of_mem_unitWt hr hp, zero_smul]
        exact zero_mem _) ht

/-- The right unit morphism `X ⊗ 𝟙 ⟶ X` of graded realizations: `ω ⊗ r ↦ r • ω` preserves the
weights, because `r` has weight `0`. -/
def rightUnitor (X : GradedRealization.{u, v, u} R K) : X.tensor (tensorUnit R K) ⟶ X where
  toHom := Realization.rightUnitor X.toRealization
  map_wt n _ ht := apply_mem_of_mem_tensorGrading (TensorProduct.rid R X.dR).toLinearMap
    (fun p q hpq x hx r hr => by
      rw [LinearEquiv.coe_coe, TensorProduct.rid_tmul]
      by_cases hq : q = 0
      · subst hq
        rw [add_zero] at hpq
        subst hpq
        exact Submodule.smul_mem _ r hx
      · rw [eq_zero_of_mem_unitWt hr hq, zero_smul]
        exact zero_mem _) ht

@[simp]
theorem whiskerRight_toHom (f : X ⟶ X') (Y : GradedRealization.{u, v, w} R K) :
    Hom.toHom (whiskerRight f Y) = Realization.whiskerRight (Hom.toHom f) Y.toRealization :=
  rfl

@[simp]
theorem whiskerLeft_toHom (X : GradedRealization.{u, v, w} R K) (g : Y ⟶ Y') :
    Hom.toHom (whiskerLeft X g) = Realization.whiskerLeft X.toRealization (Hom.toHom g) :=
  rfl

@[simp]
theorem associator_toHom (X Y Z : GradedRealization.{u, v, w} R K) :
    Hom.toHom (associator X Y Z) =
      Realization.associator X.toRealization Y.toRealization Z.toRealization :=
  rfl

@[simp]
theorem braiding_toHom (X Y : GradedRealization.{u, v, w} R K) :
    Hom.toHom (braiding X Y) = Realization.braiding X.toRealization Y.toRealization :=
  rfl

@[simp]
theorem leftUnitor_toHom (X : GradedRealization.{u, v, u} R K) :
    Hom.toHom (leftUnitor X) = Realization.leftUnitor X.toRealization :=
  rfl

@[simp]
theorem rightUnitor_toHom (X : GradedRealization.{u, v, u} R K) :
    Hom.toHom (rightUnitor X) = Realization.rightUnitor X.toRealization :=
  rfl

end Morphisms

end GradedRealization

end MotivicCoaction
