/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Tensor.Basic

/-!
# Duals on a tensor quiver and on its fibres

In a tensor category with duals every object `X` has a dual `X^∨`, with an evaluation
`X^∨ ⊗ X ⟶ 𝟙` and a coevaluation `𝟙 ⟶ X ⊗ X^∨`, and every morphism `f : X ⟶ Y` has a transpose
`f^∨ : Y^∨ ⟶ X^∨`. A tensor functor `F` to finite free modules identifies `F (X^∨)` with the dual
module of `F X`. Under this identification it sends transposes to transposes, the evaluation
arrow to the evaluation of a functional on a vector, and the coevaluation arrow to the
coevaluation element `∑ i, eᵢ ⊗ eᵢ*`. This file records these facts as structure on a tensor
quiver and on a fibre, in the style of `MotivicCoaction.Tensor.Basic`. They are what the antipode
of formal matrix coefficients needs, see `MotivicCoaction.Tensor.Antipode`.

## Duals on a quiver

A quiver has no composition, so the triangle identities of a rigid tensor category cannot be
stated. `DualQuiver C` therefore records data only: the dual vertex `dualObj X`, the transpose
`dualMap f` of an arrow, and one evaluation arrow and one coevaluation arrow for every vertex. It
is a mixin over `TensorQuiver C`, so that it combines with `BraidedTensorQuiver C`. The
underlying quiver of a right rigid monoidal category is an example, with the right dual, the
right adjoint mate, the evaluation and the coevaluation.

## Duals on a fibre

Let `F` be a fibre with a tensor structure `μ`, `ε`. A structure `Fibre.Dual F` consists of
isomorphisms `δ X : F (X^∨) ≃ (F X)*` such that, for `ξ` in the fibre at a dual vertex:

1. `δ X (F f^∨ ξ) = δ Y ξ ∘ F f` for every arrow `f : X ⟶ Y`;
2. `F ev (μ (ξ ⊗ x)) = ε (δ X ξ x)`;
3. `F coev (ε 1) = μ (∑ i, eᵢ ⊗ δ⁻¹ eᵢ*)` for a basis `(eᵢ)` of `F X`.

Each axiom has one use. The first makes the antipode `[X, γ, v] ↦ [X^∨, δ_G (·) v, δ_F⁻¹ γ]` well
defined, and the second and the third give the two identities that say that the antipode inverts
the comultiplication.

The third axiom is stated with the coevaluation element `coev R (F X)` of
`MotivicCoaction.Coevaluation`, which does not depend on a basis. Two other forms are proved from
it: `Fibre.Dual.map_coev_eq_sum` is the formula in an arbitrary finite basis, and
`Fibre.Dual.dualDistrib_map_coev` says that the functional `γ ⊠ (ξ ↦ δ X ξ x)` takes the value
`γ x` on `μ⁻¹ (F coev (ε 1))`.

## Main definitions

* `MotivicCoaction.DualQuiver`: dual vertices, transposes, evaluation and coevaluation arrows on a
  tensor quiver.
* `MotivicCoaction.Fibre.Dual`: a compatible identification `δ` of the fibre at a dual vertex
  with the dual module.
* `MotivicCoaction.Fibre.Dual.δFlip`: the same identification read from the other side,
  `F X ≃ (F (X^∨))*`, `x ↦ (ξ ↦ δ X ξ x)`.
* `MotivicCoaction.Fibre.Dual.dualBasis`: the basis `δ⁻¹ (bᵢ*)` of `F (X^∨)` dual to a basis
  `(bᵢ)` of `F X`.

## Main statements

* `MotivicCoaction.Fibre.Dual.map_dualMap_symm`,
  `MotivicCoaction.Fibre.Dual.δFlip_comp_map_dualMap`: the first axiom, read on `δ⁻¹` and on
  `δFlip`.
* `MotivicCoaction.Fibre.Dual.sum_dualDistrib_δFlip_tmul_coord`: the functional `ε⁻¹ ∘ F ev` on
  `F (X^∨ ⊗ X)` in a basis of `F X`.
* `MotivicCoaction.Fibre.Dual.map_coev_eq_sum`, `MotivicCoaction.Fibre.Dual.dualDistrib_map_coev`:
  the other two forms of the third axiom.

## Implementation notes

The class is called `Fibre.Dual`, next to `Fibre.Tensor` and `Fibre.Braided`. Inside the
namespace `MotivicCoaction.Fibre` the name `Dual` therefore refers to this class, and the dual
module has to be written `Module.Dual R M` there. In the same way `coev` is the coevaluation
element of a module everywhere in the namespace `MotivicCoaction`, and the coevaluation arrow of
a quiver is written `DualQuiver.coev X`.

In the prose of this file `X^∨` stands for `DualQuiver.dualObj X`, `f^∨` for
`DualQuiver.dualMap f`, and `γ ⊠ γ'` for the functional `x ⊗ y ↦ γ x * γ' y`, which is
`TensorProduct.dualDistrib R _ _ (γ ⊗ₜ γ')` in the statements.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

open TensorQuiver

/-- Duals on a tensor quiver: a dual vertex `X^∨` for every vertex `X`, a transpose
`f^∨ : Y^∨ ⟶ X^∨` for every arrow `f : X ⟶ Y`, and the evaluation and coevaluation arrows that a
rigid tensor category provides, as data. No equation between arrows is required, since a quiver
has no composition. -/
class DualQuiver (C : Type*) [Quiver C] [TensorQuiver C] where
  /-- The dual vertex `X^∨`. -/
  dualObj : C → C
  /-- The transpose `f^∨ : Y^∨ ⟶ X^∨` of an arrow `f : X ⟶ Y`. -/
  dualMap : ∀ {X Y : C}, (X ⟶ Y) → (dualObj Y ⟶ dualObj X)
  /-- The evaluation arrow `X^∨ ⊗ X ⟶ 𝟙`. -/
  ev : ∀ X : C, tensorObj (dualObj X) X ⟶ unit C
  /-- The coevaluation arrow `𝟙 ⟶ X ⊗ X^∨`. -/
  coev : ∀ X : C, unit C ⟶ tensorObj X (dualObj X)

open DualQuiver

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]

/-- A functional is determined by its values on a finite basis, evaluated on a vector:
`∑ i, γ (bᵢ) * bᵢ* (x) = γ x`. -/
theorem sum_apply_mul_repr {V : Type*} [AddCommGroup V] [Module R V] {ι : Type*} [Fintype ι]
    (b : Basis ι R V) (γ : Dual R V) (x : V) : ∑ i, γ (b i) * b.repr x i = γ x :=
  calc ∑ i, γ (b i) * b.repr x i = γ (∑ i, b.repr x i • b i) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = γ x := by rw [b.sum_repr]

/-- Duals on a fibre `F` with a tensor structure, over a tensor quiver with duals: isomorphisms
`δ X : F (X^∨) ≃ (F X)*` such that `F` sends the transpose of an arrow to the transpose of a
linear map, the evaluation arrow to the evaluation of a functional on a vector, and the
coevaluation arrow to the coevaluation element. A tensor functor from a rigid tensor category to
finite free modules is the main example. -/
class Fibre.Dual [TensorQuiver C] [DualQuiver C] (F : Fibre R C) [F.Tensor] where
  /-- The isomorphism `F (X^∨) ≃ (F X)*`. -/
  δ (F) : ∀ X : C, F.obj (dualObj X) ≃ₗ[R] Module.Dual R (F.obj X)
  /-- The transpose of an arrow acts as the transpose of a linear map:
  `δ X (F f^∨ ξ) = δ Y ξ ∘ F f`. -/
  map_dualMap (F) : ∀ {X Y : C} (f : X ⟶ Y) (ξ : F.obj (dualObj Y)),
    δ X (F.map (dualMap f) ξ) = δ Y ξ ∘ₗ F.map f
  /-- The evaluation arrow acts as the evaluation of a functional on a vector:
  `F ev (μ (ξ ⊗ x)) = ε (δ X ξ x)`. -/
  map_ev (F) : ∀ (X : C) (ξ : F.obj (dualObj X)) (x : F.obj X),
    F.map (DualQuiver.ev X) (Fibre.Tensor.μ F (dualObj X) X (ξ ⊗ₜ[R] x)) =
      Fibre.Tensor.ε F (δ X ξ x)
  /-- The coevaluation arrow acts as the coevaluation element `∑ i, eᵢ ⊗ eᵢ*` of `F X`:
  `F coev (ε 1) = μ ((id ⊗ δ⁻¹) (coev R (F X)))`. See `Fibre.Dual.map_coev_eq_sum` for the
  formula in an arbitrary finite basis. -/
  map_coev (F) : ∀ X : C,
    F.map (DualQuiver.coev X) (Fibre.Tensor.ε F 1) =
      Fibre.Tensor.μ F X (dualObj X)
        ((δ X).symm.toLinearMap.lTensor (F.obj X) (MotivicCoaction.coev R (F.obj X)))

attribute [simp] Fibre.Dual.map_dualMap Fibre.Dual.map_ev

namespace Fibre.Dual

open Fibre.Tensor

variable [TensorQuiver C] [DualQuiver C] (F : Fibre R C) [F.Tensor] [F.Dual]

section Transpose

theorem δ_map_dualMap_apply {X Y : C} (f : X ⟶ Y) (ξ : F.obj (dualObj Y)) (x : F.obj X) :
    δ F X (F.map (dualMap f) ξ) x = δ F Y ξ (F.map f x) := by
  simp

/-- The first axiom read on `δ⁻¹`: the transpose arrow sends the vector of `F (Y^∨)` attached to
a functional `γ` to the vector of `F (X^∨)` attached to `γ ∘ F f`. -/
@[simp]
theorem map_dualMap_symm {X Y : C} (f : X ⟶ Y) (γ : Module.Dual R (F.obj Y)) :
    F.map (dualMap f) ((δ F Y).symm γ) = (δ F X).symm (γ ∘ₗ F.map f) := by
  rw [LinearEquiv.eq_symm_apply, map_dualMap, LinearEquiv.apply_symm_apply]

/-- The isomorphism `δ` read from the other side: a vector `x` of `F X` is sent to the functional
`ξ ↦ δ X ξ x` on `F (X^∨)`. It is the composite of the identification of `F X` with its double
dual and of the transpose of `δ X`. -/
noncomputable def δFlip (X : C) : F.obj X ≃ₗ[R] Module.Dual R (F.obj (dualObj X)) :=
  (Module.evalEquiv R (F.obj X)).trans (δ F X).dualMap

@[simp]
theorem δFlip_apply (X : C) (x : F.obj X) (ξ : F.obj (dualObj X)) :
    δFlip F X x ξ = δ F X ξ x :=
  rfl

@[simp]
theorem δ_δFlip_symm (X : C) (ξ : F.obj (dualObj X)) (θ : Module.Dual R (F.obj (dualObj X))) :
    δ F X ξ ((δFlip F X).symm θ) = θ ξ := by
  rw [← δFlip_apply, LinearEquiv.apply_symm_apply]

/-- The first axiom read on `δFlip`: the functional on `F (X^∨)` attached to a vector `x`,
composed with the transpose arrow, is the functional on `F (Y^∨)` attached to `F f x`. -/
@[simp]
theorem δFlip_comp_map_dualMap {X Y : C} (f : X ⟶ Y) (x : F.obj X) :
    δFlip F X x ∘ₗ F.map (dualMap f) = δFlip F Y (F.map f x) := by
  ext ξ
  simp

end Transpose

section Evaluation

/-- The second axiom as an equality of functionals on `F (X^∨ ⊗ X)`: in a finite basis `(bᵢ)` of
`F X`, the functional `ε⁻¹ ∘ F ev`, which sends `μ (ξ ⊗ x)` to `δ X ξ x`, is the sum of the
functionals `((ξ ↦ δ X ξ bᵢ) ⊠ bᵢ*) ∘ μ⁻¹`. -/
theorem sum_dualDistrib_δFlip_tmul_coord {X : C} {ι : Type*} [Fintype ι]
    (b : Basis ι R (F.obj X)) :
    ∑ i, TensorProduct.dualDistrib R _ _ (δFlip F X (b i) ⊗ₜ[R] b.coord i) ∘ₗ
        (μ F (dualObj X) X).symm.toLinearMap =
      (ε F).symm.toLinearMap ∘ₗ F.map (DualQuiver.ev X) := by
  refine linearMap_ext F fun ξ x => ?_
  simp [LinearMap.sum_apply, sum_apply_mul_repr]

end Evaluation

section Coevaluation

/-- **The third axiom in an arbitrary finite basis** `(bᵢ)` of `F X`: the fibre sends the
coevaluation arrow to `μ (∑ i, bᵢ ⊗ δ⁻¹ bᵢ*)`. -/
theorem map_coev_eq_sum (X : C) {ι : Type*} [Fintype ι] (b : Basis ι R (F.obj X)) :
    F.map (DualQuiver.coev X) (ε F 1) =
      μ F X (dualObj X) (∑ i, b i ⊗ₜ[R] (δ F X).symm (b.coord i)) := by
  rw [map_coev, coev_eq_sum b, map_sum]
  simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe]

/-- **The third axiom without a basis**: for a functional `γ` on `F X` and a vector `x` of `F X`,
the functional `γ ⊠ (ξ ↦ δ X ξ x)` takes the value `γ x` on `μ⁻¹ (F coev (ε 1))`. -/
theorem dualDistrib_map_coev (X : C) (γ : Module.Dual R (F.obj X)) (x : F.obj X) :
    TensorProduct.dualDistrib R _ _ (γ ⊗ₜ[R] δFlip F X x)
      ((μ F X (dualObj X)).symm (F.map (DualQuiver.coev X) (ε F 1))) = γ x := by
  rw [map_coev_eq_sum F X (Free.chooseBasis R (F.obj X)), LinearEquiv.symm_apply_apply, map_sum]
  simp [sum_apply_mul_repr]

/-- The third axiom as an equality of functionals on `F 𝟙`: the functional
`(γ ⊠ (ξ ↦ δ X ξ x)) ∘ μ⁻¹` on `F (X ⊗ X^∨)`, composed with the coevaluation arrow, is
`γ x • ε⁻¹`. -/
theorem dualDistrib_comp_map_coev (X : C) (γ : Module.Dual R (F.obj X)) (x : F.obj X) :
    (TensorProduct.dualDistrib R _ _ (γ ⊗ₜ[R] δFlip F X x) ∘ₗ
        (μ F X (dualObj X)).symm.toLinearMap) ∘ₗ F.map (DualQuiver.coev X) =
      γ x • (ε F).symm.toLinearMap := by
  refine linearMap_ext_unit F ?_
  simp [dualDistrib_map_coev]

end Coevaluation

section DualBasis

variable {X : C} {ι : Type*} [DecidableEq ι] [Finite ι]

/-- The basis `δ⁻¹ (bᵢ*)` of `F (X^∨)` dual to a finite basis `(bᵢ)` of `F X`. -/
noncomputable def dualBasis (b : Basis ι R (F.obj X)) : Basis ι R (F.obj (dualObj X)) :=
  b.dualBasis.map (δ F X).symm

@[simp]
theorem dualBasis_apply (b : Basis ι R (F.obj X)) (i : ι) :
    dualBasis F b i = (δ F X).symm (b.coord i) := by
  simp [dualBasis]

/-- The coordinate functionals of the basis `δ⁻¹ (bᵢ*)` of `F (X^∨)` are the functionals
`ξ ↦ δ X ξ bᵢ`. -/
theorem dualBasis_coord (b : Basis ι R (F.obj X)) (i : ι) :
    (dualBasis F b).coord i = δFlip F X (b i) := by
  ext ξ
  simp [dualBasis, Basis.coord_apply]

end DualBasis

end Fibre.Dual

end MotivicCoaction
