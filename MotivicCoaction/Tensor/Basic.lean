/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.MatrixCoeff
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The product of formal matrix coefficients

Let `C` be a quiver with a tensor operation `X ⊗ Y` on its vertices and a unit vertex `𝟙`, and let
`F`, `G` be two fibres on `C` that are compatible with it: there are isomorphisms
`μ : F X ⊗ F Y ≃ F (X ⊗ Y)` and `ε : R ≃ F 𝟙`, and likewise for `G`. For functionals `γ` on `F X`
and `γ'` on `F Y` write `γ ⊠ γ'` for the functional `x ⊗ y ↦ γ x * γ' y` on `F X ⊗ F Y`. This file
constructs the product of formal matrix coefficients,

`[X, γ, v] * [Y, γ', v'] = [X ⊗ Y, (γ ⊠ γ') ∘ μ_F⁻¹, μ_G (v ⊗ v')]`,

as a bilinear map `MatrixCoeff.mulₗ F G`. For `F = ω_B` and `G = ω_dR` on a Tannakian category
this is the product of motivic periods: the period of the form `v ⊗ v'` along the cycle `γ ⊗ γ'`
is the product of the two periods.

## The tensor operation

A quiver has no composition, so the coherence isomorphisms of a monoidal category cannot be asked
to satisfy any equation. `TensorQuiver C` therefore records data only: the tensor product of
vertices, the unit vertex, the two whiskering operations on arrows, and one arrow for the
associator and for each of the two unitors. `BraidedTensorQuiver C` adds one braiding arrow for
every pair of vertices. The underlying quiver of a monoidal category is an example, with the
forward direction of each coherence isomorphism.

A tensor structure `Fibre.Tensor` on a fibre `F` consists of the isomorphisms `μ` and `ε`, together
with the statement that `F` sends each of these arrows to the corresponding map of modules. The
axioms are stated on pure tensors. The whiskering arrows are what makes the product well defined.
The associator and the unitors are used in `MotivicCoaction.Tensor.Ring` for associativity and
for the unit laws, and the braiding (`Fibre.Braided`) for commutativity. One arrow in one
direction suffices in each case, because a single arrow already identifies the two generators that
it relates. A monoidal functor to finite free modules is the main example.

## Why the product is well defined

Let `f : X ⟶ X'` be an arrow, `γ` a functional on `F X'` and `v` a vector of `G X`. The
compatibility of `μ_F` with the arrow `f ⊗ Y` gives
`((γ ∘ F f) ⊠ γ') ∘ μ_F⁻¹ = (γ ⊠ γ') ∘ μ_F⁻¹ ∘ F (f ⊗ Y)`, so that

`[X, γ ∘ F f, v] * [Y, γ', v'] = [X ⊗ Y, (γ ⊠ γ') ∘ μ_F⁻¹ ∘ F (f ⊗ Y), μ_G (v ⊗ v')]`
`  = [X' ⊗ Y, (γ ⊠ γ') ∘ μ_F⁻¹, G (f ⊗ Y) (μ_G (v ⊗ v'))] = [X', γ, G f v] * [Y, γ', v']`,

by the relation attached to the arrow `f ⊗ Y` and the compatibility of `μ_G` with it. The second
variable is treated in the same way with the arrows `X ⊗ g`.

## Main definitions

* `MotivicCoaction.TensorQuiver`, `MotivicCoaction.BraidedTensorQuiver`: a tensor operation on a
  quiver, without and with braiding arrows.
* `MotivicCoaction.Fibre.Tensor`: a tensor structure on a fibre, and
  `MotivicCoaction.Fibre.Braided`: its compatibility with the braiding.
* `MotivicCoaction.MatrixCoeff.mulOf`: the product on coefficient spaces, before the relations.
* `MotivicCoaction.MatrixCoeff.mulₗ`: the product of formal matrix coefficients, as a bilinear
  map.

## Main statements

* `MotivicCoaction.MatrixCoeff.mulₗ_mk_mk`: the product of two generators.
* `MotivicCoaction.Fibre.Tensor.linearMap_ext`: a linear map out of `F (X ⊗ Y)` is determined by
  its values on the elements `μ (x ⊗ y)`, with variants for `F ((X ⊗ Y) ⊗ Z)`, `F 𝟙`, `F (𝟙 ⊗ X)`
  and `F (X ⊗ 𝟙)`.

## Implementation notes

The product is obtained by two applications of the universal property of formal matrix
coefficients. For a fixed element `s` of the coefficient space at `X`, the maps `mulOf F G X Y`
form a compatible family in the second variable, hence a linear endomorphism `mulOfLeft F G X s`
of `MatrixCoeff F G`. This depends linearly on `s`, because the universal property is a linear
equivalence (`MatrixCoeff.liftEquiv`), and the resulting family indexed by `X` is again
compatible, now with values in the module of endomorphisms.

No notation is introduced for the tensor product of vertices. In the prose of this file `X ⊗ Y`
stands for `TensorQuiver.tensorObj X Y` and `𝟙` for `TensorQuiver.unit C`, and the functional
`(γ ⊠ γ') ∘ μ_F⁻¹` is written
`TensorProduct.dualDistrib R _ _ (γ ⊗ₜ γ') ∘ₗ (μ F X Y).symm.toLinearMap` in the statements.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

/-- A tensor operation on a quiver: a tensor product of vertices and a unit vertex, together with
the arrows that a monoidal category provides, as data. These are the two whiskerings of an arrow
by a vertex, the associator and the two unitors, each in one direction only. No equation between
arrows is required, since a quiver has no composition. -/
class TensorQuiver (C : Type*) [Quiver C] where
  /-- The tensor product `X ⊗ Y` of two vertices. -/
  tensorObj : C → C → C
  /-- The unit vertex `𝟙`. -/
  unit (C) : C
  /-- Tensoring an arrow with a vertex on the right: `f ⊗ Y : X ⊗ Y ⟶ X' ⊗ Y`. -/
  whiskerRight : ∀ {X X' : C} (_ : X ⟶ X') (Y : C), tensorObj X Y ⟶ tensorObj X' Y
  /-- Tensoring an arrow with a vertex on the left: `X ⊗ g : X ⊗ Y ⟶ X ⊗ Y'`. -/
  whiskerLeft : ∀ (X : C) {Y Y' : C} (_ : Y ⟶ Y'), tensorObj X Y ⟶ tensorObj X Y'
  /-- The associator arrow `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`. -/
  associator : ∀ X Y Z : C, tensorObj (tensorObj X Y) Z ⟶ tensorObj X (tensorObj Y Z)
  /-- The left unitor arrow `𝟙 ⊗ X ⟶ X`. -/
  leftUnitor : ∀ X : C, tensorObj unit X ⟶ X
  /-- The right unitor arrow `X ⊗ 𝟙 ⟶ X`. -/
  rightUnitor : ∀ X : C, tensorObj X unit ⟶ X

/-- A tensor quiver with a braiding arrow `X ⊗ Y ⟶ Y ⊗ X` for every pair of vertices. It is what
makes the product of formal matrix coefficients commutative. -/
class BraidedTensorQuiver (C : Type*) [Quiver C] extends TensorQuiver C where
  /-- The braiding arrow `X ⊗ Y ⟶ Y ⊗ X`. -/
  braiding : ∀ X Y : C, tensorObj X Y ⟶ tensorObj Y X

open TensorQuiver

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]

/-- A tensor structure on a fibre `F` over a tensor quiver: isomorphisms
`μ X Y : F X ⊗ F Y ≃ F (X ⊗ Y)` and `ε : R ≃ F 𝟙` such that `F` sends the whiskering, associator
and unitor arrows to the corresponding maps of modules. The compatibilities are stated on pure
tensors. A monoidal functor from a monoidal category to finite free modules is the main
example. -/
class Fibre.Tensor [TensorQuiver C] (F : Fibre R C) where
  /-- The isomorphism `F X ⊗ F Y ≃ F (X ⊗ Y)`. -/
  μ (F) : ∀ X Y : C, F.obj X ⊗[R] F.obj Y ≃ₗ[R] F.obj (tensorObj X Y)
  /-- The isomorphism `R ≃ F 𝟙`. -/
  ε (F) : R ≃ₗ[R] F.obj (unit C)
  /-- Naturality of `μ` in the first variable: `F (f ⊗ Y) (μ (x ⊗ y)) = μ (F f x ⊗ y)`. -/
  map_whiskerRight (F) : ∀ {X X' : C} (f : X ⟶ X') (Y : C) (x : F.obj X) (y : F.obj Y),
    F.map (whiskerRight f Y) (μ X Y (x ⊗ₜ[R] y)) = μ X' Y (F.map f x ⊗ₜ[R] y)
  /-- Naturality of `μ` in the second variable: `F (X ⊗ g) (μ (x ⊗ y)) = μ (x ⊗ F g y)`. -/
  map_whiskerLeft (F) : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y') (x : F.obj X) (y : F.obj Y),
    F.map (whiskerLeft X g) (μ X Y (x ⊗ₜ[R] y)) = μ X Y' (x ⊗ₜ[R] F.map g y)
  /-- The associator arrow acts as the associativity of the tensor product of modules:
  `F α (μ (μ (x ⊗ y) ⊗ z)) = μ (x ⊗ μ (y ⊗ z))`. -/
  map_associator (F) : ∀ (X Y Z : C) (x : F.obj X) (y : F.obj Y) (z : F.obj Z),
    F.map (associator X Y Z) (μ (tensorObj X Y) Z (μ X Y (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      μ X (tensorObj Y Z) (x ⊗ₜ[R] μ Y Z (y ⊗ₜ[R] z))
  /-- The left unitor arrow acts as scalar multiplication: `F λ (μ (ε r ⊗ x)) = r • x`. -/
  map_leftUnitor (F) : ∀ (X : C) (r : R) (x : F.obj X),
    F.map (leftUnitor X) (μ (unit C) X (ε r ⊗ₜ[R] x)) = r • x
  /-- The right unitor arrow acts as scalar multiplication: `F ρ (μ (x ⊗ ε r)) = r • x`. -/
  map_rightUnitor (F) : ∀ (X : C) (x : F.obj X) (r : R),
    F.map (rightUnitor X) (μ X (unit C) (x ⊗ₜ[R] ε r)) = r • x

/-- A tensor structure on a fibre over a braided tensor quiver is *braided* when the fibre sends
the braiding arrows to the exchange of the two tensor factors. -/
class Fibre.Braided [BraidedTensorQuiver C] (F : Fibre R C) [F.Tensor] : Prop where
  /-- The braiding arrow acts as the exchange of factors: `F β (μ (x ⊗ y)) = μ (y ⊗ x)`. -/
  map_braiding (F) : ∀ (X Y : C) (x : F.obj X) (y : F.obj Y),
    F.map (BraidedTensorQuiver.braiding X Y) (Fibre.Tensor.μ F X Y (x ⊗ₜ[R] y)) =
      Fibre.Tensor.μ F Y X (y ⊗ₜ[R] x)

attribute [simp] Fibre.Tensor.map_whiskerRight Fibre.Tensor.map_whiskerLeft
  Fibre.Tensor.map_associator Fibre.Tensor.map_leftUnitor Fibre.Tensor.map_rightUnitor
  Fibre.Braided.map_braiding

namespace Fibre.Tensor

variable [TensorQuiver C] (F : Fibre R C) [F.Tensor]

section Ext

variable {P : Type*} [AddCommMonoid P] [Module R P]

/-- Two linear maps out of `F (X ⊗ Y)` are equal if they agree on the elements `μ (x ⊗ y)`,
because `μ` is surjective. -/
theorem linearMap_ext {X Y : C} {φ ψ : F.obj (tensorObj X Y) →ₗ[R] P}
    (h : ∀ (x : F.obj X) (y : F.obj Y), φ (μ F X Y (x ⊗ₜ[R] y)) = ψ (μ F X Y (x ⊗ₜ[R] y))) :
    φ = ψ := by
  have h' : φ ∘ₗ (μ F X Y).toLinearMap = ψ ∘ₗ (μ F X Y).toLinearMap := TensorProduct.ext' h
  ext w
  simpa using LinearMap.congr_fun h' ((μ F X Y).symm w)

/-- Two linear maps out of `F ((X ⊗ Y) ⊗ Z)` are equal if they agree on the elements
`μ (μ (x ⊗ y) ⊗ z)`. -/
theorem linearMap_ext₃ {X Y Z : C} {φ ψ : F.obj (tensorObj (tensorObj X Y) Z) →ₗ[R] P}
    (h : ∀ (x : F.obj X) (y : F.obj Y) (z : F.obj Z),
      φ (μ F (tensorObj X Y) Z (μ F X Y (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
        ψ (μ F (tensorObj X Y) Z (μ F X Y (x ⊗ₜ[R] y) ⊗ₜ[R] z))) :
    φ = ψ := by
  refine linearMap_ext F fun w z => ?_
  have h' := linearMap_ext F
    (φ := φ ∘ₗ (μ F (tensorObj X Y) Z).toLinearMap ∘ₗ (TensorProduct.mk R _ _).flip z)
    (ψ := ψ ∘ₗ (μ F (tensorObj X Y) Z).toLinearMap ∘ₗ (TensorProduct.mk R _ _).flip z)
    fun x y => by simpa using h x y z
  simpa using LinearMap.congr_fun h' w

/-- Two linear maps out of `F 𝟙` are equal if they agree on `ε 1`. -/
theorem linearMap_ext_unit {φ ψ : F.obj (unit C) →ₗ[R] P} (h : φ (ε F 1) = ψ (ε F 1)) :
    φ = ψ := by
  have h' : φ ∘ₗ (ε F).toLinearMap = ψ ∘ₗ (ε F).toLinearMap := LinearMap.ext_ring h
  ext w
  simpa using LinearMap.congr_fun h' ((ε F).symm w)

/-- Two linear maps out of `F (𝟙 ⊗ X)` are equal if they agree on the elements `μ (ε 1 ⊗ x)`. -/
theorem linearMap_ext_unit_left {X : C} {φ ψ : F.obj (tensorObj (unit C) X) →ₗ[R] P}
    (h : ∀ x : F.obj X,
      φ (μ F (unit C) X (ε F 1 ⊗ₜ[R] x)) = ψ (μ F (unit C) X (ε F 1 ⊗ₜ[R] x))) :
    φ = ψ := by
  refine linearMap_ext F fun e x => ?_
  have h' := linearMap_ext_unit F
    (φ := φ ∘ₗ (μ F (unit C) X).toLinearMap ∘ₗ (TensorProduct.mk R _ _).flip x)
    (ψ := ψ ∘ₗ (μ F (unit C) X).toLinearMap ∘ₗ (TensorProduct.mk R _ _).flip x)
    (by simpa using h x)
  simpa using LinearMap.congr_fun h' e

/-- Two linear maps out of `F (X ⊗ 𝟙)` are equal if they agree on the elements `μ (x ⊗ ε 1)`. -/
theorem linearMap_ext_unit_right {X : C} {φ ψ : F.obj (tensorObj X (unit C)) →ₗ[R] P}
    (h : ∀ x : F.obj X,
      φ (μ F X (unit C) (x ⊗ₜ[R] ε F 1)) = ψ (μ F X (unit C) (x ⊗ₜ[R] ε F 1))) :
    φ = ψ := by
  refine linearMap_ext F fun x e => ?_
  have h' := linearMap_ext_unit F
    (φ := φ ∘ₗ (μ F X (unit C)).toLinearMap ∘ₗ TensorProduct.mk R _ _ x)
    (ψ := ψ ∘ₗ (μ F X (unit C)).toLinearMap ∘ₗ TensorProduct.mk R _ _ x)
    (by simpa using h x)
  simpa using LinearMap.congr_fun h' e

end Ext

/-- An arrow in the first variable can be moved out of a tensor product of functionals:
`((γ ∘ F f) ⊠ γ') ∘ μ⁻¹ = ((γ ⊠ γ') ∘ μ⁻¹) ∘ F (f ⊗ Y)`. -/
theorem dualDistrib_comp_whiskerRight {X X' : C} (f : X ⟶ X') (Y : C) (γ : Dual R (F.obj X'))
    (γ' : Dual R (F.obj Y)) :
    TensorProduct.dualDistrib R _ _ ((γ ∘ₗ F.map f) ⊗ₜ[R] γ') ∘ₗ (μ F X Y).symm.toLinearMap =
      (TensorProduct.dualDistrib R _ _ (γ ⊗ₜ[R] γ') ∘ₗ (μ F X' Y).symm.toLinearMap) ∘ₗ
        F.map (whiskerRight f Y) :=
  linearMap_ext F fun x y => by simp

/-- An arrow in the second variable can be moved out of a tensor product of functionals:
`(γ ⊠ (γ' ∘ F g)) ∘ μ⁻¹ = ((γ ⊠ γ') ∘ μ⁻¹) ∘ F (X ⊗ g)`. -/
theorem dualDistrib_comp_whiskerLeft (X : C) {Y Y' : C} (g : Y ⟶ Y') (γ : Dual R (F.obj X))
    (γ' : Dual R (F.obj Y')) :
    TensorProduct.dualDistrib R _ _ (γ ⊗ₜ[R] (γ' ∘ₗ F.map g)) ∘ₗ (μ F X Y).symm.toLinearMap =
      (TensorProduct.dualDistrib R _ _ (γ ⊗ₜ[R] γ') ∘ₗ (μ F X Y').symm.toLinearMap) ∘ₗ
        F.map (whiskerLeft X g) :=
  linearMap_ext F fun x y => by simp

end Fibre.Tensor

namespace MatrixCoeff

open Fibre.Tensor

/-- The value of a map given by the universal property on an element of a coefficient space. This
complements `liftEquiv_apply_mk`. -/
@[simp]
theorem liftEquiv_apply_of {F G : Fibre R C} {P : Type*} [AddCommGroup P] [Module R P]
    (φ : compatible F G P) (X : C) (x : Dual R (F.obj X) ⊗[R] G.obj X) :
    liftEquiv F G P φ (of F G X x) = φ.1 X x :=
  lift_of φ.1 (mem_compatible.mp φ.2) X x

variable [TensorQuiver C] (F G : Fibre R C) [F.Tensor] [G.Tensor]

/-- The product on coefficient spaces, before the relations coming from arrows are imposed: the
linear map `((F X)* ⊗ G X) ⊗ ((F Y)* ⊗ G Y) → MatrixCoeff F G` that sends
`(γ ⊗ v) ⊗ (γ' ⊗ v')` to the generator `[X ⊗ Y, (γ ⊠ γ') ∘ μ_F⁻¹, μ_G (v ⊗ v')]`. -/
noncomputable def mulOf (X Y : C) :
    (Dual R (F.obj X) ⊗[R] G.obj X) ⊗[R] (Dual R (F.obj Y) ⊗[R] G.obj Y) →ₗ[R] MatrixCoeff F G :=
  of F G (tensorObj X Y) ∘ₗ
    TensorProduct.map
      ((μ F X Y).symm.toLinearMap.dualMap ∘ₗ TensorProduct.dualDistrib R (F.obj X) (F.obj Y))
      (μ G X Y).toLinearMap ∘ₗ
    (TensorProduct.tensorTensorTensorComm R (Dual R (F.obj X)) (G.obj X)
      (Dual R (F.obj Y)) (G.obj Y)).toLinearMap

variable {F G}

theorem mulOf_tmul_tmul {X Y : C} (γ : Dual R (F.obj X)) (v : G.obj X) (γ' : Dual R (F.obj Y))
    (v' : G.obj Y) :
    mulOf F G X Y ((γ ⊗ₜ[R] v) ⊗ₜ[R] (γ' ⊗ₜ[R] v')) =
      mk F G (tensorObj X Y)
        (TensorProduct.dualDistrib R _ _ (γ ⊗ₜ[R] γ') ∘ₗ (μ F X Y).symm.toLinearMap)
        (μ G X Y (v ⊗ₜ[R] v')) := by
  simp [mulOf, of_tmul, LinearMap.dualMap_apply']

/-- The product on coefficient spaces respects the relation attached to an arrow `f : X ⟶ X'` in
the first variable. The proof uses the arrow `f ⊗ Y`. -/
theorem mulOf_comp_tmul {X X' : C} (f : X ⟶ X') (Y : C) (γ : Dual R (F.obj X')) (v : G.obj X)
    (t : Dual R (F.obj Y) ⊗[R] G.obj Y) :
    mulOf F G X Y (((γ ∘ₗ F.map f) ⊗ₜ[R] v) ⊗ₜ[R] t) =
      mulOf F G X' Y ((γ ⊗ₜ[R] G.map f v) ⊗ₜ[R] t) := by
  induction t using TensorProduct.inductionOn with
  | tmul γ' v' =>
    rw [mulOf_tmul_tmul, mulOf_tmul_tmul, dualDistrib_comp_whiskerRight, mk_comp,
      map_whiskerRight]
  | add a b ha hb => rw [TensorProduct.tmul_add, map_add, ha, hb, TensorProduct.tmul_add, map_add]

/-- The product on coefficient spaces respects the relation attached to an arrow `g : Y ⟶ Y'` in
the second variable. The proof uses the arrow `X ⊗ g`. -/
theorem mulOf_tmul_comp (X : C) {Y Y' : C} (g : Y ⟶ Y') (s : Dual R (F.obj X) ⊗[R] G.obj X)
    (γ' : Dual R (F.obj Y')) (v' : G.obj Y) :
    mulOf F G X Y (s ⊗ₜ[R] ((γ' ∘ₗ F.map g) ⊗ₜ[R] v')) =
      mulOf F G X Y' (s ⊗ₜ[R] (γ' ⊗ₜ[R] G.map g v')) := by
  induction s using TensorProduct.inductionOn with
  | tmul γ v =>
    rw [mulOf_tmul_tmul, mulOf_tmul_tmul, dualDistrib_comp_whiskerLeft, mk_comp,
      map_whiskerLeft]
  | add a b ha hb => rw [TensorProduct.add_tmul, map_add, ha, hb, TensorProduct.add_tmul, map_add]

variable (F G)

/-- Multiplication on the left by an element `s` of the coefficient space at `X`, as a linear
endomorphism of `MatrixCoeff F G` that depends linearly on `s`. This is the first of the two
applications of the universal property in the construction of the product. -/
noncomputable def mulOfLeft (X : C) :
    Dual R (F.obj X) ⊗[R] G.obj X →ₗ[R] MatrixCoeff F G →ₗ[R] MatrixCoeff F G :=
  (liftEquiv F G (MatrixCoeff F G)).toLinearMap ∘ₗ
    LinearMap.codRestrict (compatible F G (MatrixCoeff F G))
      (LinearMap.pi fun Y => TensorProduct.curry (mulOf F G X Y))
      fun s => mem_compatible.mpr fun _ _ g γ' v' => mulOf_tmul_comp X g s γ' v'

variable {F G}

theorem mulOfLeft_apply_of {X Y : C} (s : Dual R (F.obj X) ⊗[R] G.obj X)
    (t : Dual R (F.obj Y) ⊗[R] G.obj Y) :
    mulOfLeft F G X s (of F G Y t) = mulOf F G X Y (s ⊗ₜ[R] t) :=
  liftEquiv_apply_of _ Y t

theorem mulOfLeft_apply_mk {X Y : C} (s : Dual R (F.obj X) ⊗[R] G.obj X) (γ' : Dual R (F.obj Y))
    (v' : G.obj Y) :
    mulOfLeft F G X s (mk F G Y γ' v') = mulOf F G X Y (s ⊗ₜ[R] (γ' ⊗ₜ[R] v')) :=
  mulOfLeft_apply_of s (γ' ⊗ₜ[R] v')

variable (F G)

/-- **The product of formal matrix coefficients**, as a bilinear map. On generators it is
`[X, γ, v] * [Y, γ', v'] = [X ⊗ Y, (γ ⊠ γ') ∘ μ_F⁻¹, μ_G (v ⊗ v')]`, see `mulₗ_mk_mk`. That it
respects the relations in both variables is the naturality of the tensor structures of `F` and
`G` with respect to the whiskering arrows. In `MotivicCoaction.Tensor.Ring` it becomes the
multiplication of a ring. -/
noncomputable def mulₗ : MatrixCoeff F G →ₗ[R] MatrixCoeff F G →ₗ[R] MatrixCoeff F G :=
  lift (mulOfLeft F G) fun X X' f γ v => hom_ext fun Y γ' v' => by
    rw [mulOfLeft_apply_mk, mulOfLeft_apply_mk]
    exact mulOf_comp_tmul f Y γ v _

variable {F G}

theorem mulₗ_of_of {X Y : C} (s : Dual R (F.obj X) ⊗[R] G.obj X)
    (t : Dual R (F.obj Y) ⊗[R] G.obj Y) :
    mulₗ F G (of F G X s) (of F G Y t) = mulOf F G X Y (s ⊗ₜ[R] t) := by
  rw [mulₗ, lift_of, mulOfLeft_apply_of]

/-- **The product of two generators**:
`[X, γ, v] * [Y, γ', v'] = [X ⊗ Y, (γ ⊠ γ') ∘ μ_F⁻¹, μ_G (v ⊗ v')]`, where `γ ⊠ γ'` is the
functional `x ⊗ y ↦ γ x * γ' y`. For motivic periods this says that the product of the periods of
`v` along `γ` and of `v'` along `γ'` is the period of `v ⊗ v'` along `γ ⊗ γ'`. -/
theorem mulₗ_mk_mk {X Y : C} (γ : Dual R (F.obj X)) (v : G.obj X) (γ' : Dual R (F.obj Y))
    (v' : G.obj Y) :
    mulₗ F G (mk F G X γ v) (mk F G Y γ' v') =
      mk F G (tensorObj X Y)
        (TensorProduct.dualDistrib R _ _ (γ ⊗ₜ[R] γ') ∘ₗ (μ F X Y).symm.toLinearMap)
        (μ G X Y (v ⊗ₜ[R] v')) := by
  rw [mulₗ, lift_mk, mulOfLeft_apply_mk, mulOf_tmul_tmul]

end MatrixCoeff

end MotivicCoaction
