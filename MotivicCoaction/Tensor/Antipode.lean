/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Tensor.Comul
public import MotivicCoaction.Tensor.Dual
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The antipode of formal matrix coefficients

Let `C` be a tensor quiver with duals (`DualQuiver C`) and let `F`, `G` be fibres on `C` with
tensor structures and duals (`Fibre.Tensor`, `Fibre.Dual`). This file constructs the *antipode*

`S = antipode F G : MatrixCoeff F G → MatrixCoeff G F`,
`S [X, γ, v] = [X^∨, (ξ ↦ δ_G ξ v), δ_F⁻¹ γ]`.

It exchanges the two fibres and passes to the dual vertex: the vector `v` of `G X` becomes a
functional on `G (X^∨)`, and the functional `γ` on `F X` becomes a vector of `F (X^∨)`. The main
results are the two identities

`m ∘ (S_{F,G} ⊗ id) ∘ Δ = η ∘ ε`   in `MatrixCoeff G F`,
`m ∘ (id ⊗ S_{G,F}) ∘ Δ = η ∘ ε`   in `MatrixCoeff F G`,

where `Δ = comul F G F : MatrixCoeff F F → MatrixCoeff F G ⊗ MatrixCoeff G F` is the
comultiplication through the middle fibre `G`, `ε` is the counit of `MatrixCoeff F F`, `m` is the
multiplication and `η` the unit. In elements they read `∑ S a₁ * a₂ = ε a • 1` and
`∑ a₁ * S a₂ = ε a • 1`.

For `G = F` these are the two axioms of a Hopf algebra. So the bialgebra `MatrixCoeff F F` of
`MotivicCoaction.Tensor.Comul` is a Hopf algebra, an instance of Mathlib's `HopfAlgebra`. For
`F = ω_dR` on a Tannakian category this is the Hopf algebra `𝒫^𝔡𝔯` of de Rham periods.

For two different fibres the identities say that the formal matrix coefficients between `F` and
`G` form a torsor. On points with values in a commutative algebra this becomes the statement
that every monoidal comparison between `F` and `G` is invertible, which is proved in
`MotivicCoaction.Tensor.Inverse`. For `F = ω_B` and `G = ω_dR` the antipode is a linear map from
motivic periods `𝒫^𝔪` to the formal matrix coefficients in the opposite order, in which the roles
of cycles and of forms are exchanged.

## Why the antipode is well defined

Let `f : X ⟶ Y` be an arrow, `γ` a functional on `F Y` and `v` a vector of `G X`. The first axiom
of `Fibre.Dual` for `F` gives `δ_F⁻¹ (γ ∘ F f) = F f^∨ (δ_F⁻¹ γ)`. The relation of
`MatrixCoeff G F` attached to the arrow `f^∨ : Y^∨ ⟶ X^∨` then moves `f^∨` to the functional,

`S [X, γ ∘ F f, v] = [X^∨, (ξ ↦ δ_G ξ v), F f^∨ (δ_F⁻¹ γ)]`
`  = [Y^∨, (ξ ↦ δ_G (G f^∨ ξ) v), δ_F⁻¹ γ]`,

and the same axiom for `G` gives `δ_G (G f^∨ ξ) v = δ_G ξ (G f v)`. So the result is
`S [Y, γ, G f v]`.

## Why the two identities hold

Let `a = [X, γ, v]` be a generator of `MatrixCoeff F F` and let `(eᵢ)` be a basis of `G X`, so
that `Δ a = ∑ i, [X, γ, eᵢ] ⊗ [X, eᵢ*, v]`.

For the first identity, the product formula gives

`∑ i, S [X, γ, eᵢ] * [X, eᵢ*, v]`
`  = ∑ i, [X^∨ ⊗ X, ((ξ ↦ δ_G ξ eᵢ) ⊠ eᵢ*) ∘ μ_G⁻¹, μ_F (δ_F⁻¹ γ ⊗ v)]`.

The sum of the functionals sends `μ_G (ξ ⊗ x)` to `δ_G ξ x`, so it is `ε_G⁻¹ ∘ G ev` by the second
axiom of `Fibre.Dual` for `G`. The relation attached to the evaluation arrow `ev : X^∨ ⊗ X ⟶ 𝟙`
and the same axiom for `F` turn the generator into
`[𝟙, ε_G⁻¹, F ev (μ_F (δ_F⁻¹ γ ⊗ v))] = [𝟙, ε_G⁻¹, ε_F (γ v)]`, which is `γ v • 1`.

For the second identity,

`∑ i, [X, γ, eᵢ] * S [X, eᵢ*, v]`
`  = ∑ i, [X ⊗ X^∨, (γ ⊠ (ξ ↦ δ_F ξ v)) ∘ μ_F⁻¹, μ_G (eᵢ ⊗ δ_G⁻¹ eᵢ*)]`.

The sum of the vectors is `G coev (ε_G 1)` by the third axiom for `G`. The relation attached to
the coevaluation arrow `coev : 𝟙 ⟶ X ⊗ X^∨` turns the generator into
`[𝟙, (γ ⊠ (ξ ↦ δ_F ξ v)) ∘ μ_F⁻¹ ∘ F coev, ε_G 1]`, and the third axiom for `F` says that this
functional is `γ v • ε_F⁻¹`. The result is again `γ v • 1`.

## Main definitions

* `MotivicCoaction.MatrixCoeff.antipode`: the antipode `MatrixCoeff F G →ₗ[R] MatrixCoeff G F`.
* `MotivicCoaction.MatrixCoeff.instHopfAlgebra`: the Hopf algebra `MatrixCoeff F F`.

## Main statements

* `MotivicCoaction.MatrixCoeff.antipode_mk`: the antipode of a generator.
* `MotivicCoaction.MatrixCoeff.mul_antipode_rTensor_comul`,
  `MotivicCoaction.MatrixCoeff.mul_antipode_lTensor_comul`: the two identities, as equalities of
  linear maps, with applied forms `mul_antipode_rTensor_comul_apply` and
  `mul_antipode_lTensor_comul_apply`.
* `MotivicCoaction.MatrixCoeff.sum_antipode_mk_mul_mk`,
  `MotivicCoaction.MatrixCoeff.sum_mk_mul_antipode_mk`: the same identities on a generator, in an
  arbitrary finite basis of the middle module.
* `MotivicCoaction.MatrixCoeff.antipode_one`: the antipode preserves the unit.
* `MotivicCoaction.MatrixCoeff.comul_comp_antipode`: the antipode reverses the comultiplication,
  `Δ (S a) = ∑ S a₂ ⊗ S a₁`.
* `MotivicCoaction.MatrixCoeff.counit_antipode`: the antipode preserves the counit.

## Implementation notes

The instance `instHopfAlgebra` only adds the antipode and the two axioms to the existing
bialgebra `MatrixCoeff.instBialgebra`. The `example`s after it check that the bialgebra, the
coalgebra and the algebra found through the Hopf algebra are the existing instances, already for
the unifier at the transparency used for instances. When the quiver has braiding arrows and the
tensor structure of `F` is braided, the existing commutative ring structure and the Hopf algebra
structure combine, so that `MatrixCoeff F F` is a commutative Hopf algebra.

In the prose of this file `X^∨` stands for `DualQuiver.dualObj X`, the functional `ξ ↦ δ ξ v` is
`Fibre.Dual.δFlip _ X v` in the statements, and `γ ⊠ γ'` is the functional `x ⊗ y ↦ γ x * γ' y`.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

open TensorQuiver DualQuiver

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]

namespace MatrixCoeff

open Fibre.Tensor Fibre.Dual

section Antipode

variable [TensorQuiver C] [DualQuiver C] (F G : Fibre R C) [F.Tensor] [G.Tensor] [F.Dual]
  [G.Dual]

/-- The antipode on coefficient spaces, before the relations coming from arrows are imposed: the
linear map `(F X)* ⊗ G X → MatrixCoeff G F` that sends `γ ⊗ v` to the generator
`[X^∨, (ξ ↦ δ_G ξ v), δ_F⁻¹ γ]`. -/
noncomputable def antipodeOf (X : C) : Dual R (F.obj X) ⊗[R] G.obj X →ₗ[R] MatrixCoeff G F :=
  of G F (dualObj X) ∘ₗ
    TensorProduct.map (δFlip G X).toLinearMap (δ F X).symm.toLinearMap ∘ₗ
      (TensorProduct.comm R (Dual R (F.obj X)) (G.obj X)).toLinearMap

variable {F G} in
theorem antipodeOf_tmul (X : C) (γ : Dual R (F.obj X)) (v : G.obj X) :
    antipodeOf F G X (γ ⊗ₜ[R] v) = mk G F (dualObj X) (δFlip G X v) ((δ F X).symm γ) := by
  simp [antipodeOf, of_tmul]

/-- **The antipode of formal matrix coefficients**, a linear map from `MatrixCoeff F G` to
`MatrixCoeff G F`. On generators it is `S [X, γ, v] = [X^∨, (ξ ↦ δ_G ξ v), δ_F⁻¹ γ]`, see
`antipode_mk`. That it respects the relations is the compatibility of `δ_F` and `δ_G` with the
transposes of arrows. For `G = F` it is the antipode of the Hopf algebra `MatrixCoeff F F`. -/
noncomputable def antipode : MatrixCoeff F G →ₗ[R] MatrixCoeff G F :=
  lift (antipodeOf F G) fun X Y f γ v => by
    rw [antipodeOf_tmul, antipodeOf_tmul, ← map_dualMap_symm, ← mk_comp, δFlip_comp_map_dualMap]

variable {F G} in
/-- **The antipode of a generator**: `S [X, γ, v] = [X^∨, (ξ ↦ δ_G ξ v), δ_F⁻¹ γ]`. The two fibres
are exchanged, the vector becomes a functional and the functional a vector, both at the dual
vertex. -/
@[simp]
theorem antipode_mk (X : C) (γ : Dual R (F.obj X)) (v : G.obj X) :
    antipode F G (mk F G X γ v) = mk G F (dualObj X) (δFlip G X v) ((δ F X).symm γ) := by
  rw [antipode, lift_mk, antipodeOf_tmul]

section Torsor

/-! ### The two identities -/

variable {F G} in
/-- **The first identity on a generator**, in any finite basis `(eᵢ)` of the middle module `G X`:
`∑ i, S [X, γ, eᵢ] * [X, eᵢ*, v] = γ v • 1` in `MatrixCoeff G F`. This is the relation attached to
the evaluation arrow `X^∨ ⊗ X ⟶ 𝟙`. -/
theorem sum_antipode_mk_mul_mk {X : C} {ι : Type*} [Fintype ι] (e : Basis ι R (G.obj X))
    (γ : Dual R (F.obj X)) (v : F.obj X) :
    ∑ i, antipode F G (mk F G X γ (e i)) * mk G F X (e.coord i) v =
      algebraMap R (MatrixCoeff G F) (γ v) := by
  simp only [antipode_mk, mk_mul_mk]
  rw [← mk_sum_left, sum_dualDistrib_δFlip_tmul_coord, mk_comp, map_ev,
    LinearEquiv.apply_symm_apply, ← algebraMap_eq_mk]

variable {F G} in
/-- **The second identity on a generator**, in any finite basis `(eᵢ)` of the middle module
`G X`: `∑ i, [X, γ, eᵢ] * S [X, eᵢ*, v] = γ v • 1` in `MatrixCoeff F G`. This is the relation
attached to the coevaluation arrow `𝟙 ⟶ X ⊗ X^∨`. -/
theorem sum_mk_mul_antipode_mk {X : C} {ι : Type*} [Fintype ι] (e : Basis ι R (G.obj X))
    (γ : Dual R (F.obj X)) (v : F.obj X) :
    ∑ i, mk F G X γ (e i) * antipode G F (mk G F X (e.coord i) v) =
      algebraMap R (MatrixCoeff F G) (γ v) := by
  simp only [antipode_mk, mk_mul_mk]
  rw [← mk_sum_right, ← map_sum, ← map_coev_eq_sum G X e, ← mk_comp, dualDistrib_comp_map_coev,
    mk_smul_left, ← one_def, Algebra.algebraMap_eq_smul_one]

/-- **The first identity**: `m ∘ (S ⊗ id) ∘ Δ = η ∘ ε` as linear maps from `MatrixCoeff F F` to
`MatrixCoeff G F`, where `Δ` is the comultiplication through `G` and `S = antipode F G`. In
elements, `∑ S a₁ * a₂ = ε a • 1`. For `G = F` this is the first antipode axiom of a Hopf
algebra. -/
theorem mul_antipode_rTensor_comul :
    LinearMap.mul' R (MatrixCoeff G F) ∘ₗ (antipode F G).rTensor (MatrixCoeff G F) ∘ₗ
        comul F G F =
      Algebra.linearMap R (MatrixCoeff G F) ∘ₗ counit F := by
  refine hom_ext fun X γ v => ?_
  simp only [LinearMap.comp_apply, comul_mk (Free.chooseBasis R (G.obj X)), map_sum,
    LinearMap.rTensor_tmul, LinearMap.mul'_apply, counit_mk, Algebra.linearMap_apply]
  exact sum_antipode_mk_mul_mk _ γ v

/-- **The second identity**: `m ∘ (id ⊗ S) ∘ Δ = η ∘ ε` as linear maps from `MatrixCoeff F F` to
`MatrixCoeff F G`, where `Δ` is the comultiplication through `G` and `S = antipode G F`. In
elements, `∑ a₁ * S a₂ = ε a • 1`. For `G = F` this is the second antipode axiom of a Hopf
algebra. -/
theorem mul_antipode_lTensor_comul :
    LinearMap.mul' R (MatrixCoeff F G) ∘ₗ (antipode G F).lTensor (MatrixCoeff F G) ∘ₗ
        comul F G F =
      Algebra.linearMap R (MatrixCoeff F G) ∘ₗ counit F := by
  refine hom_ext fun X γ v => ?_
  simp only [LinearMap.comp_apply, comul_mk (Free.chooseBasis R (G.obj X)), map_sum,
    LinearMap.lTensor_tmul, LinearMap.mul'_apply, counit_mk, Algebra.linearMap_apply]
  exact sum_mk_mul_antipode_mk _ γ v

/-- The first identity applied to an element: `m ((S ⊗ id) (Δ a)) = ε a • 1`. -/
@[simp]
theorem mul_antipode_rTensor_comul_apply (a : MatrixCoeff F F) :
    LinearMap.mul' R (MatrixCoeff G F)
        ((antipode F G).rTensor (MatrixCoeff G F) (comul F G F a)) =
      algebraMap R (MatrixCoeff G F) (counit F a) :=
  congr($(mul_antipode_rTensor_comul F G) a)

/-- The second identity applied to an element: `m ((id ⊗ S) (Δ a)) = ε a • 1`. -/
@[simp]
theorem mul_antipode_lTensor_comul_apply (a : MatrixCoeff F F) :
    LinearMap.mul' R (MatrixCoeff F G)
        ((antipode G F).lTensor (MatrixCoeff F G) (comul F G F a)) =
      algebraMap R (MatrixCoeff F G) (counit F a) :=
  congr($(mul_antipode_lTensor_comul F G) a)

end Torsor

section Compatibility

/-! ### Unit, counit and comultiplication -/

/-- **The antipode preserves the unit.** This is the first identity applied to the unit of
`MatrixCoeff F F`. -/
@[simp]
theorem antipode_one : antipode F G 1 = 1 := by
  have h := mul_antipode_rTensor_comul_apply F G 1
  rwa [comul_one, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
    mul_one, counit_one, map_one (algebraMap R (MatrixCoeff G F))] at h

@[simp]
theorem antipode_algebraMap (r : R) :
    antipode F G (algebraMap R (MatrixCoeff F G) r) = algebraMap R (MatrixCoeff G F) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one, Algebra.algebraMap_eq_smul_one]

/-- The antipode of `MatrixCoeff F F` preserves the counit, as an equality of linear maps. -/
theorem counit_comp_antipode : counit F ∘ₗ antipode F F = counit F :=
  hom_ext fun X γ v => by simp

/-- **The antipode preserves the counit**: `ε (S a) = ε a`. On a generator both sides are
`γ v`. -/
@[simp]
theorem counit_antipode (a : MatrixCoeff F F) : counit F (antipode F F a) = counit F a :=
  congr($(counit_comp_antipode F) a)

/-- **The antipode reverses the comultiplication**: for three fibres `F`, `G`, `H`,
`Δ (S a) = ∑ S a₂ ⊗ S a₁`, where `Δ a = ∑ a₁ ⊗ a₂` is the comultiplication of `MatrixCoeff F G`
through `H`. The proof computes the left side in the basis of `H (X^∨)` dual to a basis of
`H X`. -/
theorem comul_comp_antipode (H : Fibre R C) [H.Tensor] [H.Dual] :
    comul G H F ∘ₗ antipode F G =
      TensorProduct.map (antipode H G) (antipode F H) ∘ₗ
        (TensorProduct.comm R (MatrixCoeff F H) (MatrixCoeff H G)).toLinearMap ∘ₗ
          comul F H G := by
  classical
  refine hom_ext fun X γ v => ?_
  have h := Free.chooseBasis R (H.obj X)
  simp only [LinearMap.comp_apply, antipode_mk, comul_mk (dualBasis H h), comul_mk h, map_sum,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul, dualBasis_apply,
    dualBasis_coord]

/-- The antipode reverses the comultiplication, applied to an element. -/
theorem comul_antipode (H : Fibre R C) [H.Tensor] [H.Dual] (a : MatrixCoeff F G) :
    comul G H F (antipode F G a) =
      TensorProduct.map (antipode H G) (antipode F H)
        (TensorProduct.comm R (MatrixCoeff F H) (MatrixCoeff H G) (comul F H G a)) :=
  congr($(comul_comp_antipode F G H) a)

end Compatibility

section Hopf

/-! ### The Hopf algebra of one fibre -/

/-- **The Hopf algebra of formal matrix coefficients of one fibre** with a tensor structure and
duals. Its antipode is `S [X, γ, v] = [X^∨, (ξ ↦ δ ξ v), δ⁻¹ γ]`, and its bialgebra structure is
`instBialgebra` by definition, see `hopfAlgebra_toBialgebra`. For `F = ω_dR` on a Tannakian
category this is the Hopf algebra `𝒫^𝔡𝔯` of de Rham periods. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (MatrixCoeff F F) where
  antipode := antipode F F
  mul_antipode_rTensor_comul := mul_antipode_rTensor_comul F F
  mul_antipode_lTensor_comul := mul_antipode_lTensor_comul F F

/-- The antipode of the Hopf algebra `MatrixCoeff F F` is `MatrixCoeff.antipode F F`, by
definition. -/
theorem hopfAlgebra_antipode :
    (HopfAlgebraStruct.antipode R : MatrixCoeff F F →ₗ[R] MatrixCoeff F F) = antipode F F :=
  rfl

/-- The bialgebra underlying the Hopf algebra `MatrixCoeff F F` is the bialgebra of
`MotivicCoaction.Tensor.Comul`, by definition. -/
theorem hopfAlgebra_toBialgebra :
    (HopfAlgebraStruct.toBialgebra : Bialgebra R (MatrixCoeff F F)) = instBialgebra :=
  rfl

example : (HopfAlgebraStruct.toBialgebra : Bialgebra R (MatrixCoeff F F)) = instBialgebra := by
  with_reducible_and_instances rfl

example : (Bialgebra.toCoalgebra : Coalgebra R (MatrixCoeff F F)) = instCoalgebra F := by
  with_reducible_and_instances rfl

example : (Bialgebra.toAlgebra : Algebra R (MatrixCoeff F F)) = instAlgebra := by
  with_reducible_and_instances rfl

example (a : MatrixCoeff F F) :
    Coalgebra.counit (R := R) (HopfAlgebra.antipode R a) = Coalgebra.counit a :=
  HopfAlgebra.counit_antipode a

end Hopf

end Antipode

section Braided

/-! ### The commutative Hopf algebra of a braided fibre -/

variable [BraidedTensorQuiver C] [DualQuiver C] (F : Fibre R C) [F.Tensor] [F.Braided] [F.Dual]

noncomputable example : HopfAlgebra R (MatrixCoeff F F) := inferInstance

noncomputable example : CommRing (MatrixCoeff F F) := inferInstance

example (a b : MatrixCoeff F F) :
    HopfAlgebra.antipode R a * b = b * HopfAlgebra.antipode R a :=
  mul_comm _ _

end Braided

end MatrixCoeff

end MotivicCoaction
