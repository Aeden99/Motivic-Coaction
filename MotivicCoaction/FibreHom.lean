/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Period

/-!
# Morphisms of fibres act on one side of the coaction

A morphism of fibres `τ : F ⟶ F'` is a family of linear maps `τ X : F X → F' X` commuting with
the arrows of the quiver. Formal matrix coefficients are contravariant in the first fibre and
covariant in the second:

* `τ^* : 𝒫(F', G) → 𝒫(F, G)`,  `[X, γ, v] ↦ [X, γ ∘ τ X, v]`  (`MatrixCoeff.mapLeft`),
* `θ_* : 𝒫(F, G) → 𝒫(F, G')`,  `[X, γ, v] ↦ [X, γ, θ X v]`  (`MatrixCoeff.mapRight`).

The comultiplication `Δ : 𝒫(F, H) → 𝒫(F, G) ⊗ 𝒫(G, H)` sees a morphism of the first fibre only
in its left factor and a morphism of the last fibre only in its right factor,

`Δ ∘ τ^* = (τ^* ⊗ id) ∘ Δ`,   `Δ ∘ θ_* = (id ⊗ θ_*) ∘ Δ`,

and a morphism `σ : G ⟶ G'` of the middle fibre can be moved across the tensor product,

`(id ⊗ σ^*) ∘ Δ = (σ_* ⊗ id) ∘ Δ`.

For the motivic coaction `Δ : 𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯` these are the algebraic core of two familiar
rules. An endomorphism of the Betti fibre, such as a monodromy or variation operator, acts on
the left factor only, which is the statement that discontinuities act on the first entry of the
coaction. An endomorphism of the de Rham fibre, such as the matrix of a connection, acts on the
right factor only, which is the linear part of the statement that derivatives act on the last
entry. A true derivative is a derivation and needs a base ring of functions; only the linear
statement is made here.

## Main definitions

* `MotivicCoaction.Fibre.Hom`: morphisms of fibres, with identity and composition.
* `MotivicCoaction.MatrixCoeff.mapLeft`, `MotivicCoaction.MatrixCoeff.mapRight`.
* `MotivicCoaction.Comparison.precomp`, `MotivicCoaction.Comparison.postcomp`: transport of a
  comparison along morphisms of fibres.

## Main statements

* `MotivicCoaction.MatrixCoeff.comul_comp_mapLeft`: `Δ ∘ τ^* = (τ^* ⊗ id) ∘ Δ`.
* `MotivicCoaction.MatrixCoeff.comul_comp_mapRight`: `Δ ∘ θ_* = (id ⊗ θ_*) ∘ Δ`.
* `MotivicCoaction.MatrixCoeff.lTensor_mapLeft_comp_comul`: the middle fibre is balanced.
* `MotivicCoaction.MatrixCoeff.counit_comp_mapLeft`: the counit is balanced.
* `MotivicCoaction.Comparison.per_precomp`, `MotivicCoaction.Comparison.per_postcomp`: period
  maps of transported comparisons.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]

/-- A morphism of fibres: a linear map between the values at every vertex, commuting with the
linear maps attached to the arrows. -/
@[ext]
structure Fibre.Hom (F F' : Fibre R C) where
  /-- The component of the morphism at a vertex. -/
  app : ∀ X : C, F.obj X →ₗ[R] F'.obj X
  /-- Compatibility with the arrows of the quiver. -/
  naturality : ∀ {X Y : C} (f : X ⟶ Y) (x : F.obj X), app Y (F.map f x) = F'.map f (app X x)

namespace Fibre.Hom

/-- The identity morphism of a fibre. -/
@[simps]
def id (F : Fibre R C) : Fibre.Hom F F where
  app _ := LinearMap.id
  naturality _ _ := rfl

/-- Composition of morphisms of fibres. -/
@[simps]
def comp {F F' F'' : Fibre R C} (τ : Fibre.Hom F F') (τ' : Fibre.Hom F' F'') :
    Fibre.Hom F F'' where
  app X := τ'.app X ∘ₗ τ.app X
  naturality f x := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, τ.naturality f x, τ'.naturality f]

/-- Naturality, in the form used for functionals: `(γ ∘ F' f) ∘ τ X = (γ ∘ τ Y) ∘ F f`. -/
theorem comp_map_comp_app {F F' : Fibre R C} (τ : Fibre.Hom F F') {X Y : C} (f : X ⟶ Y)
    (γ : Dual R (F'.obj Y)) : (γ ∘ₗ F'.map f) ∘ₗ τ.app X = (γ ∘ₗ τ.app Y) ∘ₗ F.map f :=
  LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      τ.naturality f x]

end Fibre.Hom

namespace MatrixCoeff

section MapLeft

variable {F F' F'' : Fibre R C} (τ : Fibre.Hom F F') (G : Fibre R C)

/-- Pullback of formal matrix coefficients along a morphism of the first fibre:
`[X, γ, v] ↦ [X, γ ∘ τ X, v]`. -/
noncomputable def mapLeft : MatrixCoeff F' G →ₗ[R] MatrixCoeff F G :=
  lift (fun X => of F G X ∘ₗ (τ.app X).dualMap.rTensor (G.obj X)) fun X Y f γ v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, LinearMap.dualMap_apply', LinearMap.dualMap_apply', of_tmul,
      of_tmul, τ.comp_map_comp_app f γ, mk_comp f (γ ∘ₗ τ.app Y) v]

@[simp]
theorem mapLeft_mk (X : C) (γ : Dual R (F'.obj X)) (v : G.obj X) :
    mapLeft τ G (mk F' G X γ v) = mk F G X (γ ∘ₗ τ.app X) v := by
  simp [mapLeft, of_tmul, LinearMap.dualMap_apply']

@[simp]
theorem mapLeft_id : mapLeft (Fibre.Hom.id F) G = LinearMap.id :=
  hom_ext fun X γ v => by simp

theorem mapLeft_comp (τ' : Fibre.Hom F' F'') :
    mapLeft (τ.comp τ') G = mapLeft τ G ∘ₗ mapLeft τ' G :=
  hom_ext fun X γ v => by simp [LinearMap.comp_assoc]

end MapLeft

section MapRight

variable (F : Fibre R C) {G G' G'' : Fibre R C} (θ : Fibre.Hom G G')

/-- Pushforward of formal matrix coefficients along a morphism of the second fibre:
`[X, γ, v] ↦ [X, γ, θ X v]`. -/
noncomputable def mapRight : MatrixCoeff F G →ₗ[R] MatrixCoeff F G' :=
  lift (fun X => of F G' X ∘ₗ (θ.app X).lTensor (Dual R (F.obj X))) fun X Y f γ v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, of_tmul, of_tmul, θ.naturality f v, mk_comp f γ (θ.app X v)]

@[simp]
theorem mapRight_mk (X : C) (γ : Dual R (F.obj X)) (v : G.obj X) :
    mapRight F θ (mk F G X γ v) = mk F G' X γ (θ.app X v) := by
  simp [mapRight, of_tmul]

@[simp]
theorem mapRight_id : mapRight F (Fibre.Hom.id G) = LinearMap.id :=
  hom_ext fun X γ v => by simp

theorem mapRight_comp (θ' : Fibre.Hom G' G'') :
    mapRight F (θ.comp θ') = mapRight F θ' ∘ₗ mapRight F θ :=
  hom_ext fun X γ v => by simp

end MapRight

section Commute

variable {F F' G G' H H' : Fibre R C}

/-- Pullback along the first fibre and pushforward along the second commute. -/
theorem mapLeft_comp_mapRight (τ : Fibre.Hom F F') (θ : Fibre.Hom G G') :
    mapLeft τ G' ∘ₗ mapRight F' θ = mapRight F θ ∘ₗ mapLeft τ G :=
  hom_ext fun X γ v => by simp

/-- **A morphism of the first fibre acts on the left factor of the comultiplication**:
`Δ ∘ τ^* = (τ^* ⊗ id) ∘ Δ`. For the motivic coaction and a variation operator on the Betti
fibre, this says that discontinuities act on the first entry. -/
theorem comul_comp_mapLeft (τ : Fibre.Hom F F') (G H : Fibre R C) :
    comul F G H ∘ₗ mapLeft τ H = (mapLeft τ G).rTensor (MatrixCoeff G H) ∘ₗ comul F' G H := by
  refine hom_ext fun X γ v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapLeft_mk,
    comul_mk (Free.chooseBasis R (G.obj X)), comul_mk (Free.chooseBasis R (G.obj X))]
  simp only [map_sum, LinearMap.rTensor_tmul, mapLeft_mk]

/-- **A morphism of the last fibre acts on the right factor of the comultiplication**:
`Δ ∘ θ_* = (id ⊗ θ_*) ∘ Δ`. For the motivic coaction and an endomorphism of the de Rham fibre,
this is the linear part of the rule that derivatives act on the last entry. -/
theorem comul_comp_mapRight (F G : Fibre R C) (θ : Fibre.Hom H H') :
    comul F G H' ∘ₗ mapRight F θ = (mapRight G θ).lTensor (MatrixCoeff F G) ∘ₗ comul F G H := by
  refine hom_ext fun X γ v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapRight_mk,
    comul_mk (Free.chooseBasis R (G.obj X)), comul_mk (Free.chooseBasis R (G.obj X))]
  simp only [map_sum, LinearMap.lTensor_tmul, mapRight_mk]

/-- **The middle fibre is balanced**: a morphism `σ : G ⟶ G'` can be applied on either side of
the tensor product, `(id ⊗ σ^*) ∘ Δ = (σ_* ⊗ id) ∘ Δ`. This is the dinaturality of the
coevaluation once more. -/
theorem lTensor_mapLeft_comp_comul (F H : Fibre R C) (σ : Fibre.Hom G G') :
    (mapLeft σ H).lTensor (MatrixCoeff F G') ∘ₗ comul F G' H =
      (mapRight F σ).rTensor (MatrixCoeff G H) ∘ₗ comul F G H := by
  refine hom_ext fun X γ v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    comul_mk (Free.chooseBasis R (G'.obj X)), comul_mk (Free.chooseBasis R (G.obj X))]
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, mapLeft_mk, mapRight_mk]
  have key := congrArg
    (TensorProduct.map (of F G' X ∘ₗ TensorProduct.mk R (Dual R (F.obj X)) (G'.obj X) γ)
      (of G H X ∘ₗ (TensorProduct.mk R (Dual R (G.obj X)) (H.obj X)).flip v))
    (sum_map_tmul_coord (Free.chooseBasis R (G.obj X)) (Free.chooseBasis R (G'.obj X))
      (σ.app X))
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
    LinearMap.flip_apply, of_tmul] at key
  exact key.symm

/-- **The counit is balanced**: for a morphism `τ : F ⟶ F'`, evaluating after pulling back along
`τ` is the same as evaluating after pushing forward along `τ`. -/
theorem counit_comp_mapLeft (τ : Fibre.Hom F F') :
    counit F ∘ₗ mapLeft τ F = counit F' ∘ₗ mapRight F' τ :=
  hom_ext fun X γ v => by simp

end Commute

end MatrixCoeff

namespace Comparison

variable {F F' G G' : Fibre R C} {K : Type*} [AddCommGroup K] [Module R K]

/-- Transport of a comparison along a morphism of the first fibre:
`⟨γ, v⟩ ↦ ⟨γ ∘ τ X, v⟩`. -/
def precomp (τ : Fibre.Hom F F') (c : Comparison F G K) : Comparison F' G K where
  pairing X := c.pairing X ∘ₗ (τ.app X).dualMap
  pairing_comp f γ v := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.dualMap_apply',
      LinearMap.dualMap_apply', τ.comp_map_comp_app f γ, c.pairing_comp f]

/-- Transport of a comparison along a morphism of the second fibre:
`⟨γ, v⟩ ↦ ⟨γ, θ X v⟩`. -/
def postcomp (c : Comparison F G' K) (θ : Fibre.Hom G G') : Comparison F G K where
  pairing X := (c.pairing X).compl₂ (θ.app X)
  pairing_comp f γ v := by
    rw [LinearMap.compl₂_apply, LinearMap.compl₂_apply, θ.naturality f v, c.pairing_comp f]

@[simp]
theorem precomp_pairing (τ : Fibre.Hom F F') (c : Comparison F G K) (X : C)
    (γ : Dual R (F'.obj X)) (v : G.obj X) :
    (c.precomp τ).pairing X γ v = c.pairing X (γ ∘ₗ τ.app X) v :=
  rfl

@[simp]
theorem postcomp_pairing (c : Comparison F G' K) (θ : Fibre.Hom G G') (X : C)
    (γ : Dual R (F.obj X)) (v : G.obj X) :
    (c.postcomp θ).pairing X γ v = c.pairing X γ (θ.app X v) :=
  rfl

/-- The period map of a comparison transported along a morphism `τ` of the first fibre is the
period map composed with `τ^*`. With `τ` a variation operator on the Betti fibre, the periods of
the transported comparison are the discontinuities of the original periods. -/
theorem per_precomp (τ : Fibre.Hom F F') (c : Comparison F G K) :
    (c.precomp τ).per = c.per ∘ₗ MatrixCoeff.mapLeft τ G :=
  MatrixCoeff.hom_ext fun X γ v => by simp

/-- The period map of a comparison transported along a morphism `θ` of the second fibre is the
period map composed with `θ_*`. -/
theorem per_postcomp (c : Comparison F G' K) (θ : Fibre.Hom G G') :
    (c.postcomp θ).per = c.per ∘ₗ MatrixCoeff.mapRight F θ :=
  MatrixCoeff.hom_ext fun X γ v => by simp

end Comparison

end MotivicCoaction
