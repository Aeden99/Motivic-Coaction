/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Period
public import Mathlib.Combinatorics.Quiver.Prefunctor

/-!
# Functoriality of formal matrix coefficients

A prefunctor `Φ : C ⥤q D` between quivers lets one restrict fibres from `D` to `C`. Formal matrix
coefficients then map forward,

`MatrixCoeff.map Φ : MatrixCoeff (F ∘ Φ) (G ∘ Φ) → MatrixCoeff F G`,   `[X, γ, v] ↦ [Φ X, γ, v]`,

and this map commutes with the comultiplication, with the counit and with period maps.

This is the precise form of two informal principles.

* *More morphisms, more relations.* Enlarging the quiver can only identify more generators. An
  identity between formal matrix coefficients proved using some arrows remains true in any
  larger category that contains those arrows.
* *Realization.* If `C` is a category of motives and `Φ` its realization functor to a category
  `D` of Betti–de Rham realizations, the fibre functors of `C` are the restrictions of those of
  `D`, and `MatrixCoeff.map Φ` sends motivic periods to formal periods of realizations,
  compatibly with the coaction and with the period map.

## Main definitions

* `MotivicCoaction.Fibre.comap`: restriction of a fibre along a prefunctor.
* `MotivicCoaction.MatrixCoeff.map`: the induced map on formal matrix coefficients.
* `MotivicCoaction.Comparison.comap`: restriction of a comparison.

## Main statements

* `MotivicCoaction.MatrixCoeff.comul_comp_map`: `map` commutes with the comultiplication.
* `MotivicCoaction.MatrixCoeff.counit_comp_map`: `map` commutes with the counit.
* `MotivicCoaction.Comparison.per_comap`: `map` commutes with period maps.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C] {D : Type*} [Quiver D]

/-- Restriction of a fibre along a prefunctor. -/
abbrev Fibre.comap (Φ : C ⥤q D) (F : Fibre R D) : Fibre R C where
  obj X := F.obj (Φ.obj X)
  map f := F.map (Φ.map f)

namespace MatrixCoeff

variable (Φ : C ⥤q D) (F G H : Fibre R D)

/-- The map on formal matrix coefficients induced by a prefunctor: `[X, γ, v] ↦ [Φ X, γ, v]`. -/
noncomputable def map : MatrixCoeff (F.comap Φ) (G.comap Φ) →ₗ[R] MatrixCoeff F G :=
  lift (fun X => of F G (Φ.obj X)) fun X Y f γ v => by
    simpa only [of_tmul] using mk_comp (Φ.map f) γ v

@[simp]
theorem map_mk (X : C) (γ : Dual R (F.obj (Φ.obj X))) (v : G.obj (Φ.obj X)) :
    map Φ F G (mk (F.comap Φ) (G.comap Φ) X γ v) = mk F G (Φ.obj X) γ v := by
  simp [map, of_tmul]

/-- The map induced by a prefunctor commutes with the comultiplication. In particular it is a
morphism of coalgebras when the two fibres agree, and a morphism of comodules in general. -/
theorem comul_comp_map :
    comul F G H ∘ₗ map Φ F H =
      TensorProduct.map (map Φ F G) (map Φ G H) ∘ₗ
        comul (F.comap Φ) (G.comap Φ) (H.comap Φ) := by
  refine hom_ext fun X γ v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_mk,
    comul_mk (Free.chooseBasis R (G.obj (Φ.obj X))),
    comul_mk (G := G.comap Φ) (Free.chooseBasis R (G.obj (Φ.obj X)))]
  simp only [map_sum, TensorProduct.map_tmul, map_mk]

/-- The map induced by a prefunctor commutes with the counit. -/
theorem counit_comp_map : counit F ∘ₗ map Φ F F = counit (F.comap Φ) := by
  refine hom_ext fun X γ v => ?_
  rw [LinearMap.comp_apply, map_mk, counit_mk, counit_mk]

end MatrixCoeff

namespace Comparison

variable {F G : Fibre R D} {K : Type*} [AddCommGroup K] [Module R K]

/-- Restriction of a comparison along a prefunctor. -/
def comap (Φ : C ⥤q D) (c : Comparison F G K) : Comparison (F.comap Φ) (G.comap Φ) K where
  pairing X := c.pairing (Φ.obj X)
  pairing_comp f γ v := c.pairing_comp (Φ.map f) γ v

/-- The period map of a restricted comparison factors through the map induced by the prefunctor:
periods can be computed after realization. -/
theorem per_comap (Φ : C ⥤q D) (c : Comparison F G K) :
    (c.comap Φ).per = c.per ∘ₗ MatrixCoeff.map Φ F G := by
  refine MatrixCoeff.hom_ext fun X γ v => ?_
  rw [LinearMap.comp_apply, MatrixCoeff.map_mk, per_mk, per_mk]
  rfl

end Comparison

end MotivicCoaction
