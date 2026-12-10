/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.MatrixCoeff
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# Comparisons and the period map

A formal matrix coefficient `[X, γ, v]` becomes a number once the two fibres are compared. A
*comparison* between fibres `F` and `G` with values in an `R`-module `K` is a family of pairings

`(F X)* × G X → K`,   `(γ, v) ↦ ⟨γ, v⟩ = "∫_γ v"`,

compatible with arrows: `⟨γ ∘ F f, v⟩ = ⟨γ, G f v⟩`. For `F = ω_B`, `G = ω_dR`, `R = ℚ` and
`K = ℂ` this is the datum of the comparison map `ω_dR ⊗ ℂ → ω_B ⊗ ℂ`, read as the pairing between
cycles and forms. No non-degeneracy is assumed; a comparison *isomorphism* is the case where each
pairing is perfect after extending scalars to `K`.

The compatibility with arrows is exactly what is needed for the **period map**

`per : MatrixCoeff F G → K`,   `[X, γ, v] ↦ ⟨γ, v⟩`

to be well defined, and every linear functional on `MatrixCoeff F G` arises in this way from
exactly one comparison (`Comparison.perEquiv`): formal matrix coefficients are the universal
recipient of a comparison.

When `K` is a commutative `R`-algebra, a comparison `F ~ G` and a comparison `G ~ H` compose, by
contracting over the middle fibre. The main statement of this file is that the comultiplication
of formal matrix coefficients is dual to this composition:

`per (c.comp d) = m ∘ (per c ⊗ per d) ∘ Δ`.

On generators this is multiplication of period matrices (`Comparison.comp_pairing`). Taking `d`
to be an endomorphism of the de Rham fibre, it says that the coaction `Δ : 𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯`
records how all periods move when the comparison is twisted by a point of the de Rham side.

## Main definitions

* `MotivicCoaction.Comparison`: a compatible family of pairings.
* `MotivicCoaction.Comparison.per`: the period map.
* `MotivicCoaction.Comparison.perEquiv`: comparisons are the same as linear functionals on formal
  matrix coefficients.
* `MotivicCoaction.Comparison.refl`, `MotivicCoaction.Comparison.comp`: the evaluation comparison
  and the composition of comparisons.

## Main statements

* `MotivicCoaction.Comparison.per_mk`: `per [X, γ, v] = ⟨γ, v⟩`.
* `MotivicCoaction.Comparison.per_comp`: the period map of a composite is the convolution of the
  period maps along the comultiplication.
* `MotivicCoaction.Comparison.comp_pairing`: periods of a composite are products of periods,
  summed over a basis of the middle module.
* `MotivicCoaction.Comparison.refl_comp`, `MotivicCoaction.Comparison.comp_refl`,
  `MotivicCoaction.Comparison.comp_assoc`: composition is unital and associative.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]

/-- A comparison between two fibres with values in `K`: a pairing `(F X)* × G X → K` for every
vertex, compatible with the arrows of the quiver. -/
structure Comparison (F G : Fibre R C) (K : Type*) [AddCommGroup K] [Module R K] where
  /-- The pairing `(γ, v) ↦ ⟨γ, v⟩` at a vertex: the period of the form `v` along the cycle
  `γ`. -/
  pairing : ∀ X : C, Dual R (F.obj X) →ₗ[R] G.obj X →ₗ[R] K
  /-- Compatibility with arrows: `⟨γ ∘ F f, v⟩ = ⟨γ, G f v⟩`. -/
  pairing_comp : ∀ {X Y : C} (f : X ⟶ Y) (γ : Dual R (F.obj Y)) (v : G.obj X),
    pairing X (γ ∘ₗ F.map f) v = pairing Y γ (G.map f v)

namespace Comparison

open MatrixCoeff

section Per

variable {F G : Fibre R C} {K : Type*} [AddCommGroup K] [Module R K]

@[ext]
theorem ext {c d : Comparison F G K}
    (h : ∀ (X : C) (γ : Dual R (F.obj X)) (v : G.obj X), c.pairing X γ v = d.pairing X γ v) :
    c = d := by
  obtain ⟨p, _⟩ := c
  obtain ⟨q, _⟩ := d
  have : p = q := funext fun X => LinearMap.ext₂ (h X)
  subst this
  rfl

/-- **The period map** attached to a comparison: the linear map `MatrixCoeff F G → K` sending the
generator `[X, γ, v]` to the pairing `⟨γ, v⟩`. -/
noncomputable def per (c : Comparison F G K) : MatrixCoeff F G →ₗ[R] K :=
  lift (fun X => TensorProduct.lift (c.pairing X)) fun X Y f γ v => by
    simpa using c.pairing_comp f γ v

@[simp]
theorem per_mk (c : Comparison F G K) (X : C) (γ : Dual R (F.obj X)) (v : G.obj X) :
    c.per (MatrixCoeff.mk F G X γ v) = c.pairing X γ v := by
  simp [per]

/-- The comparison whose period map is a given linear functional on formal matrix coefficients:
`⟨γ, v⟩ = φ [X, γ, v]`. -/
noncomputable def ofLinear (φ : MatrixCoeff F G →ₗ[R] K) : Comparison F G K where
  pairing X := TensorProduct.curry (φ ∘ₗ of F G X)
  pairing_comp f γ v := by
    simp only [TensorProduct.curry_apply, LinearMap.comp_apply, of_tmul, mk_comp f γ v]

@[simp]
theorem ofLinear_pairing (φ : MatrixCoeff F G →ₗ[R] K) (X : C) (γ : Dual R (F.obj X))
    (v : G.obj X) : (ofLinear φ).pairing X γ v = φ (MatrixCoeff.mk F G X γ v) :=
  rfl

@[simp]
theorem per_ofLinear (φ : MatrixCoeff F G →ₗ[R] K) : (ofLinear φ).per = φ :=
  hom_ext fun X γ v => by simp

@[simp]
theorem ofLinear_per (c : Comparison F G K) : ofLinear c.per = c := by
  ext X γ v
  simp

/-- **Formal matrix coefficients are the universal recipient of a comparison**: a comparison with
values in `K` is the same thing as a linear functional `MatrixCoeff F G → K`, namely its period
map. This is the linear shadow of the statement that the ring of motivic periods is the ring of
functions on the scheme of isomorphisms between the de Rham and Betti fibre functors. -/
noncomputable def perEquiv : Comparison F G K ≃ (MatrixCoeff F G →ₗ[R] K) where
  toFun := per
  invFun := ofLinear
  left_inv := ofLinear_per
  right_inv := per_ofLinear

end Per

section Comp

variable {F G H L : Fibre R C} {K : Type*} [CommRing K] [Algebra R K]

variable (F K) in
/-- The evaluation comparison of a fibre with itself: `⟨γ, v⟩ = γ v`, viewed in `K`. Its period
map is the counit. -/
noncomputable def refl : Comparison F F K :=
  ofLinear (Algebra.linearMap R K ∘ₗ counit F)

@[simp]
theorem refl_pairing (X : C) (γ : Dual R (F.obj X)) (v : F.obj X) :
    (refl F K).pairing X γ v = algebraMap R K (γ v) := by
  simp [refl]

theorem per_refl : (refl F K).per = Algebra.linearMap R K ∘ₗ counit F :=
  per_ofLinear _

/-- The composite of a comparison `F ~ G` with a comparison `G ~ H`: split a matrix coefficient
through `G` with the comultiplication, take the two periods, and multiply them in `K`. -/
noncomputable def comp (c : Comparison F G K) (d : Comparison G H K) : Comparison F H K :=
  ofLinear (LinearMap.mul' R K ∘ₗ TensorProduct.map c.per d.per ∘ₗ comul F G H)

/-- **The comultiplication is dual to composition of comparisons**: the period map of a composite
is the convolution of the two period maps along `Δ`. With `F = ω_B` and `G = H = ω_dR`, this is the
sense in which the motivic coaction describes the action of the de Rham side on periods. -/
theorem per_comp (c : Comparison F G K) (d : Comparison G H K) :
    (c.comp d).per = LinearMap.mul' R K ∘ₗ TensorProduct.map c.per d.per ∘ₗ comul F G H :=
  per_ofLinear _

/-- **Periods of a composite comparison are products of periods**: in any finite basis `(bᵢ)` of
the middle module, `⟨γ, v⟩ = ∑ i, ⟨γ, bᵢ⟩ * ⟨bᵢ*, v⟩`. In terms of period matrices this is matrix
multiplication. -/
theorem comp_pairing (c : Comparison F G K) (d : Comparison G H K) {X : C} {ι : Type*}
    [Fintype ι] (b : Basis ι R (G.obj X)) (γ : Dual R (F.obj X)) (v : H.obj X) :
    (c.comp d).pairing X γ v = ∑ i, c.pairing X γ (b i) * d.pairing X (b.coord i) v := by
  simp [comp, comul_mk b, map_sum]

/-- Composing with the evaluation comparison on the left does nothing. -/
@[simp]
theorem refl_comp (d : Comparison F G K) : (refl F K).comp d = d := by
  ext X γ v
  rw [comp_pairing _ _ (Free.chooseBasis R (F.obj X))]
  conv_rhs => rw [← (Free.chooseBasis R (F.obj X)).sum_dual_apply_smul_coord γ]
  simp only [refl_pairing, ← Algebra.smul_def, LinearMap.map_sum₂, LinearMap.map_smul₂]

/-- Composing with the evaluation comparison on the right does nothing. -/
@[simp]
theorem comp_refl (c : Comparison F G K) : c.comp (refl G K) = c := by
  ext X γ v
  rw [comp_pairing _ _ (Free.chooseBasis R (G.obj X))]
  conv_rhs => rw [← (Free.chooseBasis R (G.obj X)).sum_repr v]
  simp only [refl_pairing, Basis.coord_apply, mul_comm (c.pairing X γ _), ← Algebra.smul_def,
    map_sum, map_smul]

/-- Composition of comparisons is associative. This is the coassociativity of the
comultiplication, seen on period maps. -/
theorem comp_assoc (c : Comparison F G K) (d : Comparison G H K) (e : Comparison H L K) :
    (c.comp d).comp e = c.comp (d.comp e) := by
  ext X γ v
  rw [comp_pairing _ _ (Free.chooseBasis R (H.obj X)),
    comp_pairing _ _ (Free.chooseBasis R (G.obj X))]
  simp only [comp_pairing c d (Free.chooseBasis R (G.obj X)),
    comp_pairing d e (Free.chooseBasis R (H.obj X)), Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end Comp

end Comparison

end MotivicCoaction
