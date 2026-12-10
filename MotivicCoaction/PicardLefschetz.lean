/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.FibreHom

/-!
# Discontinuities of Picard–Lefschetz type

When a family of integrals crosses a simple singularity, the cycles of integration vary by the
Picard–Lefschetz formula: there is a vanishing cycle `δ`, and going around the singular locus
changes a cycle `γ` by a multiple of `δ`,

`T γ = γ + ε ⟨γ, δ⟩ δ`,   so the variation is `N γ = (T - 1) γ = ε ⟨γ, δ⟩ δ`,

with `⟨γ, δ⟩` an intersection number and `ε` a sign depending on the dimension. Consequently the
discontinuity of the period `∫_γ ω` across the singularity is `ε ⟨γ, δ⟩ ∫_δ ω`, an integral over
the vanishing cycle. In the physics literature this is the mechanism behind Cutkosky's rules
and the analysis of Landau singularities by Picard–Lefschetz theory.

This file states the algebraic part of that mechanism for formal matrix coefficients. The cycles
of a vertex `X` are the functionals on `F X` (the Betti fibre), and a variation is an
endomorphism `N` of the fibre `F` (`MotivicCoaction.Fibre.Hom`), acting on cycles by
`γ ↦ γ ∘ N X`. It has *Picard–Lefschetz type* with vanishing cycles `δ X` and intersection
functionals `ι X` when

`γ ∘ N X = ι X γ • δ X`   for every cycle `γ`.

Then the discontinuity operator `Disc = MatrixCoeff.mapLeft N` satisfies

`Disc [X, γ, v] = ι X γ • [X, δ X, v]`,

the formal version of "the discontinuity is the intersection number times the integral over the
vanishing cycle", and, since `Δ ∘ Disc = (Disc ⊗ id) ∘ Δ`,

`Δ (Disc [X, γ, v]) = ι X γ • ∑ i, [X, δ X, eᵢ] ⊗ [X, eᵢ*, v]`:

in the coaction of a discontinuity, every first entry is a period over the vanishing cycle. This
is the motivic form of the statement that discontinuities act on the first entry of the
coaction, made precise for a simple singularity.

Nothing here produces a vanishing cycle or computes an intersection number: the Picard–Lefschetz
type of a variation is a hypothesis. On the Kummer diagram the variation around `0` has this
type, with the loop as vanishing cycle (`MotivicCoaction.Kummer.variation`).

## Main definitions

* `MotivicCoaction.Fibre.Hom.IsPicardLefschetz`: the variation has Picard–Lefschetz type.

## Main statements

* `MotivicCoaction.Fibre.Hom.IsPicardLefschetz.mapLeft_mk`: the discontinuity of a generator.
* `MotivicCoaction.Fibre.Hom.IsPicardLefschetz.comul_mapLeft_mk`: the coaction of the
  discontinuity of a generator.
* `MotivicCoaction.Fibre.Hom.IsPicardLefschetz.mapLeft_mk_vanishing`: the discontinuity of the
  period over the vanishing cycle is its self-intersection times itself.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C] {F : Fibre R C}

namespace Fibre.Hom

/-- A variation `N` of the fibre `F` has *Picard–Lefschetz type* with vanishing cycles `δ X` and
intersection functionals `ι X` if `γ ∘ N X = ι X γ • δ X` for every vertex `X` and every cycle
`γ`. For a simple singularity `ι X γ = ε ⟨γ, δ X⟩` is the intersection number with the vanishing
cycle, up to the sign `ε` of the Picard–Lefschetz formula. -/
def IsPicardLefschetz (N : Fibre.Hom F F) (δ : ∀ X : C, Dual R (F.obj X))
    (ι : ∀ X : C, Dual R (F.obj X) →ₗ[R] R) : Prop :=
  ∀ (X : C) (γ : Dual R (F.obj X)), γ ∘ₗ N.app X = ι X γ • δ X

namespace IsPicardLefschetz

variable {N : Fibre.Hom F F} {δ : ∀ X : C, Dual R (F.obj X)}
  {ι : ∀ X : C, Dual R (F.obj X) →ₗ[R] R}

/-- **The discontinuity of a generator is the intersection number times the generator of the
vanishing cycle**: `Disc [X, γ, v] = ι X γ • [X, δ X, v]`. -/
theorem mapLeft_mk (h : IsPicardLefschetz N δ ι) (G : Fibre R C) (X : C)
    (γ : Dual R (F.obj X)) (v : G.obj X) :
    MatrixCoeff.mapLeft N G (MatrixCoeff.mk F G X γ v) =
      ι X γ • MatrixCoeff.mk F G X (δ X) v := by
  rw [MatrixCoeff.mapLeft_mk, h X γ, MatrixCoeff.mk_smul_left]

/-- **The discontinuity of the period over the vanishing cycle** is its self-intersection number
times itself: `Disc [X, δ X, v] = ι X (δ X) • [X, δ X, v]`. -/
theorem mapLeft_mk_vanishing (h : IsPicardLefschetz N δ ι) (G : Fibre R C) (X : C)
    (v : G.obj X) :
    MatrixCoeff.mapLeft N G (MatrixCoeff.mk F G X (δ X) v) =
      ι X (δ X) • MatrixCoeff.mk F G X (δ X) v :=
  h.mapLeft_mk G X (δ X) v

/-- A period over a cycle that does not meet the vanishing cycle has no discontinuity: if
`ι X γ = 0` then `Disc [X, γ, v] = 0`. -/
theorem mapLeft_mk_eq_zero (h : IsPicardLefschetz N δ ι) (G : Fibre R C) (X : C)
    (γ : Dual R (F.obj X)) (hγ : ι X γ = 0) (v : G.obj X) :
    MatrixCoeff.mapLeft N G (MatrixCoeff.mk F G X γ v) = 0 := by
  rw [h.mapLeft_mk G X γ v, hγ, zero_smul]

/-- **The coaction of a discontinuity**: in any basis `(eᵢ)` of the middle fibre at `X`,
`Δ (Disc [X, γ, v]) = ι X γ • ∑ i, [X, δ X, eᵢ] ⊗ [X, eᵢ*, v]`. Every first entry is a period
over the vanishing cycle. -/
theorem comul_mapLeft_mk (h : IsPicardLefschetz N δ ι) (G H : Fibre R C) (X : C)
    {κ : Type*} [Fintype κ] (e : Basis κ R (G.obj X)) (γ : Dual R (F.obj X)) (v : H.obj X) :
    MatrixCoeff.comul F G H (MatrixCoeff.mapLeft N H (MatrixCoeff.mk F H X γ v)) =
      ι X γ • ∑ i, MatrixCoeff.mk F G X (δ X) (e i) ⊗ₜ[R] MatrixCoeff.mk G H X (e.coord i) v := by
  rw [h.mapLeft_mk H X γ v, map_smul, MatrixCoeff.comul_mk e]

/-- The discontinuity commutes with the coaction in the Picard–Lefschetz case as in general:
`Δ ∘ Disc = (Disc ⊗ id) ∘ Δ`. -/
theorem comul_comp_mapLeft (_h : IsPicardLefschetz N δ ι) (G H : Fibre R C) :
    MatrixCoeff.comul F G H ∘ₗ MatrixCoeff.mapLeft N H =
      (MatrixCoeff.mapLeft N G).rTensor (MatrixCoeff G H) ∘ₗ MatrixCoeff.comul F G H :=
  MatrixCoeff.comul_comp_mapLeft N G H

/-- **Iterated discontinuities** of Picard–Lefschetz type multiply by the self-intersection:
`Disc (Disc [X, γ, v]) = ι X γ * ι X (δ X) • [X, δ X, v]`. -/
theorem mapLeft_mapLeft_mk (h : IsPicardLefschetz N δ ι) (G : Fibre R C) (X : C)
    (γ : Dual R (F.obj X)) (v : G.obj X) :
    MatrixCoeff.mapLeft N G (MatrixCoeff.mapLeft N G (MatrixCoeff.mk F G X γ v)) =
      (ι X γ * ι X (δ X)) • MatrixCoeff.mk F G X (δ X) v := by
  rw [h.mapLeft_mk G X γ v, map_smul, h.mapLeft_mk G X (δ X) v, smul_smul]

end IsPicardLefschetz

end Fibre.Hom

end MotivicCoaction
