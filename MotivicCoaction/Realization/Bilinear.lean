/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Realization.Monoidal

/-!
# Quadratic relations between formal periods

A pairing between two realizations `X` and `X'` is a morphism `φ : X ⊗ X' ⟶ 𝟙`. It consists of
a bilinear form `β` on the Betti modules and a bilinear form `δ` on the de Rham modules, with
values in the base ring, that are compatible with the periods. Poincaré duality gives such
pairings, and so do the intersection pairings between the twisted cohomology of a local system
and of its dual.

The relation of formal periods attached to the arrow `φ` is a quadratic relation. In bases
`(bᵢ)` of `X.B` and `(b'ₖ)` of `X'.B`,

`∑ i k, β (bᵢ ⊗ b'ₖ) • [X, bᵢ*, ω]^𝔪 * [X', b'ₖ*, ω']^𝔪 = δ (ω ⊗ ω')`,

an identity in the ring of formal periods. With period matrices `P i j = [X, bᵢ*, ωⱼ]^𝔪` and
`P' k l = [X', b'ₖ*, ω'ₗ]^𝔪`, and with `β` and `δ` standing for the matrices of the two forms, it
reads

`Pᵀ * β * P' = δ`.

The matrix `β` of the pairing of cohomology classes is the inverse transpose of the intersection
matrix of the dual bases of cycles. So this is the shape of the Riemann bilinear relations, and
for twisted cohomology of the twisted period relations: period matrix, inverse intersection
matrix of cycles, period matrix of the dual local system, intersection matrix of forms. In rank
one it says that the product of the two periods is the product of the intersection number of
the forms and the intersection number of the cycles.

Applying the period map gives the relation between numbers. Applying the same argument to the
de Rham fibre shows that the matrix of formal de Rham periods preserves the form `δ`, which is
the statement that the de Rham side acts on periods through transformations preserving the
intersection pairing of forms.

Nothing here constructs an intersection pairing. The pairing is a hypothesis, and the theorems
say what it implies for formal periods.

## Main statements

* `MotivicCoaction.Realization.algebraMap_eq_pm`: scalars are formal periods of the unit
  realization.
* `MotivicCoaction.Realization.sum_smul_pm_mul_pm`: the quadratic relation between formal
  periods attached to a pairing.
* `MotivicCoaction.Realization.sum_smul_period_mul_period`: the same relation between periods.
* `MotivicCoaction.Realization.sum_smul_pdr_mul_pdr`: formal de Rham periods preserve the
  de Rham form of a pairing.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory TensorProduct

namespace MotivicCoaction

namespace Realization

universe u v

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

/-- A scalar of the algebra of formal periods is the formal period of the unit realization along
the identity functional. -/
theorem algebraMap_eq_pm (r : R) :
    algebraMap R (Periods.{u, v, u} R K) r = pm (tensorUnit R K) LinearMap.id r :=
  MatrixCoeff.algebraMap_eq_mk (F := bettiFibre R K) (G := deRhamFibre R K) r

/-- A scalar of the algebra of formal de Rham periods is the formal de Rham period of the unit
realization along the identity functional. -/
theorem algebraMap_eq_pdr (r : R) :
    algebraMap R (DeRhamPeriods.{u, v, u} R K) r = pdr (tensorUnit R K) LinearMap.id r :=
  MatrixCoeff.algebraMap_eq_mk (F := deRhamFibre R K) (G := deRhamFibre R K) r

/-- The period map is the identity on scalars. -/
@[simp]
theorem per_algebraMap (r : R) :
    per R K (algebraMap R (Periods.{u, v, u} R K) r) = algebraMap R K r :=
  (perAlgHom R K).commutes r

variable {X X' : Realization.{u, v, u} R K} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The quadratic relation between formal periods attached to a pairing.** Let
`φ : X ⊗ X' ⟶ 𝟙` be a pairing of realizations, with Betti form `β` and de Rham form `δ`. In
bases `(bᵢ)` and `(b'ₖ)` of the two Betti modules,

`∑ i k, β (bᵢ ⊗ b'ₖ) • [X, bᵢ*, ω]^𝔪 * [X', b'ₖ*, ω']^𝔪 = δ (ω ⊗ ω')`

in the ring of formal periods. In matrices, `Pᵀ * β * P' = δ`. -/
theorem sum_smul_pm_mul_pm (φ : X.tensor X' ⟶ tensorUnit R K) (b : Basis ι R X.B)
    (b' : Basis κ R X'.B) (ω : X.dR) (ω' : X'.dR) :
    ∑ i, ∑ k, Hom.betti φ (b i ⊗ₜ[R] b' k) • (pm X (b.coord i) ω * pm X' (b'.coord k) ω') =
      algebraMap R (Periods R K) (Hom.deRham φ (ω ⊗ₜ[R] ω')) := by
  have h := MatrixCoeff.sum_smul_mk_coord (F := bettiFibre R K) (G := deRhamFibre R K)
    (X := X.tensor X') (b.tensorProduct b') (LinearMap.id ∘ₗ Hom.betti φ) (ω ⊗ₜ[R] ω')
  rw [Fintype.sum_prod_type] at h
  rw [algebraMap_eq_pm, ← pm_comp φ LinearMap.id (ω ⊗ₜ[R] ω')]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_) h
  rw [pm_mul_pm, coord_tensorProduct, Basis.tensorProduct_apply]
  rfl

/-- **The quadratic relation between periods attached to a pairing**:
`∑ i k, β (bᵢ ⊗ b'ₖ) • (⟨bᵢ*, ω⟩ * ⟨b'ₖ*, ω'⟩) = δ (ω ⊗ ω')`. For the intersection pairings of
twisted cohomology these are the twisted period relations. -/
theorem sum_smul_period_mul_period (φ : X.tensor X' ⟶ tensorUnit R K) (b : Basis ι R X.B)
    (b' : Basis κ R X'.B) (ω : X.dR) (ω' : X'.dR) :
    ∑ i, ∑ k, Hom.betti φ (b i ⊗ₜ[R] b' k) •
        (X.period (b.coord i) ω * X'.period (b'.coord k) ω') =
      algebraMap R K (Hom.deRham φ (ω ⊗ₜ[R] ω')) := by
  have h := congrArg (per R K) (sum_smul_pm_mul_pm φ b b' ω ω')
  simpa only [map_sum, map_smul, per_mul, per_pm, per_algebraMap] using h

/-- **Formal de Rham periods preserve the de Rham form of a pairing.** With `δ` the de Rham form
of a pairing `φ : X ⊗ X' ⟶ 𝟙`, and bases `(dⱼ)` and `(d'ₗ)` of the two de Rham modules,

`∑ j l, δ (dⱼ ⊗ d'ₗ) • [X, dⱼ*, ω]^𝔡𝔯 * [X', d'ₗ*, ω']^𝔡𝔯 = δ (ω ⊗ ω')`. -/
theorem sum_smul_pdr_mul_pdr (φ : X.tensor X' ⟶ tensorUnit R K) (d : Basis ι R X.dR)
    (d' : Basis κ R X'.dR) (ω : X.dR) (ω' : X'.dR) :
    ∑ j, ∑ l, Hom.deRham φ (d j ⊗ₜ[R] d' l) • (pdr X (d.coord j) ω * pdr X' (d'.coord l) ω') =
      algebraMap R (DeRhamPeriods R K) (Hom.deRham φ (ω ⊗ₜ[R] ω')) := by
  have h := MatrixCoeff.sum_smul_mk_coord (F := deRhamFibre R K) (G := deRhamFibre R K)
    (X := X.tensor X') (d.tensorProduct d') (LinearMap.id ∘ₗ Hom.deRham φ) (ω ⊗ₜ[R] ω')
  rw [Fintype.sum_prod_type] at h
  rw [algebraMap_eq_pdr, ← pdr_comp φ LinearMap.id (ω ⊗ₜ[R] ω')]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_) h
  rw [pdr_mul_pdr, coord_tensorProduct, Basis.tensorProduct_apply]
  rfl

end Realization

end MotivicCoaction
