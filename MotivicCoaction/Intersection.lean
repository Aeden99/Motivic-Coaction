/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Period
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The coaction in bases that are not dual to each other

The coaction formula `Δ [X, γ, v] = ∑ i, [X, γ, eᵢ] ⊗ [X, eᵢ*, v]` uses a basis `(eᵢ)` of the
middle module together with its dual basis. In practice the dual basis is not at hand. For
twisted cohomology, for instance, one has a basis `(eᵢ)` of forms and a second family `(hⱼ)`,
of dual forms or of contours, and what one can compute is the matrix of pairings

`C i j = ⟨eᵢ, hⱼ⟩`,

the matrix of intersection numbers. The family `ηⱼ = ⟨-, hⱼ⟩` of functionals is then a basis of
the dual module when `C` is invertible, but it is not the dual basis. This file writes the
coaction with the pair `(eᵢ)`, `(ηⱼ)` and the inverse matrix `D = C⁻¹` between the two factors:

`v = ∑ i j, ηⱼ v * D j i • eᵢ`,
`Δ [X, γ, v] = ∑ i j, D j i • [X, γ, eᵢ] ⊗ [X, ηⱼ, v]`.

This is the form in which the coaction on hypergeometric functions and on Feynman integrals is
written in the physics literature, with `C` the intersection matrix of a basis of master
integrands with a basis of dual integrands or of cycles.

Only the identity `C * D = 1` is used. The index type of the family `η` is the index type of
the basis, so that `C` is a square matrix.

## Main statements

* `MotivicCoaction.MatrixCoeff.coord_eq_sum_smul`: the dual basis in terms of the family `η`,
  `eᵢ* = ∑ j, D j i • ηⱼ`.
* `MotivicCoaction.MatrixCoeff.sum_smul_basis_eq`: the expansion of a vector,
  `v = ∑ i j, (ηⱼ v * D j i) • eᵢ`.
* `MotivicCoaction.MatrixCoeff.comul_mk_of_pairing`: the coaction formula with the inverse of the
  matrix of pairings.
* `MotivicCoaction.MatrixCoeff.comul_mk_of_det`: the same with `D` the inverse matrix, under the
  hypothesis that the determinant of `C` is a unit.
* `MotivicCoaction.Comparison.comp_pairing_of_pairing`: the corresponding formula for the
  periods of a composite comparison, `P_{c ⬝ d} = P_c * C⁻¹ * P_d` with the period matrix of `d`
  computed along the functionals `ηⱼ`.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]

namespace MatrixCoeff

variable {F G H : Fibre R C} {X : C} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The dual basis in terms of a family of functionals.** Let `(eᵢ)` be a basis of a module
and `(ηⱼ)` a family of functionals on it, with matrix of pairings `C i j = ηⱼ eᵢ`. If `D` is a
right inverse of `C`, then `eᵢ* = ∑ j, D j i • ηⱼ`. -/
theorem coord_eq_sum_smul {M : Type*} [AddCommGroup M] [Module R M] (e : Basis ι R M)
    (η : ι → Dual R M) (D : ι → ι → R)
    (hCD : ∀ i k, ∑ j, η j (e i) * D j k = if i = k then 1 else 0) (i : ι) :
    e.coord i = ∑ j, D j i • η j := by
  refine e.ext fun k => ?_
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, LinearMap.sum_apply, ← hCD k i]
  exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- **Expansion of a vector along a basis, with coefficients computed by a family of functionals
that is not the dual basis**: `v = ∑ i j, (ηⱼ v * D j i) • eᵢ`, where `D` is a right inverse of
the matrix of pairings `C i j = ηⱼ eᵢ`. For twisted cohomology this is the expansion of a form
in a basis by means of intersection numbers. -/
theorem sum_smul_basis_eq {M : Type*} [AddCommGroup M] [Module R M] (e : Basis ι R M)
    (η : ι → Dual R M) (D : ι → ι → R)
    (hCD : ∀ i k, ∑ j, η j (e i) * D j k = if i = k then 1 else 0) (v : M) :
    ∑ i, ∑ j, (η j v * D j i) • e i = v := by
  conv_rhs => rw [← e.sum_repr v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h := LinearMap.congr_fun (coord_eq_sum_smul e η D hCD i) v
  rw [Basis.coord_apply, LinearMap.sum_apply] at h
  rw [h]
  exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- **The coaction in bases that are not dual to each other.** Let `(eᵢ)` be a basis of the
middle module `G X` and `(ηⱼ)` a family of functionals on it with matrix of pairings
`C i j = ηⱼ eᵢ`, and let `D` be a right inverse of `C`. Then

`Δ [X, γ, v] = ∑ i j, D j i • [X, γ, eᵢ] ⊗ [X, ηⱼ, v]`.

When `ηⱼ = ⟨-, hⱼ⟩` for a family `(hⱼ)` paired with the `eᵢ` by an intersection pairing, `C` is
the intersection matrix and this is the coaction formula with its inverse between the two
factors. -/
theorem comul_mk_of_pairing (e : Basis ι R (G.obj X)) (η : ι → Dual R (G.obj X))
    (D : ι → ι → R) (hCD : ∀ i k, ∑ j, η j (e i) * D j k = if i = k then 1 else 0)
    (γ : Dual R (F.obj X)) (v : H.obj X) :
    comul F G H (mk F H X γ v) =
      ∑ i, ∑ j, D j i • (mk F G X γ (e i) ⊗ₜ[R] mk G H X (η j) v) := by
  rw [comul_mk e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord_eq_sum_smul e η D hCD i, mk_sum_left, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mk_smul_left, TensorProduct.tmul_smul]

/-- The coaction in bases that are not dual to each other, with the inverse matrix: if the
determinant of the matrix of pairings `C i j = ηⱼ eᵢ` is a unit, then
`Δ [X, γ, v] = ∑ i j, C⁻¹ j i • [X, γ, eᵢ] ⊗ [X, ηⱼ, v]`. -/
theorem comul_mk_of_det (e : Basis ι R (G.obj X)) (η : ι → Dual R (G.obj X))
    (hC : IsUnit (Matrix.of fun i j => η j (e i)).det) (γ : Dual R (F.obj X)) (v : H.obj X) :
    comul F G H (mk F H X γ v) =
      ∑ i, ∑ j, (Matrix.of fun i j => η j (e i))⁻¹ j i •
        (mk F G X γ (e i) ⊗ₜ[R] mk G H X (η j) v) := by
  refine comul_mk_of_pairing e η _ (fun i k => ?_) γ v
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv (Matrix.of fun i j => η j (e i)) hC) i) k
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

end MatrixCoeff

namespace Comparison

variable {F G H : Fibre R C} {K : Type*} [CommRing K] [Algebra R K] {X : C} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- **Periods of a composite comparison in bases that are not dual to each other.** With a
basis `(eᵢ)` of the middle module, a family `(ηⱼ)` of functionals on it and a right inverse `D`
of the matrix of pairings `C i j = ηⱼ eᵢ`,

`⟨γ, v⟩ = ∑ i j, D j i * (⟨γ, eᵢ⟩ * ⟨ηⱼ, v⟩)`.

In matrices this reads `P_{c ⬝ d} = P_c * C⁻¹ * P_d`, where the rows of `P_d` are computed along
the functionals `ηⱼ`. -/
theorem comp_pairing_of_pairing (c : Comparison F G K) (d : Comparison G H K)
    (e : Basis ι R (G.obj X)) (η : ι → Dual R (G.obj X)) (D : ι → ι → R)
    (hCD : ∀ i k, ∑ j, η j (e i) * D j k = if i = k then 1 else 0)
    (γ : Dual R (F.obj X)) (v : H.obj X) :
    (c.comp d).pairing X γ v =
      ∑ i, ∑ j, algebraMap R K (D j i) * (c.pairing X γ (e i) * d.pairing X (η j) v) := by
  rw [comp_pairing c d e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MatrixCoeff.coord_eq_sum_smul e η D hCD i, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, Algebra.smul_def, mul_left_comm]

end Comparison

end MotivicCoaction
