/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Tensor.Antipode

/-!
# Monoidal comparisons on a diagram with duals are invertible

Let `C` be a tensor quiver with duals and let `F`, `G` be fibres on `C` with tensor structures and
duals (`MotivicCoaction.Tensor.Dual`). A comparison `c` between `F` and `G` with values in a
commutative `R`-algebra `K` is a compatible family of pairings `⟨γ, v⟩_c` between functionals `γ`
on `F X` and vectors `v` of `G X`. This file proves that every monoidal comparison is invertible.
The inverse is the comparison `c.inv` between `G` and `F` whose period map is

`per c.inv = per c ∘ S`,   `S = antipode G F : MatrixCoeff G F → MatrixCoeff F G`,

so that on generators `⟨θ, w⟩_{c.inv} = ⟨(ξ ↦ δ_F ξ w), δ_G⁻¹ θ⟩_c`, a period of `c` at the dual
vertex `X^∨`. The main statements are

`c.comp c.inv = refl F K`,   `c.inv.comp c = refl G K`,

and the fact that `c.inv` is again monoidal. In bases they say that at every vertex the period
matrix of `c.inv` is the inverse of the period matrix of `c`.

This is the linear algebra behind the fact that a morphism of fibre functors on a rigid tensor
category is an isomorphism (P. Deligne and J. S. Milne, *Tannakian categories*,
Proposition 1.13). For `F = ω_B` and `G = ω_dR` it says that a monoidal comparison between Betti
and de Rham cohomology can be inverted with the duals of the diagram alone. The inverse is built
from the antipode, so it exists with values in any commutative algebra and no determinant has to
be inverted. For realizations with invertible period matrix an inverse comparison is constructed
directly in `MotivicCoaction.Perfect.Basic`.

## Why `c.inv` is an inverse

By `Comparison.per_comp` the period map of `c.comp c.inv` is `m ∘ (per c ⊗ (per c ∘ S)) ∘ Δ`, where
`Δ = comul F G F` and `m` is the multiplication of `K`. The period map of a monoidal comparison is
a homomorphism of algebras, so `m ∘ (per c ⊗ per c) = per c ∘ m` and the period map is
`per c ∘ m ∘ (id ⊗ S) ∘ Δ`. The second identity of `MotivicCoaction.Tensor.Antipode` says that
`m ∘ (id ⊗ S) ∘ Δ = η ∘ ε`, and `per c ∘ η = η`. So the period map of `c.comp c.inv` is `η ∘ ε`,
which is the period map of `refl F K`, and a comparison is determined by its period map. The
identity `c.inv.comp c = refl G K` follows in the same way from the first identity.

Comparisons under `Comparison.comp` behave like the arrows of a groupoid, so the usual
consequences follow: an inverse on either side is `c.inv`, the inverse of `refl F K` is
`refl F K`, and the inverse of a composite is the composite of the inverses in the opposite order.

## Why `c.inv` is monoidal

The antipode is not shown here to preserve products: a quiver with duals provides no arrow
between `(X ⊗ Y)^∨` and `X^∨ ⊗ Y^∨`. The argument uses uniqueness of inverses instead. Let `P_X`
and `Q_X` be the period matrices of `c` and of `c.inv` at `X` in some bases. They are inverse to
each other, and `P_{X ⊗ Y} = P_X ⊗ P_Y` because `c` is monoidal, so

`Q_{X ⊗ Y} = Q_{X ⊗ Y} P_{X ⊗ Y} (Q_X ⊗ Q_Y) = Q_X ⊗ Q_Y`.

The unit is preserved because the antipode preserves the unit. A consequence is `c.inv.inv = c`,
which needs no double duals: `c` is a left inverse of the monoidal comparison `c.inv`, hence its
inverse.

## Main definitions

* `MotivicCoaction.Comparison.inv`: the inverse comparison, with period map `per c ∘ S`.
* `MotivicCoaction.Comparison.invEquiv`: inversion, as a bijection between the monoidal
  comparisons from `F` to `G` and those from `G` to `F`.

## Main statements

* `MotivicCoaction.Comparison.inv_pairing`: the pairing of `c.inv` on generators.
* `MotivicCoaction.Comparison.comp_inv_cancel`, `MotivicCoaction.Comparison.inv_comp_cancel`:
  every monoidal comparison is invertible, with inverse `c.inv`.
* `MotivicCoaction.Comparison.sum_pairing_mul_inv_pairing`,
  `MotivicCoaction.Comparison.sum_inv_pairing_mul_pairing`: the same two identities in bases.
* `MotivicCoaction.Comparison.eq_inv_of_comp_eq_refl_right`,
  `MotivicCoaction.Comparison.eq_inv_of_comp_eq_refl_left`: uniqueness of the inverse.
* `MotivicCoaction.Comparison.isMonoidal_inv`: the inverse of a monoidal comparison is monoidal,
  by `MotivicCoaction.Comparison.inv_pairing_tensor`.
* `MotivicCoaction.Comparison.inv_inv`, `MotivicCoaction.Comparison.inv_refl`,
  `MotivicCoaction.Comparison.comp_inv_rev`.

## Implementation notes

The definition of `c.inv` makes sense for any comparison with values in any `R`-module, so it is
stated in that generality. The identities need `c` to be monoidal and `K` to be a commutative
`R`-algebra.

In the prose of this file `X^∨` stands for `DualQuiver.dualObj X`, the functional `ξ ↦ δ_F ξ w`
is `Fibre.Dual.δFlip F X w`, and `θ ⊠ θ'` is the functional `x ⊗ y ↦ θ x * θ' y`.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

open TensorQuiver DualQuiver

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]

namespace Comparison

open MatrixCoeff Fibre.Tensor Fibre.Dual

section PerMul

variable [TensorQuiver C] {F G : Fibre R C} [F.Tensor] [G.Tensor] {K : Type*} [Ring K]
  [Algebra R K]

/-- The period map of a monoidal comparison turns the multiplication of formal matrix coefficients
into the multiplication of `K`: `m_K ∘ (per c ⊗ per c) = per c ∘ m`. -/
theorem mul'_comp_map_per (c : Comparison F G K) [c.IsMonoidal] :
    LinearMap.mul' R K ∘ₗ TensorProduct.map c.per c.per =
      c.per ∘ₗ LinearMap.mul' R (MatrixCoeff F G) :=
  TensorProduct.ext' fun a b => by simp

/-- `Comparison.mul'_comp_map_per` applied to an element of the tensor square. -/
theorem mul'_map_per (c : Comparison F G K) [c.IsMonoidal]
    (t : MatrixCoeff F G ⊗[R] MatrixCoeff F G) :
    LinearMap.mul' R K (TensorProduct.map c.per c.per t) =
      c.per (LinearMap.mul' R (MatrixCoeff F G) t) :=
  congr($(mul'_comp_map_per c) t)

end PerMul

section Inverse

variable [TensorQuiver C] [DualQuiver C] {F G : Fibre R C} [F.Tensor] [G.Tensor] [F.Dual]
  [G.Dual]

section Linear

variable {K : Type*} [AddCommGroup K] [Module R K]

/-- The comparison between `G` and `F` whose period map is the period map of `c` composed with
the antipode `S : MatrixCoeff G F → MatrixCoeff F G`. On generators it is
`⟨θ, w⟩ = ⟨(ξ ↦ δ_F ξ w), δ_G⁻¹ θ⟩_c` at the dual vertex, see `Comparison.inv_pairing`. When `c`
is monoidal and `K` is a commutative algebra it is the inverse of `c`, see
`Comparison.comp_inv_cancel` and `Comparison.inv_comp_cancel`. -/
noncomputable def inv (c : Comparison F G K) : Comparison G F K :=
  ofLinear (c.per ∘ₗ antipode G F)

/-- The period map of `c.inv` is the period map of `c` composed with the antipode. -/
theorem per_inv (c : Comparison F G K) : c.inv.per = c.per ∘ₗ antipode G F :=
  per_ofLinear _

/-- **The pairing of the inverse comparison**: the period of `w` along `θ` for `c.inv` is the
period of `δ_G⁻¹ θ` along the functional `ξ ↦ δ_F ξ w` for `c`, at the dual vertex `X^∨`. -/
@[simp]
theorem inv_pairing (c : Comparison F G K) (X : C) (θ : Dual R (G.obj X)) (w : F.obj X) :
    c.inv.pairing X θ w = c.pairing (dualObj X) (δFlip F X w) ((δ G X).symm θ) := by
  rw [inv, ofLinear_pairing, LinearMap.comp_apply, antipode_mk, per_mk]

end Linear

section CommRing

variable {K : Type*} [CommRing K] [Algebra R K]

/-- **A monoidal comparison followed by its inverse is the evaluation comparison**:
`c.comp c.inv = refl F K`. The period map of the left side is `per c ∘ m ∘ (id ⊗ S) ∘ Δ`, which is
`per c ∘ η ∘ ε = η ∘ ε` by the second antipode identity. -/
theorem comp_inv_cancel (c : Comparison F G K) [c.IsMonoidal] : c.comp c.inv = refl F K :=
  perEquiv.injective <| LinearMap.ext fun a => by
    change (c.comp c.inv).per a = (refl F K).per a
    rw [per_comp, per_refl, per_inv]
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.map_lTensor, mul'_map_per, mul_antipode_lTensor_comul_apply, per_algebraMap,
      Algebra.linearMap_apply]

/-- **The inverse of a monoidal comparison followed by the comparison is the evaluation
comparison**: `c.inv.comp c = refl G K`. This follows from the first antipode identity. -/
theorem inv_comp_cancel (c : Comparison F G K) [c.IsMonoidal] : c.inv.comp c = refl G K :=
  perEquiv.injective <| LinearMap.ext fun a => by
    change (c.inv.comp c).per a = (refl G K).per a
    rw [per_comp, per_refl, per_inv]
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.map_rTensor, mul'_map_per, mul_antipode_rTensor_comul_apply, per_algebraMap,
      Algebra.linearMap_apply]

/-- **The period matrix of the inverse is a right inverse**: in any finite basis `(eᵢ)` of `G X`,
`∑ i, ⟨γ, eᵢ⟩_c * ⟨eᵢ*, w⟩_{c.inv} = γ w`. -/
theorem sum_pairing_mul_inv_pairing (c : Comparison F G K) [c.IsMonoidal] {X : C} {ι : Type*}
    [Fintype ι] (e : Basis ι R (G.obj X)) (γ : Dual R (F.obj X)) (w : F.obj X) :
    ∑ i, c.pairing X γ (e i) * c.inv.pairing X (e.coord i) w = algebraMap R K (γ w) := by
  rw [← comp_pairing c c.inv e γ w, comp_inv_cancel, refl_pairing]

/-- **The period matrix of the inverse is a left inverse**: in any finite basis `(bₖ)` of `F X`,
`∑ k, ⟨θ, bₖ⟩_{c.inv} * ⟨bₖ*, v⟩_c = θ v`. -/
theorem sum_inv_pairing_mul_pairing (c : Comparison F G K) [c.IsMonoidal] {X : C} {ι : Type*}
    [Fintype ι] (b : Basis ι R (F.obj X)) (θ : Dual R (G.obj X)) (v : G.obj X) :
    ∑ k, c.inv.pairing X θ (b k) * c.pairing X (b.coord k) v = algebraMap R K (θ v) := by
  rw [← comp_pairing c.inv c b θ v, inv_comp_cancel, refl_pairing]

/-- **Uniqueness of the inverse**: a comparison `d` with `c.comp d = refl F K` is `c.inv`. -/
theorem eq_inv_of_comp_eq_refl_right (c : Comparison F G K) [c.IsMonoidal]
    {d : Comparison G F K} (h : c.comp d = refl F K) : d = c.inv :=
  calc d = (c.inv.comp c).comp d := by rw [inv_comp_cancel, refl_comp]
    _ = c.inv := by rw [comp_assoc, h, comp_refl]

/-- **Uniqueness of the inverse**: a comparison `d` with `d.comp c = refl G K` is `c.inv`. -/
theorem eq_inv_of_comp_eq_refl_left (c : Comparison F G K) [c.IsMonoidal]
    {d : Comparison G F K} (h : d.comp c = refl G K) : d = c.inv :=
  calc d = d.comp (c.comp c.inv) := by rw [comp_inv_cancel, comp_refl]
    _ = c.inv := by rw [← comp_assoc, h, refl_comp]

/-- The inverse of the evaluation comparison is the evaluation comparison. -/
@[simp]
theorem inv_refl : (refl F K).inv = refl F K :=
  (eq_inv_of_comp_eq_refl_right (refl F K) (refl_comp (refl F K))).symm

/-- **The inverse of a composite** of monoidal comparisons is the composite of the inverses in
the opposite order. -/
theorem comp_inv_rev {H : Fibre R C} [H.Tensor] [H.Dual] (c : Comparison F G K)
    (d : Comparison G H K) [c.IsMonoidal] [d.IsMonoidal] : (c.comp d).inv = d.inv.comp c.inv :=
  (eq_inv_of_comp_eq_refl_right (c.comp d) <| by
    rw [comp_assoc, ← comp_assoc d, comp_inv_cancel d, refl_comp, comp_inv_cancel c]).symm

/-- **The inverse of a monoidal comparison is compatible with products of periods**:
`⟨(θ ⊠ θ') ∘ μ_G⁻¹, μ_F (w ⊗ w')⟩_{c.inv} = ⟨θ, w⟩_{c.inv} * ⟨θ', w'⟩_{c.inv}`. In bases, the
period matrix `Q` of `c.inv` at a vertex is the inverse of the period matrix `P` of `c`, and
`P_{X ⊗ Y} = P_X ⊗ P_Y` because `c` is monoidal. Uniqueness of inverses gives
`Q_{X ⊗ Y} = (Q_{X ⊗ Y} P_{X ⊗ Y}) (Q_X ⊗ Q_Y) = Q_X ⊗ Q_Y`, and the proof is this computation
written with finite sums. -/
theorem inv_pairing_tensor (c : Comparison F G K) [c.IsMonoidal] (X Y : C)
    (θ : Dual R (G.obj X)) (w : F.obj X) (θ' : Dual R (G.obj Y)) (w' : F.obj Y) :
    c.inv.pairing (tensorObj X Y)
        (TensorProduct.dualDistrib R _ _ (θ ⊗ₜ[R] θ') ∘ₗ (μ G X Y).symm.toLinearMap)
        (μ F X Y (w ⊗ₜ[R] w')) =
      c.inv.pairing X θ w * c.inv.pairing Y θ' w' := by
  have f := Free.chooseBasis R (F.obj X)
  have f' := Free.chooseBasis R (F.obj Y)
  have e := Free.chooseBasis R (G.obj X)
  have e' := Free.chooseBasis R (G.obj Y)
  generalize hΘ : TensorProduct.dualDistrib R (G.obj X) (G.obj Y) (θ ⊗ₜ[R] θ') ∘ₗ
    (μ G X Y).symm.toLinearMap = Θ
  have hΘ' (x : G.obj X) (y : G.obj Y) : Θ (μ G X Y (x ⊗ₜ[R] y)) = θ x * θ' y := by
    rw [← hΘ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      TensorProduct.dualDistrib_apply]
  -- The vector `μ (w ⊗ w')` in the basis `μ (fₖ ⊗ f'ₗ)` of `F (X ⊗ Y)`.
  have hw : c.inv.pairing (tensorObj X Y) Θ (μ F X Y (w ⊗ₜ[R] w')) =
      ∑ kl, c.inv.pairing (tensorObj X Y) Θ (tensorBasis F f f' kl) *
        algebraMap R K ((tensorBasis F f f').coord kl (μ F X Y (w ⊗ₜ[R] w'))) := by
    conv_lhs => rw [← (tensorBasis F f f').sum_repr (μ F X Y (w ⊗ₜ[R] w'))]
    simp only [map_sum, map_smul, Algebra.smul_def, Basis.coord_apply]
    exact Finset.sum_congr rfl fun kl _ => mul_comm _ _
  -- Its coordinates are the entries of `P_{X ⊗ Y} (Q_X ⊗ Q_Y)` applied to `w ⊗ w'`.
  have hA (kl) : algebraMap R K ((tensorBasis F f f').coord kl (μ F X Y (w ⊗ₜ[R] w'))) =
      ∑ ij, c.pairing (tensorObj X Y) ((tensorBasis F f f').coord kl) (tensorBasis G e e' ij) *
        (c.inv.pairing X (e.coord ij.1) w * c.inv.pairing Y (e'.coord ij.2) w') := by
    obtain ⟨k, l⟩ := kl
    rw [Fintype.sum_prod_type, tensorBasis_coord]
    simp only [tensorBasis_apply, IsMonoidal.pairing_tensor c, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, TensorProduct.dualDistrib_apply, map_mul]
    rw [← sum_pairing_mul_inv_pairing c e, ← sum_pairing_mul_inv_pairing c e',
      Fintype.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- The functionals `θ` and `θ'` in the dual bases.
  have hθ : c.inv.pairing X θ w =
      ∑ i, algebraMap R K (θ (e i)) * c.inv.pairing X (e.coord i) w := by
    conv_lhs => rw [← e.sum_dual_apply_smul_coord θ]
    simp only [LinearMap.map_sum₂, LinearMap.map_smul₂, Algebra.smul_def]
  have hθ' : c.inv.pairing Y θ' w' =
      ∑ j, algebraMap R K (θ' (e' j)) * c.inv.pairing Y (e'.coord j) w' := by
    conv_lhs => rw [← e'.sum_dual_apply_smul_coord θ']
    simp only [LinearMap.map_sum₂, LinearMap.map_smul₂, Algebra.smul_def]
  calc c.inv.pairing (tensorObj X Y) Θ (μ F X Y (w ⊗ₜ[R] w'))
      = ∑ kl, ∑ ij, c.inv.pairing (tensorObj X Y) Θ (tensorBasis F f f' kl) *
          (c.pairing (tensorObj X Y) ((tensorBasis F f f').coord kl) (tensorBasis G e e' ij) *
            (c.inv.pairing X (e.coord ij.1) w * c.inv.pairing Y (e'.coord ij.2) w')) := by
        rw [hw]
        simp only [hA, Finset.mul_sum]
    _ = ∑ ij, algebraMap R K (Θ (tensorBasis G e e' ij)) *
          (c.inv.pairing X (e.coord ij.1) w * c.inv.pairing Y (e'.coord ij.2) w') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [← sum_inv_pairing_mul_pairing c (tensorBasis F f f'), Finset.sum_mul]
        exact Finset.sum_congr rfl fun kl _ => (mul_assoc _ _ _).symm
    _ = c.inv.pairing X θ w * c.inv.pairing Y θ' w' := by
        rw [hθ, hθ', Fintype.sum_mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp only
        rw [tensorBasis_apply, hΘ', map_mul]
        ring

/-- **The inverse of a monoidal comparison is monoidal.** The unit is preserved because the
antipode is, and products are preserved by `Comparison.inv_pairing_tensor`. The antipode itself
is not shown to be multiplicative: a quiver with duals has no arrow relating `(X ⊗ Y)^∨` to
`X^∨ ⊗ Y^∨`. -/
instance isMonoidal_inv (c : Comparison F G K) [c.IsMonoidal] : c.inv.IsMonoidal where
  pairing_tensor := inv_pairing_tensor c
  pairing_unit := by
    rw [← per_mk c.inv, ← one_def, per_inv, LinearMap.comp_apply, antipode_one, per_one]

/-- **The inverse of the inverse** of a monoidal comparison is the comparison itself. No double
duals are needed: `c` is a left inverse of the monoidal comparison `c.inv`, and inverses are
unique. -/
@[simp]
theorem inv_inv (c : Comparison F G K) [c.IsMonoidal] : c.inv.inv = c :=
  (eq_inv_of_comp_eq_refl_left c.inv (comp_inv_cancel c)).symm

/-- **Inversion of monoidal comparisons** as a bijection between the monoidal comparisons from `F`
to `G` and those from `G` to `F`, with values in `K`. -/
noncomputable def invEquiv :
    {c : Comparison F G K // c.IsMonoidal} ≃ {d : Comparison G F K // d.IsMonoidal} where
  toFun c := haveI := c.2; ⟨c.1.inv, inferInstance⟩
  invFun d := haveI := d.2; ⟨d.1.inv, inferInstance⟩
  left_inv c := haveI := c.2; Subtype.ext (inv_inv c.1)
  right_inv d := haveI := d.2; Subtype.ext (inv_inv d.1)

end CommRing

end Inverse

end Comparison

end MotivicCoaction
