/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Realization
public import MotivicCoaction.Universal.Coaction

/-!
# Points of formal matrix coefficients as comparison maps

Let `K` be a commutative `R`-algebra. A linear map `MatrixCoeff F G → K`, a point of the formal
matrix coefficients with values in `K`, is the same as a comparison between the fibres `F` and
`G` (`Comparison.perEquiv`), and the same as a natural family of linear maps `G X → F X ⊗ K`, its
comparison homomorphisms (`Comparison.homEquiv`). Extending scalars, a comparison `c` becomes a
family of maps

`c.baseChangeHom X : G X ⊗ K → F X ⊗ K`,   `v ⊗ k ↦ ∑ i, eᵢ ⊗ ⟨eᵢ*, v⟩ k`,

which commute with multiplication by `K` and with the arrows of the quiver. For the Betti and
de Rham fibres and `K = ℂ` this is the comparison map from complexified de Rham cohomology to
complexified Betti cohomology.

The point of this file is that composition of comparisons, which `Comparison.per_comp` identifies
with convolution of period maps along the comultiplication, is composition of these maps:

`(c.comp d).baseChangeHom X = c.baseChangeHom X ∘ d.baseChangeHom X`,
`(Comparison.refl F K).baseChangeHom X = id`.

So the comultiplication of formal matrix coefficients is dual to composition of comparison maps,
and mutually inverse comparisons give a comparison isomorphism `G X ⊗ K ≃ F X ⊗ K`. The first
identity is the coassociativity of the universal coaction (`MatrixCoeff.coactObj_coassoc`),
pushed forward along the two period maps.

Scalars are extended on the right, `V ⊗ K`, to match the convention that the coefficients of a
coaction stand on the right. Mathlib extends scalars on the left, and `extendRight` is the
analogue for the right factor of `LinearMap.liftBaseChange`, with linearity over `K` stated as
compatibility with multiplication on the right factors.

The last section reads these maps on the realization with period matrix `P`. The comparison
homomorphism sends the `j`-th form to `∑ i, eᵢ ⊗ P i j`, so its matrix is `P`, and the universal
coaction between the Betti and the de Rham fibre has the matrix of formal periods `P^𝔪` in the
same way. This is the sense in which the matrix of formal periods is the universal comparison.

## Main definitions

* `MotivicCoaction.extendRight`: the extension of `τ : W → V ⊗ K` to `W ⊗ K → V ⊗ K`.
* `MotivicCoaction.Comparison.baseChangeHom`: the comparison homomorphism after extending
  scalars.
* `MotivicCoaction.Comparison.baseChangeEquiv`: the comparison isomorphism of two mutually inverse
  comparisons.

## Main statements

* `MotivicCoaction.extendRight_comp`: extension is compatible with composition.
* `MotivicCoaction.Comparison.hom_comp`, `MotivicCoaction.Comparison.hom_refl`: the comparison
  homomorphisms of a composite and of the evaluation comparison.
* `MotivicCoaction.Comparison.baseChangeHom_comp`, `MotivicCoaction.Comparison.baseChangeHom_refl`:
  composition of comparisons is composition of comparison maps.
* `MotivicCoaction.Comparison.baseChangeHom_map`,
  `MotivicCoaction.Comparison.baseChangeHom_comp_lTensor_mulRight`: the comparison maps are
  natural in the vertex and linear over `K`.
* `MotivicCoaction.Realization.comparison_hom_ofMatrix`,
  `MotivicCoaction.Realization.coactObj_ofMatrix`,
  `MotivicCoaction.Realization.coactObj_deRham_ofMatrix`: the comparison homomorphism and the
  universal coaction of a matrix realization.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

section ExtendRight

variable {R : Type*} [CommRing R] {K : Type*} [Ring K] [Algebra R K]
variable {U : Type*} [AddCommGroup U] [Module R U]
variable {V : Type*} [AddCommGroup V] [Module R V]
variable {W : Type*} [AddCommGroup W] [Module R W]

/-- The extension of a linear map `τ : W → V ⊗ K` to `W ⊗ K → V ⊗ K` by multiplication in the
algebra `K`: it sends `w ⊗ k` to `τ w · k`, where `K` acts on the right factor of `V ⊗ K`. It is
the extension of `τ` that commutes with these actions of `K`. -/
noncomputable def extendRight (τ : W →ₗ[R] V ⊗[R] K) : W ⊗[R] K →ₗ[R] V ⊗[R] K :=
  (LinearMap.mul' R K).lTensor V ∘ₗ (TensorProduct.assoc R V K K).toLinearMap ∘ₗ τ.rTensor K

/-- The extension on a pure tensor: `w ⊗ k ↦ τ w · k`. -/
theorem extendRight_tmul (τ : W →ₗ[R] V ⊗[R] K) (w : W) (k : K) :
    extendRight τ (w ⊗ₜ[R] k) = (LinearMap.mulRight R k).lTensor V (τ w) := by
  rw [extendRight, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  induction τ w using TensorProduct.inductionOn with
  | tmul v a => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

@[simp]
theorem extendRight_tmul_one (τ : W →ₗ[R] V ⊗[R] K) (w : W) :
    extendRight τ (w ⊗ₜ[R] (1 : K)) = τ w := by
  rw [extendRight_tmul]
  induction τ w using TensorProduct.inductionOn with
  | tmul v a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The extension of `τ` restricts to `τ` along `w ↦ w ⊗ 1`. -/
theorem extendRight_comp_flip_mk_one (τ : W →ₗ[R] V ⊗[R] K) :
    extendRight τ ∘ₗ (TensorProduct.mk R W K).flip 1 = τ :=
  LinearMap.ext fun w => extendRight_tmul_one τ w

/-- The extension of a linear map commutes with multiplication by `K` on the right factors. -/
theorem extendRight_comp_lTensor_mulRight (τ : W →ₗ[R] V ⊗[R] K) (k : K) :
    extendRight τ ∘ₗ (LinearMap.mulRight R k).lTensor W =
      (LinearMap.mulRight R k).lTensor V ∘ₗ extendRight τ := by
  refine TensorProduct.ext' fun w a => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, extendRight_tmul,
    extendRight_tmul, LinearMap.mulRight_apply]
  induction τ w using TensorProduct.inductionOn with
  | tmul v c => simp [mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The extension of `w ↦ w ⊗ 1` is the identity. -/
@[simp]
theorem extendRight_flip_mk_one :
    extendRight ((TensorProduct.mk R W K).flip 1) = LinearMap.id :=
  TensorProduct.ext' fun w k => by simp [extendRight_tmul]

/-- Extension is compatible with composition: the extension of the composite of `τ₂` with the
extension of `τ₁` is the composite of the two extensions. -/
theorem extendRight_comp (τ₁ : V →ₗ[R] U ⊗[R] K) (τ₂ : W →ₗ[R] V ⊗[R] K) :
    extendRight (extendRight τ₁ ∘ₗ τ₂) = extendRight τ₁ ∘ₗ extendRight τ₂ := by
  refine TensorProduct.ext' fun w k => ?_
  have h := LinearMap.congr_fun (extendRight_comp_lTensor_mulRight τ₁ k) (τ₂ w)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [LinearMap.comp_apply, extendRight_tmul, extendRight_tmul, LinearMap.comp_apply, h]

/-- Extension commutes with composition on the right with a linear map. -/
theorem extendRight_comp_rTensor (τ : V →ₗ[R] U ⊗[R] K) (g : W →ₗ[R] V) :
    extendRight (τ ∘ₗ g) = extendRight τ ∘ₗ g.rTensor K :=
  TensorProduct.ext' fun w k => by
    rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, extendRight_tmul, extendRight_tmul,
      LinearMap.comp_apply]

/-- Extension commutes with composition on the left with a linear map of the first factors. -/
theorem extendRight_rTensor_comp (f : V →ₗ[R] U) (τ : W →ₗ[R] V ⊗[R] K) :
    extendRight (f.rTensor K ∘ₗ τ) = f.rTensor K ∘ₗ extendRight τ :=
  TensorProduct.ext' fun w k => by
    have h₁ := LinearMap.congr_fun
      (LinearMap.lTensor_comp_rTensor V f (LinearMap.mulRight R k)) (τ w)
    have h₂ := LinearMap.congr_fun
      (LinearMap.rTensor_comp_lTensor V f (LinearMap.mulRight R k)) (τ w)
    rw [LinearMap.comp_apply, extendRight_tmul, extendRight_tmul, LinearMap.comp_apply]
    exact h₁.trans h₂.symm

end ExtendRight

namespace Comparison

open MatrixCoeff

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]
variable {F G H : Fibre R C} {K : Type*} [CommRing K] [Algebra R K]

/-- The comparison homomorphism of the evaluation comparison is `v ↦ v ⊗ 1`. -/
@[simp]
theorem hom_refl (X : C) : (refl F K).hom X = (TensorProduct.mk R (F.obj X) K).flip 1 := by
  rw [hom, per_refl, LinearMap.lTensor_comp, LinearMap.comp_assoc, coactObj_counit]
  refine LinearMap.ext fun v => ?_
  simp

/-- **Composition of comparisons is composition of comparison homomorphisms.** The comparison
homomorphism `H X → F X ⊗ K` of a composite is the comparison homomorphism `H X → G X ⊗ K` of the
second comparison followed by the one of the first, extended to `G X ⊗ K`. This is the
coassociativity of the universal coaction, pushed forward along the two period maps. -/
theorem hom_comp (c : Comparison F G K) (d : Comparison G H K) (X : C) :
    (c.comp d).hom X = extendRight (c.hom X) ∘ₗ d.hom X := by
  refine LinearMap.ext fun v => ?_
  have hρ := LinearMap.congr_fun (coactObj_coassoc F G H X) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hρ
  rw [hom, per_comp, LinearMap.comp_apply, LinearMap.lTensor_comp_apply,
    LinearMap.lTensor_comp_apply, ← hρ, ← assoc_rTensor_lTensor_comp]
  rfl

/-- **The comparison homomorphism after extending scalars**: the map `G X ⊗ K → F X ⊗ K` sending
`v ⊗ k` to `∑ i, eᵢ ⊗ ⟨eᵢ*, v⟩ k` for a basis `(eᵢ)` of `F X`. For the Betti and de Rham fibres
and `K = ℂ` this is the comparison map from complexified de Rham cohomology to complexified Betti
cohomology. -/
noncomputable def baseChangeHom (c : Comparison F G K) (X : C) :
    G.obj X ⊗[R] K →ₗ[R] F.obj X ⊗[R] K :=
  extendRight (c.hom X)

/-- The extended comparison homomorphism in an arbitrary finite basis `(bᵢ)` of `F X`. -/
theorem baseChangeHom_tmul (c : Comparison F G K) {X : C} {ι : Type*} [Fintype ι]
    (b : Basis ι R (F.obj X)) (v : G.obj X) (k : K) :
    c.baseChangeHom X (v ⊗ₜ[R] k) = ∑ i, b i ⊗ₜ[R] (c.pairing X (b.coord i) v * k) := by
  rw [baseChangeHom, extendRight_tmul, hom_apply c b v]
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.mulRight_apply]

@[simp]
theorem baseChangeHom_tmul_one (c : Comparison F G K) (X : C) (v : G.obj X) :
    c.baseChangeHom X (v ⊗ₜ[R] (1 : K)) = c.hom X v :=
  extendRight_tmul_one (c.hom X) v

/-- The extended comparison homomorphism is linear over `K`: it commutes with multiplication by
an element of `K` on the right factors. -/
theorem baseChangeHom_comp_lTensor_mulRight (c : Comparison F G K) (X : C) (k : K) :
    c.baseChangeHom X ∘ₗ (LinearMap.mulRight R k).lTensor (G.obj X) =
      (LinearMap.mulRight R k).lTensor (F.obj X) ∘ₗ c.baseChangeHom X :=
  extendRight_comp_lTensor_mulRight (c.hom X) k

/-- The extended comparison homomorphism is natural in the vertex. -/
theorem baseChangeHom_map (c : Comparison F G K) {X Y : C} (f : X ⟶ Y) :
    c.baseChangeHom Y ∘ₗ (G.map f).rTensor K = (F.map f).rTensor K ∘ₗ c.baseChangeHom X := by
  rw [baseChangeHom, baseChangeHom, ← extendRight_comp_rTensor, hom_map c f,
    extendRight_rTensor_comp]

/-- The evaluation comparison extends to the identity. -/
@[simp]
theorem baseChangeHom_refl (X : C) : (refl F K).baseChangeHom X = LinearMap.id := by
  rw [baseChangeHom, hom_refl, extendRight_flip_mk_one]

/-- **Composition of comparisons corresponds to composition of comparison maps**: after extending
scalars to `K`, the comparison map of a composite `F ~ G ~ H` is the composite
`H X ⊗ K → G X ⊗ K → F X ⊗ K` of the two comparison maps. Together with `baseChangeHom_refl` this
says that the points of the formal matrix coefficients with values in `K` act on the fibres after
extension of scalars, and that the comultiplication is dual to composition of these actions. -/
theorem baseChangeHom_comp (c : Comparison F G K) (d : Comparison G H K) (X : C) :
    (c.comp d).baseChangeHom X = c.baseChangeHom X ∘ₗ d.baseChangeHom X := by
  rw [baseChangeHom, hom_comp, extendRight_comp]
  rfl

/-- A comparison is determined by its comparison maps after extending scalars. -/
theorem ext_baseChangeHom {c d : Comparison F G K}
    (h : ∀ X : C, c.baseChangeHom X = d.baseChangeHom X) : c = d :=
  ext_hom fun X => LinearMap.ext fun v => by
    rw [← baseChangeHom_tmul_one c X v, ← baseChangeHom_tmul_one d X v, h X]

/-- **The comparison isomorphism** of two mutually inverse comparisons: if `c.comp d` and
`d.comp c` are the evaluation comparisons, then the comparison maps of `c` and `d` are mutually
inverse linear equivalences between `G X ⊗ K` and `F X ⊗ K`. -/
noncomputable def baseChangeEquiv (c : Comparison F G K) (d : Comparison G F K)
    (hcd : c.comp d = refl F K) (hdc : d.comp c = refl G K) (X : C) :
    G.obj X ⊗[R] K ≃ₗ[R] F.obj X ⊗[R] K :=
  LinearEquiv.ofLinearMap (c.baseChangeHom X) (d.baseChangeHom X)
    (by rw [← baseChangeHom_comp, hcd, baseChangeHom_refl])
    (by rw [← baseChangeHom_comp, hdc, baseChangeHom_refl])

@[simp]
theorem baseChangeEquiv_apply (c : Comparison F G K) (d : Comparison G F K)
    (hcd : c.comp d = refl F K) (hdc : d.comp c = refl G K) (X : C) (t : G.obj X ⊗[R] K) :
    baseChangeEquiv c d hcd hdc X t = c.baseChangeHom X t :=
  rfl

@[simp]
theorem baseChangeEquiv_symm_apply (c : Comparison F G K) (d : Comparison G F K)
    (hcd : c.comp d = refl F K) (hdc : d.comp c = refl G K) (X : C) (t : F.obj X ⊗[R] K) :
    (baseChangeEquiv c d hcd hdc X).symm t = d.baseChangeHom X t :=
  rfl

end Comparison

namespace Realization

universe u v w'

variable {R : Type u} {K : Type v} [CommRing R] [AddCommGroup K] [Module R K]
variable {m n : Type w'} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The matrix of formal periods is the universal comparison.** On the realization with period
matrix `P`, the universal coaction between the Betti and the de Rham fibre sends the `j`-th form
to `∑ i, eᵢ ⊗ [γᵢ, ωⱼ]^𝔪`, where `eᵢ` is the `i`-th basis vector of the Betti module and `γᵢ` the
`i`-th coordinate functional. Every comparison is obtained from it by applying a period map. -/
theorem coactObj_ofMatrix (P : m → n → K) (j : n) :
    MatrixCoeff.coactObj (bettiFibre R K) (deRhamFibre R K) (ofMatrix R P) (Pi.single j 1) =
      ∑ i, Pi.single i (1 : R) ⊗ₜ[R] pm (ofMatrix R P) (LinearMap.proj i) (Pi.single j 1) := by
  rw [MatrixCoeff.coactObj_apply (F := bettiFibre R K) (G := deRhamFibre R K)
    (X := ofMatrix R P) (Pi.basisFun R m)]
  simp only [Pi.basisFun_apply, basisFun_coord]
  rfl

/-- The universal coaction of formal de Rham periods on the de Rham module of the realization
with period matrix `P` sends the `j`-th form to `∑ k, ωₖ ⊗ [ωₖ*, ωⱼ]^𝔡𝔯`. -/
theorem coactObj_deRham_ofMatrix (P : m → n → K) (j : n) :
    MatrixCoeff.coactObj (deRhamFibre R K) (deRhamFibre R K) (ofMatrix R P) (Pi.single j 1) =
      ∑ k, Pi.single k (1 : R) ⊗ₜ[R] pdr (ofMatrix R P) (LinearMap.proj k) (Pi.single j 1) := by
  rw [MatrixCoeff.coactObj_apply (F := deRhamFibre R K) (G := deRhamFibre R K)
    (X := ofMatrix R P) (Pi.basisFun R n)]
  simp only [Pi.basisFun_apply, basisFun_coord]
  rfl

/-- **The comparison homomorphism of a matrix realization is its period matrix**: the `j`-th
form goes to `∑ i, eᵢ ⊗ P i j`. -/
theorem comparison_hom_ofMatrix (P : m → n → K) (j : n) :
    (comparison R K).hom (ofMatrix R P) (Pi.single j 1) =
      ∑ i, Pi.single i (1 : R) ⊗ₜ[R] P i j := by
  rw [Comparison.hom_apply (comparison R K) (X := ofMatrix R P) (Pi.basisFun R m)]
  simp only [Pi.basisFun_apply, basisFun_coord]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact matrixPairing_proj_single P i j

end Realization

end MotivicCoaction
