/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Comodule
public import MotivicCoaction.Period

/-!
# The universal coaction on a fibre

Let `F` and `G` be fibres on a quiver `C`. The generators `[X, γ, v]` of `MatrixCoeff F G` are
called formal matrix coefficients, and this file says of which map they are the matrix
coefficients. For every vertex `X` there is a linear map

`ρ_X = coactObj F G X : G X → F X ⊗ MatrixCoeff F G`,   `v ↦ ∑ i, eᵢ ⊗ [X, eᵢ*, v]`,

where `(eᵢ)` is a basis of `F X`, and `[X, η, v] = (η ⊗ id) (ρ_X v)`. The relation
`[X, γ ∘ F f, v] = [Y, γ, G f v]` attached to an arrow `f : X ⟶ Y` turns into the naturality
`ρ_Y ∘ G f = (F f ⊗ id) ∘ ρ_X`, by the dinaturality of the coevaluation.

For `F = G` the map `ρ_X` is a coaction of the coalgebra `MatrixCoeff G G` on the module `G X`. So
every module of the fibre is a right comodule, and every arrow acts by a morphism of comodules.
This is the *universal coaction* on the fibre. Its universal property among coactions of
coalgebras is proved in `MotivicCoaction.Universal.Property`.

For two fibres, the family `ρ` is the universal natural family. Linear maps
`MatrixCoeff F G → M` are the same as families of linear maps `τ_X : G X → F X ⊗ M` with
`τ_Y ∘ G f = (F f ⊗ id) ∘ τ_X` for every arrow (`MatrixCoeff.homEquivNat`). For `M = K` this says
that a comparison between `F` and `G` with values in `K` is the same as a natural family of maps
`G X → F X ⊗ K`, its comparison homomorphisms `Comparison.hom`. When `K` is a commutative algebra
this is a morphism of fibres from `G` to `F` after extending scalars to `K`. For the Betti and
de Rham fibres and `K = ℂ` it is the comparison map from de Rham to Betti cohomology.

Everything rests on one statement about single modules. For a finite free module `V`, linear maps
`V* ⊗ W → M` are the same as linear maps `W → V ⊗ M` (`Coeff.tensorLeftHomEquiv`). One direction
inserts the coevaluation element of `V`, the other contracts against a functional. This is the
adjunction between `V* ⊗ -` and `V ⊗ -` for a dualizable object, which Mathlib has in a rigid
monoidal category as `CategoryTheory.tensorLeftHomEquiv`. A linear map between finite free
modules is compatible with it in exactly the way that turns the relations of formal matrix
coefficients into naturality (`Coeff.tensorLeftHomEquiv_comp_eq_iff`).

## Main definitions

* `MotivicCoaction.Coeff.tensorLeftHomEquiv`: linear maps `V* ⊗ W → M` are linear maps
  `W → V ⊗ M`, for `V` finite free.
* `MotivicCoaction.MatrixCoeff.coactObj`: the universal coaction at a vertex.
* `MotivicCoaction.MatrixCoeff.rightComoduleObj`: the comodule structure on `G X` over
  `MatrixCoeff G G`.
* `MotivicCoaction.MatrixCoeff.natural`: the submodule of natural families `G X → F X ⊗ M`.
* `MotivicCoaction.MatrixCoeff.homEquivNat`: linear maps out of the formal matrix coefficients are
  the same as natural families.
* `MotivicCoaction.Comparison.hom`: the comparison homomorphism `G X → F X ⊗ K`, and
  `MotivicCoaction.Comparison.homEquiv`: comparisons are the same as natural families.

## Main statements

* `MotivicCoaction.Coeff.tensorLeftHomEquiv_comp_eq_iff`: dinaturality in the finite free module.
* `MotivicCoaction.MatrixCoeff.coactObj_apply`: the universal coaction in any finite basis.
* `MotivicCoaction.MatrixCoeff.coactObj_map`: naturality, so that arrows act by morphisms of
  comodules.
* `MotivicCoaction.MatrixCoeff.mk_eq_coactObj`: generators are the matrix coefficients of the
  universal coaction.
* `MotivicCoaction.MatrixCoeff.coactObj_coassoc`, `MotivicCoaction.MatrixCoeff.coactObj_counit`:
  coassociativity, for three fibres, and counitality.
* `MotivicCoaction.MatrixCoeff.comul_mk_eq_rTensor_coactObj`: the comultiplication is induced by
  the universal coaction.
* `MotivicCoaction.MatrixCoeff.hom_ext_coactObj`: a linear map out of the formal matrix
  coefficients is determined by the push-forward of the universal coaction.
* `MotivicCoaction.Comparison.pairing_eq_lid_rTensor_hom`: the pairing of a comparison is the
  matrix coefficient of its comparison homomorphism.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

variable {R : Type*} [CommRing R]

section Contraction

variable {V : Type*} [AddCommGroup V] [Module R V]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- An element of `V ⊗ M` is recovered from its coordinates in a finite basis of `V`:
`∑ i, bᵢ ⊗ (bᵢ* ⊗ id) t = t`. -/
theorem sum_tmul_lid_rTensor_coord {ι : Type*} [Fintype ι] (b : Basis ι R V) (t : V ⊗[R] M) :
    ∑ i, b i ⊗ₜ[R] TensorProduct.lid R M ((b.coord i).rTensor M t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul v m =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    congr 1
    simp [Basis.coord_apply, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

/-- Contracting the first factor of `V ⊗ M` against a functional commutes with applying a linear
map to the second factor. -/
theorem lid_rTensor_lTensor {M' : Type*} [AddCommGroup M'] [Module R M'] (η : Dual R V)
    (ψ : M →ₗ[R] M') (t : V ⊗[R] M) :
    TensorProduct.lid R M' (η.rTensor M' (ψ.lTensor V t)) =
      ψ (TensorProduct.lid R M (η.rTensor M t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul v m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For `s : V → U ⊗ A`, linear maps `φ : A → A'` and `ψ : B → B'` and an element `t` of `V ⊗ B`,
applying `(id ⊗ φ) ∘ s` to the first factor of `(id ⊗ ψ) t` agrees with applying `s` to the first
factor of `t` and then `id ⊗ (φ ⊗ ψ)`, up to the associators. This is the naturality of the
associator, in the form needed to transport coassociativity along linear maps. -/
theorem assoc_rTensor_lTensor_comp {U A A' B B' : Type*} [AddCommGroup U] [Module R U]
    [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [AddCommGroup B] [Module R B]
    [AddCommGroup B'] [Module R B'] (s : V →ₗ[R] U ⊗[R] A) (φ : A →ₗ[R] A') (ψ : B →ₗ[R] B')
    (t : V ⊗[R] B) :
    TensorProduct.assoc R U A' B' ((φ.lTensor U ∘ₗ s).rTensor B' (ψ.lTensor V t)) =
      (TensorProduct.map φ ψ).lTensor U (TensorProduct.assoc R U A B (s.rTensor B t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul v b => exact (TensorProduct.map_map_assoc LinearMap.id φ ψ (s v ⊗ₜ[R] b)).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end Contraction

namespace Coeff

section TensorLeftHom

variable (R)
variable (V : Type*) [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
variable (W : Type*) [AddCommGroup W] [Module R W]
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- **Pulling the string.** For a finite free module `V`, linear maps `V* ⊗ W → M` are the same
as linear maps `W → V ⊗ M`. A map `φ` goes to `w ↦ ∑ i, eᵢ ⊗ φ (eᵢ* ⊗ w)`, defined without a basis
by inserting the coevaluation element of `V`, and a map `τ` goes back to
`η ⊗ w ↦ (η ⊗ id) (τ w)`. -/
noncomputable def tensorLeftHomEquiv :
    (Dual R V ⊗[R] W →ₗ[R] M) ≃ₗ[R] (W →ₗ[R] V ⊗[R] M) where
  toFun φ := φ.lTensor V ∘ₗ (TensorProduct.assoc R V (Dual R V) W).toLinearMap ∘ₗ
    TensorProduct.mk R (V ⊗[R] Dual R V) W (coev R V)
  map_add' φ ψ := by simp only [LinearMap.lTensor_add, LinearMap.add_comp]
  map_smul' r φ := by simp only [LinearMap.lTensor_smul, LinearMap.smul_comp, RingHom.id_apply]
  invFun τ := TensorProduct.lift (LinearMap.lcomp R M τ ∘ₗ
    LinearMap.llcomp R (V ⊗[R] M) (R ⊗[R] M) M (TensorProduct.lid R M).toLinearMap ∘ₗ
      LinearMap.rTensorHom M)
  left_inv φ := by
    refine TensorProduct.ext' fun η w => ?_
    simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lcomp_apply,
      LinearMap.llcomp_apply, LinearMap.coe_rTensorHom, LinearEquiv.coe_coe,
      TensorProduct.mk_apply]
    rw [coev_eq_sum (Free.chooseBasis R V)]
    simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    simp only [← map_smul, ← map_sum, TensorProduct.smul_tmul', sum_coord_smul_tmul]
  right_inv τ := by
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply]
    rw [coev_eq_sum (Free.chooseBasis R V)]
    simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lcomp_apply,
      LinearMap.llcomp_apply, LinearMap.coe_rTensorHom, LinearEquiv.coe_coe]
    exact sum_tmul_lid_rTensor_coord (Free.chooseBasis R V) (τ w)

variable {R V W M}

/-- The map `W → V ⊗ M` attached to `φ : V* ⊗ W → M`, in an arbitrary finite basis of `V`:
`w ↦ ∑ i, bᵢ ⊗ φ (bᵢ* ⊗ w)`. -/
theorem tensorLeftHomEquiv_apply {ι : Type*} [Fintype ι] (b : Basis ι R V)
    (φ : Dual R V ⊗[R] W →ₗ[R] M) (w : W) :
    tensorLeftHomEquiv R V W M φ w = ∑ i, b i ⊗ₜ[R] φ (b.coord i ⊗ₜ[R] w) := by
  change φ.lTensor V (TensorProduct.assoc R V (Dual R V) W (coev R V ⊗ₜ[R] w)) = _
  rw [coev_eq_sum b]
  simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]

/-- The map `V* ⊗ W → M` attached to `τ : W → V ⊗ M` sends `η ⊗ w` to `(η ⊗ id) (τ w)`, read in
`M` through `R ⊗ M ≃ M`. -/
@[simp]
theorem tensorLeftHomEquiv_symm_apply_tmul (τ : W →ₗ[R] V ⊗[R] M) (η : Dual R V) (w : W) :
    (tensorLeftHomEquiv R V W M).symm τ (η ⊗ₜ[R] w) =
      TensorProduct.lid R M (η.rTensor M (τ w)) :=
  rfl

/-- Contracting the map `W → V ⊗ M` attached to `φ` against a functional `η` gives back
`φ (η ⊗ w)`. -/
theorem lid_rTensor_tensorLeftHomEquiv (φ : Dual R V ⊗[R] W →ₗ[R] M) (η : Dual R V) (w : W) :
    TensorProduct.lid R M (η.rTensor M (tensorLeftHomEquiv R V W M φ w)) = φ (η ⊗ₜ[R] w) := by
  rw [← tensorLeftHomEquiv_symm_apply_tmul, LinearEquiv.symm_apply_apply]

/-- `tensorLeftHomEquiv` is natural in the target module. -/
theorem tensorLeftHomEquiv_comp {M' : Type*} [AddCommGroup M'] [Module R M'] (ψ : M →ₗ[R] M')
    (φ : Dual R V ⊗[R] W →ₗ[R] M) :
    tensorLeftHomEquiv R V W M' (ψ ∘ₗ φ) = ψ.lTensor V ∘ₗ tensorLeftHomEquiv R V W M φ := by
  change (ψ ∘ₗ φ).lTensor V ∘ₗ _ = ψ.lTensor V ∘ₗ φ.lTensor V ∘ₗ _
  rw [LinearMap.lTensor_comp, LinearMap.comp_assoc]

/-- **Dinaturality of `tensorLeftHomEquiv`.** Let `f : V → V'` be a linear map between finite free
modules and `g : W → W'` a linear map. The maps `W → V ⊗ M` and `W' → V' ⊗ M` attached to `φ` and
`φ'` are intertwined by `f` and `g` if and only if `φ ((γ ∘ f) ⊗ w) = φ' (γ ⊗ g w)` for all `γ`
and `w`. For the coefficient spaces of two fibres this is the passage between the relation
`[X, γ ∘ F f, v] = [Y, γ, G f v]` and naturality. -/
theorem tensorLeftHomEquiv_comp_eq_iff {V' : Type*} [AddCommGroup V'] [Module R V']
    [Module.Free R V'] [Module.Finite R V'] {W' : Type*} [AddCommGroup W'] [Module R W']
    (f : V →ₗ[R] V') (g : W →ₗ[R] W') (φ : Dual R V ⊗[R] W →ₗ[R] M)
    (φ' : Dual R V' ⊗[R] W' →ₗ[R] M) :
    tensorLeftHomEquiv R V' W' M φ' ∘ₗ g = f.rTensor M ∘ₗ tensorLeftHomEquiv R V W M φ ↔
      ∀ (γ : Dual R V') (w : W), φ ((γ ∘ₗ f) ⊗ₜ[R] w) = φ' (γ ⊗ₜ[R] g w) := by
  constructor
  · intro h γ w
    rw [← lid_rTensor_tensorLeftHomEquiv φ' γ (g w), ← lid_rTensor_tensorLeftHomEquiv φ (γ ∘ₗ f) w,
      LinearMap.rTensor_comp, LinearMap.comp_apply, ← LinearMap.comp_apply (f.rTensor M),
      ← h, LinearMap.comp_apply]
  · intro h
    refine LinearMap.ext fun w => ?_
    have key := congrArg
      (LinearMap.lTensor V' (φ ∘ₗ (TensorProduct.mk R (Dual R V) W).flip w))
      (sum_map_tmul_coord (Free.chooseBasis R V) (Free.chooseBasis R V') f)
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply] at key
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      tensorLeftHomEquiv_apply (Free.chooseBasis R V') φ' (g w),
      tensorLeftHomEquiv_apply (Free.chooseBasis R V) φ w]
    simp only [map_sum, LinearMap.rTensor_tmul, ← h]
    exact key.symm

end TensorLeftHom

end Coeff

variable {C : Type*} [Quiver C]

namespace MatrixCoeff

section CoactObj

variable (F G : Fibre R C)

/-- **The universal coaction at a vertex.** For a basis `(eᵢ)` of `F X` it sends a vector `v` of
`G X` to `∑ i, eᵢ ⊗ [X, eᵢ*, v]` in `F X ⊗ MatrixCoeff F G`. It is defined without a basis, by
inserting the coevaluation element of `F X`. For `F = G` it is a coaction of the coalgebra
`MatrixCoeff G G` on the module `G X`. -/
noncomputable def coactObj (X : C) : G.obj X →ₗ[R] F.obj X ⊗[R] MatrixCoeff F G :=
  Coeff.tensorLeftHomEquiv R (F.obj X) (G.obj X) (MatrixCoeff F G) (of F G X)

variable {F G}

/-- The universal coaction in an arbitrary finite basis `(bᵢ)` of `F X`:
`ρ v = ∑ i, bᵢ ⊗ [X, bᵢ*, v]`. -/
theorem coactObj_apply {X : C} {ι : Type*} [Fintype ι] (b : Basis ι R (F.obj X)) (v : G.obj X) :
    coactObj F G X v = ∑ i, b i ⊗ₜ[R] mk F G X (b.coord i) v :=
  Coeff.tensorLeftHomEquiv_apply b (of F G X) v

/-- **Naturality of the universal coaction**: for an arrow `f : X ⟶ Y`,
`ρ_Y ∘ G f = (F f ⊗ id) ∘ ρ_X`. This is the defining relation of formal matrix coefficients,
transported by the dinaturality of the coevaluation. For `F = G` it says that every arrow acts by
a morphism of comodules. -/
theorem coactObj_map {X Y : C} (f : X ⟶ Y) :
    coactObj F G Y ∘ₗ G.map f = (F.map f).rTensor (MatrixCoeff F G) ∘ₗ coactObj F G X :=
  (Coeff.tensorLeftHomEquiv_comp_eq_iff (F.map f) (G.map f) (of F G X) (of F G Y)).2
    fun γ v => mk_comp f γ v

theorem coactObj_map_apply {X Y : C} (f : X ⟶ Y) (v : G.obj X) :
    coactObj F G Y (G.map f v) = (F.map f).rTensor (MatrixCoeff F G) (coactObj F G X v) :=
  LinearMap.congr_fun (coactObj_map f) v

/-- **Symbols are the matrix coefficients of the universal coaction**:
`[X, η, v] = (η ⊗ id) (ρ v)`, read in `MatrixCoeff F G` through `R ⊗ M ≃ M`. -/
theorem mk_eq_coactObj (X : C) (η : Dual R (F.obj X)) (v : G.obj X) :
    mk F G X η v = TensorProduct.lid R (MatrixCoeff F G)
      (η.rTensor (MatrixCoeff F G) (coactObj F G X v)) :=
  (Coeff.lid_rTensor_tensorLeftHomEquiv (of F G X) η v).symm

/-- The same statement before the identification `R ⊗ M ≃ M`: `(η ⊗ id) (ρ v) = 1 ⊗ [X, η, v]`. -/
theorem rTensor_coactObj (X : C) (η : Dual R (F.obj X)) (v : G.obj X) :
    η.rTensor (MatrixCoeff F G) (coactObj F G X v) = 1 ⊗ₜ[R] mk F G X η v := by
  rw [mk_eq_coactObj X η v, ← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]

section Hom

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Pushing the universal coaction forward along a linear map `ψ` out of the formal matrix
coefficients gives the family of maps `G X → F X ⊗ M` attached to the restrictions of `ψ` to the
coefficient spaces. -/
theorem lTensor_comp_coactObj (ψ : MatrixCoeff F G →ₗ[R] M) (X : C) :
    ψ.lTensor (F.obj X) ∘ₗ coactObj F G X =
      Coeff.tensorLeftHomEquiv R (F.obj X) (G.obj X) M (ψ ∘ₗ of F G X) :=
  (Coeff.tensorLeftHomEquiv_comp ψ (of F G X)).symm

/-- A linear map `ψ` out of the formal matrix coefficients is recovered from the family
`(id ⊗ ψ) ∘ ρ_X`: `ψ [X, η, v] = (η ⊗ id) ((id ⊗ ψ) (ρ v))`. -/
theorem apply_mk_eq_coactObj (ψ : MatrixCoeff F G →ₗ[R] M) (X : C) (η : Dual R (F.obj X))
    (v : G.obj X) :
    ψ (mk F G X η v) =
      TensorProduct.lid R M (η.rTensor M (ψ.lTensor (F.obj X) (coactObj F G X v))) := by
  rw [lid_rTensor_lTensor, ← mk_eq_coactObj]

/-- Two linear maps out of the formal matrix coefficients agree if they push the universal
coaction forward to the same family of maps `G X → F X ⊗ M`. -/
theorem hom_ext_coactObj {ψ₁ ψ₂ : MatrixCoeff F G →ₗ[R] M}
    (h : ∀ X : C, ψ₁.lTensor (F.obj X) ∘ₗ coactObj F G X =
      ψ₂.lTensor (F.obj X) ∘ₗ coactObj F G X) : ψ₁ = ψ₂ := by
  refine hom_ext fun X η v => ?_
  have hv := LinearMap.congr_fun (h X) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hv
  rw [apply_mk_eq_coactObj ψ₁, apply_mk_eq_coactObj ψ₂, hv]

end Hom

end CoactObj

section Laws

/-- **Coassociativity of the universal coaction**, for three fibres: coacting through `G` and
then through `F` is the same as coacting through `F` and then comultiplying,
`(ρ^{F,G} ⊗ id) ∘ ρ^{G,H} = (id ⊗ Δ) ∘ ρ^{F,H}` up to the associator. -/
theorem coactObj_coassoc (F G H : Fibre R C) (X : C) :
    (TensorProduct.assoc R (F.obj X) (MatrixCoeff F G) (MatrixCoeff G H)).toLinearMap ∘ₗ
        (coactObj F G X).rTensor (MatrixCoeff G H) ∘ₗ coactObj G H X =
      (comul F G H).lTensor (F.obj X) ∘ₗ coactObj F H X := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    coactObj_apply (Free.chooseBasis R (G.obj X)) v,
    coactObj_apply (Free.chooseBasis R (F.obj X)) v]
  simp only [LinearEquiv.coe_coe, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    coactObj_apply (Free.chooseBasis R (F.obj X)), comul_mk (Free.chooseBasis R (G.obj X)),
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.assoc_tmul]
  exact Finset.sum_comm

/-- **Counitality of the universal coaction**: `(id ⊗ ε) (ρ v) = v ⊗ 1`. -/
theorem coactObj_counit (G : Fibre R C) (X : C) :
    (counit G).lTensor (G.obj X) ∘ₗ coactObj G G X = (TensorProduct.mk R (G.obj X) R).flip 1 := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, coactObj_apply (Free.chooseBasis R (G.obj X)) v]
  simp only [map_sum, LinearMap.lTensor_tmul, counit_mk, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  calc ∑ i, Free.chooseBasis R (G.obj X) i ⊗ₜ[R] (Free.chooseBasis R (G.obj X)).coord i v
      = ∑ i, ((Free.chooseBasis R (G.obj X)).coord i v • Free.chooseBasis R (G.obj X) i) ⊗ₜ[R]
          (1 : R) :=
        Finset.sum_congr rfl fun i _ => tmul_eq_smul_tmul_one _ _
    _ = v ⊗ₜ[R] (1 : R) := by
        rw [← TensorProduct.sum_tmul]
        congr 1
        simp [Basis.coord_apply, Basis.sum_repr]

/-- **The comultiplication is induced by the universal coaction**: for a functional `γ` on
`F X`, the comultiplication of the generator `[X, γ, v]` is the image of `ρ v` under
`w ↦ [X, γ, w]` in the first factor, `Δ [X, γ, v] = ([X, γ, ·] ⊗ id) (ρ v)`. For `G = H` this
says that `w ↦ [X, γ, w]` is a morphism of right comodules from `G X` to `MatrixCoeff F G`. -/
theorem comul_mk_eq_rTensor_coactObj (F G H : Fibre R C) (X : C) (γ : Dual R (F.obj X))
    (v : H.obj X) :
    comul F G H (mk F H X γ v) =
      (of F G X ∘ₗ TensorProduct.mk R (Dual R (F.obj X)) (G.obj X) γ).rTensor (MatrixCoeff G H)
        (coactObj G H X v) := by
  rw [comul_mk (Free.chooseBasis R (G.obj X)) γ v,
    coactObj_apply (Free.chooseBasis R (G.obj X)) v]
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
    of_tmul]

/-- **Every module of a fibre is a right comodule** over the coalgebra of formal matrix
coefficients of that fibre, through the universal coaction `v ↦ ∑ i, eᵢ ⊗ [X, eᵢ*, v]`. It is a
definition and not a global instance, because the vertex `X` cannot be recovered from the module
`G X`. -/
@[instance_reducible]
noncomputable def rightComoduleObj (G : Fibre R C) (X : C) :
    RightComodule R (MatrixCoeff G G) (G.obj X) where
  coact := coactObj G G X
  coassoc := coactObj_coassoc G G G X
  lTensor_counit_comp_coact := coactObj_counit G X

/-- The universal coaction of a fibre on itself is injective: a vector is recovered from its
coaction with the counit. -/
theorem coactObj_injective (G : Fibre R C) (X : C) : Function.Injective (coactObj G G X) :=
  letI := rightComoduleObj G X
  RightComodule.coact_injective (R := R) (A := MatrixCoeff G G) (M := G.obj X)

end Laws

section Natural

variable (F G : Fibre R C) (M : Type*) [AddCommGroup M] [Module R M]

/-- The *natural families* of linear maps `τ X : G X → F X ⊗ M`: those with
`τ Y ∘ G f = (F f ⊗ id) ∘ τ X` for every arrow `f : X ⟶ Y`. They form a submodule of all
families. For `M = K` a commutative algebra, such a family is a morphism from the fibre `G` to the
fibre `F` after extending scalars to `K`. -/
def natural : Submodule R (∀ X : C, G.obj X →ₗ[R] F.obj X ⊗[R] M) where
  carrier := {τ | ∀ (X Y : C) (f : X ⟶ Y), τ Y ∘ₗ G.map f = (F.map f).rTensor M ∘ₗ τ X}
  add_mem' hτ hτ' X Y f := by
    simp only [Pi.add_apply, LinearMap.add_comp, LinearMap.comp_add, hτ X Y f, hτ' X Y f]
  zero_mem' X Y f := by simp
  smul_mem' r τ hτ X Y f := by
    simp only [Pi.smul_apply, LinearMap.smul_comp, LinearMap.comp_smul, hτ X Y f]

variable {F G M}

theorem mem_natural {τ : ∀ X : C, G.obj X →ₗ[R] F.obj X ⊗[R] M} :
    τ ∈ natural F G M ↔
      ∀ (X Y : C) (f : X ⟶ Y), τ Y ∘ₗ G.map f = (F.map f).rTensor M ∘ₗ τ X :=
  Iff.rfl

/-- A family of linear maps out of the coefficient spaces respects the relations of formal matrix
coefficients if and only if the corresponding family of maps `G X → F X ⊗ M` is natural. -/
theorem tensorLeftHomEquiv_mem_natural_iff
    {φ : ∀ X : C, Dual R (F.obj X) ⊗[R] G.obj X →ₗ[R] M} :
    (fun X => Coeff.tensorLeftHomEquiv R (F.obj X) (G.obj X) M (φ X)) ∈ natural F G M ↔
      φ ∈ compatible F G M :=
  forall₃_congr fun X Y f =>
    Coeff.tensorLeftHomEquiv_comp_eq_iff (F.map f) (G.map f) (φ X) (φ Y)

variable (F G) in
/-- The universal coaction is a natural family. -/
theorem coactObj_mem_natural : coactObj F G ∈ natural F G (MatrixCoeff F G) :=
  fun _ _ f => coactObj_map f

/-- Pushing a natural family forward along a linear map of the coefficient modules gives a
natural family. -/
theorem lTensor_comp_mem_natural {M' : Type*} [AddCommGroup M'] [Module R M'] (ψ : M →ₗ[R] M')
    {τ : ∀ X : C, G.obj X →ₗ[R] F.obj X ⊗[R] M} (hτ : τ ∈ natural F G M) :
    (fun X => ψ.lTensor (F.obj X) ∘ₗ τ X) ∈ natural F G M' := fun X Y f => by
  rw [LinearMap.comp_assoc, hτ X Y f, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

variable (F G M) in
/-- **The universal property of formal matrix coefficients, in terms of natural families.**
Linear maps `ψ : MatrixCoeff F G → M` are the same as natural families of linear maps
`τ X : G X → F X ⊗ M`. The family of `ψ` is `(id ⊗ ψ) ∘ ρ_X`, the push-forward of the universal
coaction, and the map of a family `τ` sends `[X, η, v]` to `(η ⊗ id) (τ X v)`. So the universal
coaction is the universal natural family. -/
noncomputable def homEquivNat : (MatrixCoeff F G →ₗ[R] M) ≃ₗ[R] natural F G M where
  toFun ψ := ⟨fun X => ψ.lTensor (F.obj X) ∘ₗ coactObj F G X,
    lTensor_comp_mem_natural ψ (coactObj_mem_natural F G)⟩
  map_add' ψ ψ' := Subtype.ext <| funext fun X => by
    simp only [LinearMap.lTensor_add, LinearMap.add_comp, Submodule.coe_add, Pi.add_apply]
  map_smul' r ψ := Subtype.ext <| funext fun X => by
    simp only [LinearMap.lTensor_smul, LinearMap.smul_comp, RingHom.id_apply, Submodule.coe_smul,
      Pi.smul_apply]
  invFun τ := lift (fun X => (Coeff.tensorLeftHomEquiv R (F.obj X) (G.obj X) M).symm (τ.1 X))
    (mem_compatible.mp <| tensorLeftHomEquiv_mem_natural_iff.mp <| by
      simpa only [LinearEquiv.apply_symm_apply] using τ.2)
  left_inv ψ := hom_ext fun X η v => by
    rw [lift_mk, Coeff.tensorLeftHomEquiv_symm_apply_tmul]
    exact (apply_mk_eq_coactObj ψ X η v).symm
  right_inv τ := Subtype.ext <| funext fun X => by
    refine (lTensor_comp_coactObj _ X).trans ((LinearEquiv.eq_symm_apply _).mp ?_)
    refine TensorProduct.ext' fun η v => ?_
    rw [LinearMap.comp_apply, of_tmul, lift_mk]

@[simp]
theorem homEquivNat_apply_coe (ψ : MatrixCoeff F G →ₗ[R] M) (X : C) :
    (homEquivNat F G M ψ : ∀ X : C, G.obj X →ₗ[R] F.obj X ⊗[R] M) X =
      ψ.lTensor (F.obj X) ∘ₗ coactObj F G X :=
  rfl

/-- The family of a linear map `ψ` in an arbitrary finite basis `(bᵢ)` of `F X`:
`v ↦ ∑ i, bᵢ ⊗ ψ [X, bᵢ*, v]`. -/
theorem homEquivNat_apply_apply {X : C} {ι : Type*} [Fintype ι] (b : Basis ι R (F.obj X))
    (ψ : MatrixCoeff F G →ₗ[R] M) (v : G.obj X) :
    (homEquivNat F G M ψ : ∀ X : C, G.obj X →ₗ[R] F.obj X ⊗[R] M) X v =
      ∑ i, b i ⊗ₜ[R] ψ (mk F G X (b.coord i) v) := by
  rw [homEquivNat_apply_coe, LinearMap.comp_apply, coactObj_apply b v]
  simp only [map_sum, LinearMap.lTensor_tmul]

/-- The linear map attached to a natural family `τ` pushes the universal coaction forward to
`τ`: `(id ⊗ ψ) ∘ ρ_X = τ X`. -/
@[simp]
theorem lTensor_homEquivNat_symm_comp_coactObj (τ : natural F G M) (X : C) :
    ((homEquivNat F G M).symm τ).lTensor (F.obj X) ∘ₗ coactObj F G X =
      (τ : ∀ X : C, G.obj X →ₗ[R] F.obj X ⊗[R] M) X :=
  congrFun (congrArg Subtype.val ((homEquivNat F G M).apply_symm_apply τ)) X

/-- The linear map attached to a natural family `τ` sends the generator `[X, η, v]` to
`(η ⊗ id) (τ X v)`. -/
@[simp]
theorem homEquivNat_symm_apply_mk (τ : natural F G M) (X : C) (η : Dual R (F.obj X))
    (v : G.obj X) :
    (homEquivNat F G M).symm τ (mk F G X η v) =
      TensorProduct.lid R M (η.rTensor M ((τ : ∀ X : C, G.obj X →ₗ[R] F.obj X ⊗[R] M) X v)) := by
  rw [apply_mk_eq_coactObj, ← lTensor_homEquivNat_symm_comp_coactObj τ X, LinearMap.comp_apply]

/-- The universal coaction corresponds to the identity of the formal matrix coefficients. -/
theorem homEquivNat_id :
    homEquivNat F G (MatrixCoeff F G) LinearMap.id = ⟨coactObj F G, coactObj_mem_natural F G⟩ :=
  Subtype.ext <| funext fun X => by
    rw [homEquivNat_apply_coe, LinearMap.lTensor_id, LinearMap.id_comp]

end Natural

end MatrixCoeff

namespace Comparison

open MatrixCoeff

variable {F G : Fibre R C} {K : Type*} [AddCommGroup K] [Module R K]

/-- **The comparison homomorphism** of a comparison `c` at a vertex: the linear map
`G X → F X ⊗ K` sending `v` to `∑ i, eᵢ ⊗ ⟨eᵢ*, v⟩` for a basis `(eᵢ)` of `F X`. For the Betti and
de Rham fibres and `K = ℂ` it is the comparison map from de Rham to Betti cohomology with complex
coefficients. It is the natural family attached to the period map of `c`. -/
noncomputable def hom (c : Comparison F G K) (X : C) : G.obj X →ₗ[R] F.obj X ⊗[R] K :=
  c.per.lTensor (F.obj X) ∘ₗ coactObj F G X

/-- The comparison homomorphism in an arbitrary finite basis `(bᵢ)` of `F X`: the coefficients
of the image of `v` are the periods `⟨bᵢ*, v⟩`. -/
theorem hom_apply (c : Comparison F G K) {X : C} {ι : Type*} [Fintype ι]
    (b : Basis ι R (F.obj X)) (v : G.obj X) :
    c.hom X v = ∑ i, b i ⊗ₜ[R] c.pairing X (b.coord i) v := by
  rw [hom, LinearMap.comp_apply, coactObj_apply b v]
  simp only [map_sum, LinearMap.lTensor_tmul, per_mk]

/-- The comparison homomorphism is natural: `hom Y ∘ G f = (F f ⊗ id) ∘ hom X`. -/
theorem hom_map (c : Comparison F G K) {X Y : C} (f : X ⟶ Y) :
    c.hom Y ∘ₗ G.map f = (F.map f).rTensor K ∘ₗ c.hom X :=
  (homEquivNat F G K c.per).2 X Y f

/-- **The pairing of a comparison is the matrix coefficient of its comparison homomorphism**:
`⟨γ, v⟩ = (γ ⊗ id) (hom v)`, read in `K` through `R ⊗ K ≃ K`. -/
theorem pairing_eq_lid_rTensor_hom (c : Comparison F G K) (X : C) (γ : Dual R (F.obj X))
    (v : G.obj X) :
    c.pairing X γ v = TensorProduct.lid R K (γ.rTensor K (c.hom X v)) := by
  rw [← per_mk, apply_mk_eq_coactObj c.per X γ v, hom, LinearMap.comp_apply]

/-- **A comparison is the same as a natural family of linear maps `G X → F X ⊗ K`**, namely its
comparison homomorphisms. This combines `Comparison.perEquiv` with
`MatrixCoeff.homEquivNat`. -/
noncomputable def homEquiv : Comparison F G K ≃ natural F G K :=
  perEquiv.trans (homEquivNat F G K).toEquiv

@[simp]
theorem homEquiv_apply_coe (c : Comparison F G K) (X : C) :
    (homEquiv c : ∀ X : C, G.obj X →ₗ[R] F.obj X ⊗[R] K) X = c.hom X :=
  rfl

/-- The comparison attached to a natural family `τ` has pairing `⟨γ, v⟩ = (γ ⊗ id) (τ X v)`. -/
@[simp]
theorem homEquiv_symm_pairing (τ : natural F G K) (X : C) (γ : Dual R (F.obj X)) (v : G.obj X) :
    (homEquiv.symm τ).pairing X γ v =
      TensorProduct.lid R K (γ.rTensor K ((τ : ∀ X : C, G.obj X →ₗ[R] F.obj X ⊗[R] K) X v)) :=
  homEquivNat_symm_apply_mk τ X γ v

/-- The comparison homomorphism of the comparison attached to a natural family `τ` is `τ`. -/
@[simp]
theorem hom_homEquiv_symm (τ : natural F G K) (X : C) :
    (homEquiv.symm τ).hom X = (τ : ∀ X : C, G.obj X →ₗ[R] F.obj X ⊗[R] K) X :=
  congrFun (congrArg Subtype.val (homEquiv.apply_symm_apply τ)) X

/-- Two comparisons with the same comparison homomorphisms are equal. -/
theorem ext_hom {c d : Comparison F G K} (h : ∀ X : C, c.hom X = d.hom X) : c = d :=
  homEquiv.injective (Subtype.ext (funext h))

end Comparison

end MotivicCoaction
