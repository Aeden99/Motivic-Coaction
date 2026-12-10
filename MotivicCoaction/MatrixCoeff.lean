/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Coeff
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Combinatorics.Quiver.Basic

/-!
# Formal matrix coefficients between two fibres, and their coaction

Let `C` be a quiver (in the applications: a category of motives, or of realizations) and let `F`,
`G` be two *fibres* on it: each attaches a finite free `R`-module to every vertex and a linear map
to every arrow. Think of `F` as the Betti fibre functor and of `G` as the de Rham one.

The module `MatrixCoeff F G` is spanned by generators

`[X, γ, v]`   with `X : C`, `γ : (F X)*`, `v : G X`,

bilinear in `(γ, v)`, subject to one relation for each arrow `f : X ⟶ Y`:

`[X, γ ∘ F f, v] = [Y, γ, G f v]`.

This is the coend `∫^X (F X)* ⊗ G X`. When `C` is a Tannakian category and `F = ω_B`,
`G = ω_dR` are its Betti and de Rham fibre functors, `MatrixCoeff F G` is the space underlying the
ring of motivic periods `𝒫^𝔪` and `MatrixCoeff G G` the one underlying the Hopf algebra of
de Rham periods `𝒫^𝔡𝔯` (F. Brown, *Notes on motivic periods*, §2).

For three fibres there is a comultiplication

`comul F G H : MatrixCoeff F H → MatrixCoeff F G ⊗ MatrixCoeff G H`,
`[X, γ, v] ↦ ∑ i, [X, γ, eᵢ] ⊗ [X, eᵢ*, v]`     (`eᵢ` a basis of `G X`),

and for one fibre a counit `[X, γ, v] ↦ γ v`. This file constructs them, proves that they are well
defined on the quotient, and proves coassociativity and the counit identities in full generality
(four, respectively two, fibres). The special cases are:

* `MatrixCoeff F F` is a coalgebra (`MatrixCoeff.instCoalgebra`);
* `MatrixCoeff F G` is a right comodule over `MatrixCoeff G G` and a left comodule over
  `MatrixCoeff F F`, and the two coactions commute. With `F = ω_B`, `G = ω_dR` the right coaction
  is the **motivic coaction** `Δ : 𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯`.

Nothing here uses identities or composition in `C`, so a quiver suffices. The construction needs
only that the middle fibre takes finite free values.

## Main definitions

* `MotivicCoaction.Fibre`: a family of finite free modules on a quiver.
* `MotivicCoaction.MatrixCoeff`: the module of formal matrix coefficients.
* `MotivicCoaction.MatrixCoeff.mk`: the generator `[X, γ, v]`.
* `MotivicCoaction.MatrixCoeff.lift`: the universal property, and
  `MotivicCoaction.MatrixCoeff.liftEquiv`, the same as a linear equivalence.
* `MotivicCoaction.MatrixCoeff.induction_on`: every element is a sum of generators.
* `MotivicCoaction.MatrixCoeff.comul`, `MotivicCoaction.MatrixCoeff.counit`.

## Main statements

* `MotivicCoaction.MatrixCoeff.mk_comp`: the defining relation.
* `MotivicCoaction.MatrixCoeff.comul_mk`: the coaction formula, in any finite basis.
* `MotivicCoaction.MatrixCoeff.comul_coassoc`: coassociativity for four fibres.
* `MotivicCoaction.MatrixCoeff.rTensor_counit_comp_comul`,
  `MotivicCoaction.MatrixCoeff.lTensor_counit_comp_comul`: the counit identities.
-/

@[expose] public section

open scoped TensorProduct DirectSum

open Module

namespace MotivicCoaction

/-- A *fibre* on a quiver `C` with values in finite free `R`-modules: a module `obj X` for every
vertex `X` and a linear map `map f : obj X → obj Y` for every arrow `f : X ⟶ Y`. No functoriality
is required, because the constructions below do not use it; a functor from a category to finite
free modules is the main example. -/
structure Fibre (R : Type*) [CommRing R] (C : Type*) [Quiver C] where
  /-- The module attached to a vertex. -/
  obj : C → Type*
  [addCommGroup : ∀ X, AddCommGroup (obj X)]
  [module : ∀ X, Module R (obj X)]
  [free : ∀ X, Module.Free R (obj X)]
  [finite : ∀ X, Module.Finite R (obj X)]
  /-- The linear map attached to an arrow. -/
  map : ∀ {X Y : C}, (X ⟶ Y) → (obj X →ₗ[R] obj Y)

attribute [instance] Fibre.addCommGroup Fibre.module Fibre.free Fibre.finite

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]

namespace MatrixCoeff

variable (F G : Fibre R C)

/-- The direct sum of the coefficient spaces `(F X)* ⊗ G X` over all vertices, before the
relations coming from arrows are imposed. -/
abbrev Pre : Type _ :=
  ⨁ X : C, Dual R (F.obj X) ⊗[R] G.obj X

open Classical in
/-- The submodule of relations: for every arrow `f : X ⟶ Y`, functional `γ` on `F Y` and vector
`v` of `G X`, the difference of `(γ ∘ F f) ⊗ v` at `X` and `γ ⊗ G f v` at `Y`. -/
noncomputable def rel : Submodule R (Pre F G) :=
  Submodule.span R
    {x | ∃ (X Y : C) (f : X ⟶ Y) (γ : Dual R (F.obj Y)) (v : G.obj X),
      x = DirectSum.lof R C (fun X => Dual R (F.obj X) ⊗[R] G.obj X) X
            ((γ ∘ₗ F.map f) ⊗ₜ[R] v) -
          DirectSum.lof R C (fun X => Dual R (F.obj X) ⊗[R] G.obj X) Y
            (γ ⊗ₜ[R] G.map f v)}

end MatrixCoeff

/-- The module of formal matrix coefficients between the fibres `F` and `G`: generators `[X, γ, v]`,
bilinear in `γ : (F X)*` and `v : G X`, modulo `[X, γ ∘ F f, v] = [Y, γ, G f v]` for every arrow
`f : X ⟶ Y`. -/
def MatrixCoeff (F G : Fibre R C) : Type _ :=
  MatrixCoeff.Pre F G ⧸ MatrixCoeff.rel F G

namespace MatrixCoeff

section Definition

variable (F G : Fibre R C)

noncomputable instance : AddCommGroup (MatrixCoeff F G) :=
  inferInstanceAs (AddCommGroup (Pre F G ⧸ rel F G))

noncomputable instance : Module R (MatrixCoeff F G) :=
  inferInstanceAs (Module R (Pre F G ⧸ rel F G))

open Classical in
/-- The map from the coefficient space at the vertex `X` to the formal matrix coefficients. -/
noncomputable def of (X : C) : Dual R (F.obj X) ⊗[R] G.obj X →ₗ[R] MatrixCoeff F G :=
  (rel F G).mkQ ∘ₗ DirectSum.lof R C (fun X => Dual R (F.obj X) ⊗[R] G.obj X) X

/-- The generator `[X, γ, v]`: the formal matrix coefficient of the vertex `X` attached to a
functional `γ` on `F X` and a vector `v` of `G X`. -/
noncomputable def mk (X : C) (γ : Dual R (F.obj X)) (v : G.obj X) : MatrixCoeff F G :=
  of F G X (γ ⊗ₜ[R] v)

variable {F G}

theorem of_tmul (X : C) (γ : Dual R (F.obj X)) (v : G.obj X) :
    of F G X (γ ⊗ₜ[R] v) = mk F G X γ v :=
  rfl

/-- **The defining relation** of formal matrix coefficients: a morphism can be moved from the
functional to the vector. -/
theorem mk_comp {X Y : C} (f : X ⟶ Y) (γ : Dual R (F.obj Y)) (v : G.obj X) :
    mk F G X (γ ∘ₗ F.map f) v = mk F G Y γ (G.map f v) := by
  classical
  exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨X, Y, f, γ, v, rfl⟩)

theorem mk_add_left (X : C) (γ γ' : Dual R (F.obj X)) (v : G.obj X) :
    mk F G X (γ + γ') v = mk F G X γ v + mk F G X γ' v := by
  simp [mk, TensorProduct.add_tmul]

theorem mk_add_right (X : C) (γ : Dual R (F.obj X)) (v v' : G.obj X) :
    mk F G X γ (v + v') = mk F G X γ v + mk F G X γ v' := by
  simp [mk, TensorProduct.tmul_add]

theorem mk_smul_left (X : C) (r : R) (γ : Dual R (F.obj X)) (v : G.obj X) :
    mk F G X (r • γ) v = r • mk F G X γ v := by
  rw [mk, mk, ← TensorProduct.smul_tmul', map_smul]

theorem mk_smul_right (X : C) (r : R) (γ : Dual R (F.obj X)) (v : G.obj X) :
    mk F G X γ (r • v) = r • mk F G X γ v := by
  simp [mk]

@[simp]
theorem mk_zero_left (X : C) (v : G.obj X) : mk F G X 0 v = 0 := by
  simp [mk]

@[simp]
theorem mk_zero_right (X : C) (γ : Dual R (F.obj X)) : mk F G X γ 0 = 0 := by
  simp [mk]

/-- A generator is additive in its functional, for finite sums. -/
theorem mk_sum_left {X : C} {ι : Type*} (s : Finset ι) (γ : ι → Dual R (F.obj X))
    (v : G.obj X) : mk F G X (∑ i ∈ s, γ i) v = ∑ i ∈ s, mk F G X (γ i) v := by
  simp only [mk, TensorProduct.sum_tmul, map_sum]

/-- A generator is additive in its vector, for finite sums. -/
theorem mk_sum_right {X : C} {ι : Type*} (s : Finset ι) (γ : Dual R (F.obj X))
    (v : ι → G.obj X) : mk F G X γ (∑ i ∈ s, v i) = ∑ i ∈ s, mk F G X γ (v i) := by
  simp only [mk, TensorProduct.tmul_sum, map_sum]

/-- A functional is determined by its values on a basis: `∑ i, γ (bᵢ) • [X, bᵢ*, v] = [X, γ, v]`.
-/
theorem sum_smul_mk_coord {X : C} {ι : Type*} [Fintype ι] (b : Basis ι R (F.obj X))
    (γ : Dual R (F.obj X)) (v : G.obj X) :
    ∑ i, γ (b i) • mk F G X (b.coord i) v = mk F G X γ v := by
  simp only [mk, ← map_smul, ← map_sum, TensorProduct.smul_tmul', sum_coord_smul_tmul]

/-- A vector is determined by its coordinates: `∑ i, bᵢ* (v) • [X, γ, bᵢ] = [X, γ, v]`. -/
theorem sum_coord_smul_mk {X : C} {ι : Type*} [Fintype ι] (b : Basis ι R (G.obj X))
    (γ : Dual R (F.obj X)) (v : G.obj X) :
    ∑ i, b.coord i v • mk F G X γ (b i) = mk F G X γ v := by
  simp only [mk, ← map_smul, ← map_sum, ← TensorProduct.tmul_smul, sum_tmul_coord_smul]

end Definition

section Lift

variable {F G : Fibre R C} {P : Type*} [AddCommGroup P] [Module R P]

open Classical in
/-- **The universal property** of formal matrix coefficients: a family of linear maps out of the
coefficient spaces that respects the relation `[X, γ ∘ F f, v] = [Y, γ, G f v]` descends to
`MatrixCoeff F G`. -/
noncomputable def lift (φ : ∀ X : C, Dual R (F.obj X) ⊗[R] G.obj X →ₗ[R] P)
    (hφ : ∀ (X Y : C) (f : X ⟶ Y) (γ : Dual R (F.obj Y)) (v : G.obj X),
      φ X ((γ ∘ₗ F.map f) ⊗ₜ[R] v) = φ Y (γ ⊗ₜ[R] G.map f v)) :
    MatrixCoeff F G →ₗ[R] P :=
  (rel F G).liftQ (DirectSum.toModule R C P φ) <| by
    rw [rel, Submodule.span_le]
    rintro _ ⟨X, Y, f, γ, v, rfl⟩
    simp [hφ X Y f γ v]

@[simp]
theorem lift_of (φ : ∀ X : C, Dual R (F.obj X) ⊗[R] G.obj X →ₗ[R] P)
    (hφ : ∀ (X Y : C) (f : X ⟶ Y) (γ : Dual R (F.obj Y)) (v : G.obj X),
      φ X ((γ ∘ₗ F.map f) ⊗ₜ[R] v) = φ Y (γ ⊗ₜ[R] G.map f v))
    (X : C) (x : Dual R (F.obj X) ⊗[R] G.obj X) :
    lift φ hφ (of F G X x) = φ X x := by
  classical
  change DirectSum.toModule R C P φ (DirectSum.lof R C _ X x) = φ X x
  rw [DirectSum.toModule_lof]

@[simp]
theorem lift_mk (φ : ∀ X : C, Dual R (F.obj X) ⊗[R] G.obj X →ₗ[R] P)
    (hφ : ∀ (X Y : C) (f : X ⟶ Y) (γ : Dual R (F.obj Y)) (v : G.obj X),
      φ X ((γ ∘ₗ F.map f) ⊗ₜ[R] v) = φ Y (γ ⊗ₜ[R] G.map f v))
    (X : C) (γ : Dual R (F.obj X)) (v : G.obj X) :
    lift φ hφ (mk F G X γ v) = φ X (γ ⊗ₜ[R] v) :=
  lift_of φ hφ X _

/-- Two linear maps out of the formal matrix coefficients agree if they agree on the generators
`[X, γ, v]`. -/
theorem hom_ext {φ ψ : MatrixCoeff F G →ₗ[R] P}
    (h : ∀ (X : C) (γ : Dual R (F.obj X)) (v : G.obj X),
      φ (mk F G X γ v) = ψ (mk F G X γ v)) : φ = ψ := by
  classical
  apply Submodule.linearMap_qext
  apply DirectSum.linearMap_ext
  intro X
  apply TensorProduct.ext'
  intro γ v
  exact h X γ v

/-- Every formal matrix coefficient is a finite sum of generators `[X, γ, v]`: to prove a property
of all elements it is enough to prove it for zero, for generators, and for sums. -/
@[elab_as_elim]
theorem induction_on {motive : MatrixCoeff F G → Prop} (x : MatrixCoeff F G)
    (zero : motive 0) (mk : ∀ (X : C) (γ : Dual R (F.obj X)) (v : G.obj X), motive (mk F G X γ v))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  classical
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (rel F G) x
  induction y using DirectSum.induction_on with
  | zero => exact zero
  | of X t =>
    induction t using TensorProduct.inductionOn with
    | tmul γ v => exact mk X γ v
    | add a b ha hb =>
      rw [map_add, map_add]
      exact add _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add _ _ ha hb

variable (F G P) in
/-- The families of linear maps out of the coefficient spaces that respect the relation attached
to every arrow. They form a submodule of all families. -/
def compatible : Submodule R (∀ X : C, Dual R (F.obj X) ⊗[R] G.obj X →ₗ[R] P) where
  carrier := {φ | ∀ (X Y : C) (f : X ⟶ Y) (γ : Dual R (F.obj Y)) (v : G.obj X),
    φ X ((γ ∘ₗ F.map f) ⊗ₜ[R] v) = φ Y (γ ⊗ₜ[R] G.map f v)}
  add_mem' hφ hψ X Y f γ v := by
    simp only [Pi.add_apply, LinearMap.add_apply, hφ X Y f γ v, hψ X Y f γ v]
  zero_mem' X Y f γ v := by simp
  smul_mem' r φ hφ X Y f γ v := by
    simp only [Pi.smul_apply, LinearMap.smul_apply, hφ X Y f γ v]

theorem mem_compatible {φ : ∀ X : C, Dual R (F.obj X) ⊗[R] G.obj X →ₗ[R] P} :
    φ ∈ compatible F G P ↔ ∀ (X Y : C) (f : X ⟶ Y) (γ : Dual R (F.obj Y)) (v : G.obj X),
      φ X ((γ ∘ₗ F.map f) ⊗ₜ[R] v) = φ Y (γ ⊗ₜ[R] G.map f v) :=
  Iff.rfl

variable (F G P) in
/-- **The universal property as a linear equivalence**: linear maps out of the formal matrix
coefficients are the same as compatible families of linear maps out of the coefficient spaces.
The linearity in the family is what allows bilinear maps, such as a product, to be defined by
two successive applications of the universal property. -/
noncomputable def liftEquiv : compatible F G P ≃ₗ[R] (MatrixCoeff F G →ₗ[R] P) where
  toFun φ := lift φ.1 (mem_compatible.mp φ.2)
  map_add' φ ψ := hom_ext fun X γ v => by simp
  map_smul' r φ := hom_ext fun X γ v => by simp
  invFun ψ := ⟨fun X => ψ ∘ₗ of F G X, mem_compatible.mpr fun X Y f γ v => by
    simp only [LinearMap.comp_apply, of_tmul, mk_comp f γ v]⟩
  left_inv φ := Subtype.ext <| funext fun X => TensorProduct.ext' fun γ v => by simp [of_tmul]
  right_inv ψ := hom_ext fun X γ v => by simp [of_tmul]

@[simp]
theorem liftEquiv_apply_mk (φ : compatible F G P) (X : C) (γ : Dual R (F.obj X)) (v : G.obj X) :
    liftEquiv F G P φ (mk F G X γ v) = φ.1 X (γ ⊗ₜ[R] v) :=
  lift_mk φ.1 (mem_compatible.mp φ.2) X γ v

@[simp]
theorem liftEquiv_symm_apply (ψ : MatrixCoeff F G →ₗ[R] P) (X : C) (γ : Dual R (F.obj X))
    (v : G.obj X) : ((liftEquiv F G P).symm ψ).1 X (γ ⊗ₜ[R] v) = ψ (mk F G X γ v) :=
  rfl

end Lift

section Comul

variable (F G H : Fibre R C)

/-- **The comultiplication** `MatrixCoeff F H → MatrixCoeff F G ⊗ MatrixCoeff G H` through a
middle fibre `G`, given on generators by `[X, γ, v] ↦ ∑ i, [X, γ, eᵢ] ⊗ [X, eᵢ*, v]` for a basis
`(eᵢ)` of `G X`. That it respects the relations is the dinaturality of the coevaluation. -/
noncomputable def comul : MatrixCoeff F H →ₗ[R] MatrixCoeff F G ⊗[R] MatrixCoeff G H :=
  lift (fun X => TensorProduct.map (of F G X) (of G H X) ∘ₗ Coeff.comul (G.obj X)) <| by
    intro X Y f γ v
    have key := congrArg
      (TensorProduct.map (of F G Y ∘ₗ TensorProduct.mk R (Dual R (F.obj Y)) (G.obj Y) γ)
        (of G H X ∘ₗ (TensorProduct.mk R (Dual R (G.obj X)) (H.obj X)).flip v))
      (sum_map_tmul_coord (Free.chooseBasis R (G.obj X)) (Free.chooseBasis R (G.obj Y))
        (G.map f))
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
      LinearMap.flip_apply, of_tmul] at key
    simp only [LinearMap.comp_apply]
    rw [Coeff.comul_tmul (Free.chooseBasis R (G.obj X)) (γ ∘ₗ F.map f) v,
      Coeff.comul_tmul (Free.chooseBasis R (G.obj Y)) γ (H.map f v)]
    simp only [map_sum, TensorProduct.map_tmul, of_tmul, mk_comp f γ, ← mk_comp f _ v]
    exact key

variable {F G H}

/-- **The coaction formula**: in any finite basis `(bᵢ)` of the middle module `G X`,
`Δ [X, γ, v] = ∑ i, [X, γ, bᵢ] ⊗ [X, bᵢ*, v]`. With `F` Betti and `G = H` de Rham this is the
motivic coaction on a matrix coefficient. -/
theorem comul_mk {X : C} {ι : Type*} [Fintype ι] (b : Basis ι R (G.obj X))
    (γ : Dual R (F.obj X)) (v : H.obj X) :
    comul F G H (mk F H X γ v) = ∑ i, mk F G X γ (b i) ⊗ₜ[R] mk G H X (b.coord i) v := by
  simp [comul, Coeff.comul_tmul b, map_sum, of_tmul]

variable (F) in
/-- **The counit** `MatrixCoeff F F → R`, given on generators by `[X, γ, v] ↦ γ v`. -/
noncomputable def counit : MatrixCoeff F F →ₗ[R] R :=
  lift (fun _ => Coeff.eval) <| by
    intro X Y f γ v
    simp

@[simp]
theorem counit_mk (X : C) (γ : Dual R (F.obj X)) (v : F.obj X) :
    counit F (mk F F X γ v) = γ v := by
  simp [counit]

end Comul

section Laws

variable (F G H K : Fibre R C)

/-- **Coassociativity** of the comultiplication of formal matrix coefficients, for four fibres. -/
theorem comul_coassoc :
    (TensorProduct.assoc R (MatrixCoeff F G) (MatrixCoeff G H) (MatrixCoeff H K)).toLinearMap ∘ₗ
        (comul F G H).rTensor (MatrixCoeff H K) ∘ₗ comul F H K =
      (comul G H K).lTensor (MatrixCoeff F G) ∘ₗ comul F G K := by
  refine hom_ext fun X γ v => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    comul_mk (Free.chooseBasis R (G.obj X)), comul_mk (Free.chooseBasis R (H.obj X)), map_sum,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  exact Finset.sum_comm

/-- **Left counit identity**: `(ε ⊗ id) ∘ Δ = id`, up to the identification `R ⊗ M ≅ M`. -/
theorem rTensor_counit_comp_comul :
    (counit F).rTensor (MatrixCoeff F G) ∘ₗ comul F F G =
      TensorProduct.mk R R (MatrixCoeff F G) 1 := by
  refine hom_ext fun X γ v => ?_
  simp only [LinearMap.comp_apply, comul_mk (Free.chooseBasis R (F.obj X)), map_sum,
    LinearMap.rTensor_tmul, counit_mk, TensorProduct.mk_apply]
  calc ∑ i, γ (Free.chooseBasis R (F.obj X) i) ⊗ₜ[R]
        mk F G X ((Free.chooseBasis R (F.obj X)).coord i) v
      = ∑ i, (1 : R) ⊗ₜ[R] (γ (Free.chooseBasis R (F.obj X) i) •
          mk F G X ((Free.chooseBasis R (F.obj X)).coord i) v) :=
        Finset.sum_congr rfl fun i _ => tmul_eq_one_tmul_smul _ _
    _ = (1 : R) ⊗ₜ[R] mk F G X γ v := by
        rw [← TensorProduct.tmul_sum, sum_smul_mk_coord]

/-- **Right counit identity**: `(id ⊗ ε) ∘ Δ = id`, up to the identification `M ⊗ R ≅ M`. -/
theorem lTensor_counit_comp_comul :
    (counit G).lTensor (MatrixCoeff F G) ∘ₗ comul F G G =
      (TensorProduct.mk R (MatrixCoeff F G) R).flip 1 := by
  refine hom_ext fun X γ v => ?_
  simp only [LinearMap.comp_apply, comul_mk (Free.chooseBasis R (G.obj X)), map_sum,
    LinearMap.lTensor_tmul, counit_mk, LinearMap.flip_apply, TensorProduct.mk_apply]
  calc ∑ i, mk F G X γ (Free.chooseBasis R (G.obj X) i) ⊗ₜ[R]
        (Free.chooseBasis R (G.obj X)).coord i v
      = ∑ i, ((Free.chooseBasis R (G.obj X)).coord i v •
          mk F G X γ (Free.chooseBasis R (G.obj X) i)) ⊗ₜ[R] (1 : R) :=
        Finset.sum_congr rfl fun i _ => tmul_eq_smul_tmul_one _ _
    _ = mk F G X γ v ⊗ₜ[R] (1 : R) := by
        rw [← TensorProduct.sum_tmul, sum_coord_smul_mk]

end Laws

/-- **The coalgebra of formal matrix coefficients of one fibre.** For `F = ω_dR` on a Tannakian
category this is the coalgebra underlying the Hopf algebra `𝒫^𝔡𝔯` of de Rham periods. -/
noncomputable instance instCoalgebra (F : Fibre R C) : Coalgebra R (MatrixCoeff F F) where
  comul := comul F F F
  counit := counit F
  coassoc := comul_coassoc F F F F
  rTensor_counit_comp_comul := rTensor_counit_comp_comul F F
  lTensor_counit_comp_comul := lTensor_counit_comp_comul F F

theorem coalgebra_comul (F : Fibre R C) :
    (Coalgebra.comul : MatrixCoeff F F →ₗ[R] _) = comul F F F :=
  rfl

theorem coalgebra_counit (F : Fibre R C) :
    (Coalgebra.counit : MatrixCoeff F F →ₗ[R] R) = counit F :=
  rfl

end MatrixCoeff

end MotivicCoaction
