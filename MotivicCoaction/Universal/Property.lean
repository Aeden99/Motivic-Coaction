/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Functoriality
public import MotivicCoaction.Universal.Coaction
public import Mathlib.RingTheory.Coalgebra.Hom

/-!
# The universal property of the coalgebra of formal matrix coefficients

Let `G` be a fibre on a quiver `C` and let `A = MatrixCoeff G G` be its coalgebra of formal matrix
coefficients. By `MotivicCoaction.Universal.Coaction` the coalgebra `A` coacts on the fibre: every
module `G X` is a right `A`-comodule through `ρ_X v = ∑ i, eᵢ ⊗ [X, eᵢ*, v]`, and every arrow of
the quiver acts by a morphism of comodules.

This file proves that `A` is universal with this property. A *coaction* of an `R`-coalgebra `B` on
the fibre `G` (`FibreCoaction G B`) is a right `B`-comodule structure `σ_X : G X → G X ⊗ B` on
every module of the fibre such that every arrow acts by a morphism of comodules. Then:

* there is exactly one homomorphism of coalgebras `φ : A → B` with `(id ⊗ φ) ∘ ρ_X = σ_X` for all
  vertices `X` (`FibreCoaction.existsUnique_classify`);
* it is given on generators by the matrix coefficients of `σ`,
  `φ [X, η, v] = (η ⊗ id) (σ_X v)` (`FibreCoaction.classify_mk`);
* coactions of `B` on `G` are in bijection with homomorphisms of coalgebras `A → B`
  (`FibreCoaction.equivCoalgHom`).

The proof has no computation with bases left in it. A linear map `φ : A → B` is determined by the
family `(id ⊗ φ) ∘ ρ_X` (`MatrixCoeff.hom_ext_coactObj`), so the two identities that make `φ` a
homomorphism of coalgebras can be checked after pushing the universal coaction forward. There
they become the counitality and the coassociativity of `σ`, because `ρ` is itself counital and
coassociative. The same argument shows that a linear map carrying `ρ` to `σ` is automatically a
homomorphism of coalgebras (`FibreCoaction.counit_comp_of_spec`,
`FibreCoaction.map_comp_comul_of_spec`).

Over a field and for a finite diagram this is the dual of the statement that the algebra of
endomorphisms of a representation is the universal algebra acting on it. It is the algebraic core
of Tannakian reconstruction and of Nori's construction of the diagram category as comodules over
the coalgebra of the diagram. No category of comodules is constructed here.

The last section applies the universal property to a prefunctor `Φ : C ⥤q D` and a fibre `G` on
`D`. The coalgebra `MatrixCoeff G G` coacts on the restriction of `G` to `C`, and the classifying
homomorphism of this coaction is the map `MatrixCoeff.map Φ G G` of
`MotivicCoaction.Functoriality`, which is therefore a homomorphism of coalgebras
(`MatrixCoeff.mapCoalgHom`, `FibreCoaction.classify_comap_universal`).

## Main definitions

* `MotivicCoaction.FibreCoaction`: a coaction of a coalgebra on a fibre.
* `MotivicCoaction.FibreCoaction.universal`: the universal coaction, of `MatrixCoeff G G`.
* `MotivicCoaction.FibreCoaction.map`: the push-forward of a coaction along a homomorphism of
  coalgebras.
* `MotivicCoaction.FibreCoaction.classify`: the classifying homomorphism `MatrixCoeff G G → B` of
  a coaction of `B`.
* `MotivicCoaction.FibreCoaction.ofCoalgHom`: the coaction induced by a homomorphism of coalgebras
  `MatrixCoeff G G → B`.
* `MotivicCoaction.FibreCoaction.equivCoalgHom`: the bijection between the two.
* `MotivicCoaction.FibreCoaction.comap`: the restriction of a coaction along a prefunctor, and
  `MotivicCoaction.MatrixCoeff.mapCoalgHom`: the homomorphism of coalgebras induced by a
  prefunctor.

## Main statements

* `MotivicCoaction.FibreCoaction.classify_mk`: the classifying homomorphism on generators.
* `MotivicCoaction.FibreCoaction.classify_spec`: it carries the universal coaction to the given
  one.
* `MotivicCoaction.FibreCoaction.classify_unique`: it is the only homomorphism of coalgebras that
  does, and `MotivicCoaction.FibreCoaction.eq_classify_of_spec`: even the only linear map.
* `MotivicCoaction.FibreCoaction.existsUnique_classify`: existence and uniqueness in one
  statement.
* `MotivicCoaction.FibreCoaction.classify_map`: the classifying homomorphism is natural in the
  coalgebra.
* `MotivicCoaction.FibreCoaction.classify_comap`,
  `MotivicCoaction.FibreCoaction.classify_comap_universal`: it is compatible with restriction
  along a prefunctor, and recovers the map induced by the prefunctor.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]

/-- A *coaction* of an `R`-coalgebra `B` on a fibre `G`: a right `B`-comodule structure
`coact X : G X → G X ⊗ B` on the module at every vertex, such that every arrow of the quiver acts
by a morphism of comodules. -/
structure FibreCoaction (G : Fibre R C) (B : Type*) [AddCommGroup B] [Module R B]
    [Coalgebra R B] where
  /-- The coaction `G X → G X ⊗ B` at a vertex. -/
  coact : ∀ X : C, G.obj X →ₗ[R] G.obj X ⊗[R] B
  /-- Coassociativity at every vertex: coacting twice is the same as coacting once and
  comultiplying. -/
  coassoc : ∀ X : C, (TensorProduct.assoc R (G.obj X) B B).toLinearMap ∘ₗ
      (coact X).rTensor B ∘ₗ coact X =
    (Coalgebra.comul (R := R) (A := B)).lTensor (G.obj X) ∘ₗ coact X
  /-- Counitality at every vertex: coacting and applying the counit is the identity. -/
  counit : ∀ X : C, (Coalgebra.counit (R := R) (A := B)).lTensor (G.obj X) ∘ₗ coact X =
    (TensorProduct.mk R (G.obj X) R).flip 1
  /-- Every arrow `f : X ⟶ Y` acts by a morphism of comodules:
  `coact Y ∘ G f = (G f ⊗ id) ∘ coact X`. -/
  map_comp : ∀ {X Y : C} (f : X ⟶ Y), coact Y ∘ₗ G.map f = (G.map f).rTensor B ∘ₗ coact X

namespace FibreCoaction

open MatrixCoeff

variable {G : Fibre R C} {B : Type*} [AddCommGroup B] [Module R B] [Coalgebra R B]

@[ext]
theorem ext {σ τ : FibreCoaction G B} (h : ∀ X : C, σ.coact X = τ.coact X) : σ = τ := by
  obtain ⟨s, _, _, _⟩ := σ
  obtain ⟨t, _, _, _⟩ := τ
  have : s = t := funext h
  subst this
  rfl

/-- The right comodule structure on the module at a vertex given by a coaction on the fibre. It is
a definition and not a global instance, because neither the coaction nor the vertex can be
recovered from the module. -/
@[instance_reducible]
def rightComodule (σ : FibreCoaction G B) (X : C) : RightComodule R B (G.obj X) where
  coact := σ.coact X
  coassoc := σ.coassoc X
  lTensor_counit_comp_coact := σ.counit X

/-- A coaction on a fibre is injective at every vertex: a vector is recovered from its coaction
with the counit. -/
theorem coact_injective (σ : FibreCoaction G B) (X : C) : Function.Injective (σ.coact X) :=
  letI := σ.rightComodule X
  RightComodule.coact_injective (R := R) (A := B) (M := G.obj X)

/-- The coaction maps of a coaction on a fibre form a natural family. -/
theorem coact_mem_natural (σ : FibreCoaction G B) : σ.coact ∈ natural G G B :=
  fun _ _ f => σ.map_comp f

theorem coact_map_apply (σ : FibreCoaction G B) {X Y : C} (f : X ⟶ Y) (v : G.obj X) :
    σ.coact Y (G.map f v) = (G.map f).rTensor B (σ.coact X v) :=
  LinearMap.congr_fun (σ.map_comp f) v

variable (G) in
/-- **The universal coaction**: the coalgebra `MatrixCoeff G G` of formal matrix coefficients
coacts on the fibre `G` by `v ↦ ∑ i, eᵢ ⊗ [X, eᵢ*, v]`. -/
noncomputable def universal : FibreCoaction G (MatrixCoeff G G) where
  coact := coactObj G G
  coassoc X := coactObj_coassoc G G G X
  counit X := coactObj_counit G X
  map_comp f := coactObj_map f

@[simp]
theorem universal_coact (X : C) : (universal G).coact X = coactObj G G X :=
  rfl

section Map

variable {B' : Type*} [AddCommGroup B'] [Module R B'] [Coalgebra R B']

/-- The push-forward of a coaction along a homomorphism of coalgebras `φ : B → B'`: the coaction
`(id ⊗ φ) ∘ coact X` of `B'`. -/
noncomputable def map (φ : B →ₗc[R] B') (σ : FibreCoaction G B) : FibreCoaction G B' where
  coact X := (φ : B →ₗ[R] B').lTensor (G.obj X) ∘ₗ σ.coact X
  coassoc X := by
    refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun (σ.coassoc X) v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
    rw [assoc_rTensor_lTensor_comp, h, ← LinearMap.lTensor_comp_apply,
      CoalgHomClass.map_comp_comul φ, LinearMap.lTensor_comp_apply]
  counit X := by
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, CoalgHomClass.counit_comp φ, σ.counit X]
  map_comp f := lTensor_comp_mem_natural (φ : B →ₗ[R] B') σ.coact_mem_natural _ _ f

@[simp]
theorem map_coact (φ : B →ₗc[R] B') (σ : FibreCoaction G B) (X : C) :
    (σ.map φ).coact X = (φ : B →ₗ[R] B').lTensor (G.obj X) ∘ₗ σ.coact X :=
  rfl

@[simp]
theorem map_id (σ : FibreCoaction G B) : σ.map (CoalgHom.id R B) = σ :=
  ext fun X => by
    rw [map_coact, CoalgHom.id_toLinearMap, LinearMap.lTensor_id, LinearMap.id_comp]

theorem map_map {B'' : Type*} [AddCommGroup B''] [Module R B''] [Coalgebra R B'']
    (φ : B →ₗc[R] B') (φ' : B' →ₗc[R] B'') (σ : FibreCoaction G B) :
    (σ.map φ).map φ' = σ.map (φ'.comp φ) :=
  ext fun X => by
    rw [map_coact, map_coact, map_coact, CoalgHom.comp_toLinearMap, LinearMap.lTensor_comp,
      LinearMap.comp_assoc]

end Map

section Classify

/-- A linear map out of the formal matrix coefficients that carries the universal coaction to a
coaction `σ` respects the counits. -/
theorem counit_comp_of_spec (σ : FibreCoaction G B) (φ : MatrixCoeff G G →ₗ[R] B)
    (h : ∀ X : C, φ.lTensor (G.obj X) ∘ₗ coactObj G G X = σ.coact X) :
    Coalgebra.counit ∘ₗ φ = Coalgebra.counit := by
  refine hom_ext_coactObj fun X => ?_
  rw [LinearMap.lTensor_comp, LinearMap.comp_assoc, h X]
  exact (σ.counit X).trans (coactObj_counit G X).symm

/-- A linear map out of the formal matrix coefficients that carries the universal coaction to a
coaction `σ` respects the comultiplications. Pushed forward along the universal coaction, both
sides become the two ways of coacting twice with `σ`. -/
theorem map_comp_comul_of_spec (σ : FibreCoaction G B) (φ : MatrixCoeff G G →ₗ[R] B)
    (h : ∀ X : C, φ.lTensor (G.obj X) ∘ₗ coactObj G G X = σ.coact X) :
    TensorProduct.map φ φ ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ φ := by
  refine hom_ext_coactObj fun X => LinearMap.ext fun v => ?_
  have hφ : ∀ w, φ.lTensor (G.obj X) (coactObj G G X w) = σ.coact X w := fun w =>
    LinearMap.congr_fun (h X) w
  have hρ := LinearMap.congr_fun (coactObj_coassoc G G G X) v
  have hσ := LinearMap.congr_fun (σ.coassoc X) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hρ hσ
  calc ((TensorProduct.map φ φ ∘ₗ Coalgebra.comul).lTensor (G.obj X) ∘ₗ coactObj G G X) v
      = (TensorProduct.map φ φ).lTensor (G.obj X)
          ((comul G G G).lTensor (G.obj X) (coactObj G G X v)) := by
        rw [LinearMap.comp_apply, LinearMap.lTensor_comp_apply, coalgebra_comul]
    _ = TensorProduct.assoc R (G.obj X) B B
          ((φ.lTensor (G.obj X) ∘ₗ coactObj G G X).rTensor B
            (φ.lTensor (G.obj X) (coactObj G G X v))) := by
        rw [← hρ, assoc_rTensor_lTensor_comp]
    _ = TensorProduct.assoc R (G.obj X) B B ((σ.coact X).rTensor B (σ.coact X v)) := by
        rw [h X, hφ v]
    _ = (Coalgebra.comul (R := R) (A := B)).lTensor (G.obj X) (σ.coact X v) := hσ
    _ = ((Coalgebra.comul ∘ₗ φ).lTensor (G.obj X) ∘ₗ coactObj G G X) v := by
        rw [LinearMap.comp_apply, LinearMap.lTensor_comp_apply, hφ v]

/-- **The classifying homomorphism** of a coaction `σ` of a coalgebra `B` on the fibre `G`: the
homomorphism of coalgebras `MatrixCoeff G G → B` sending the generator `[X, η, v]` to the matrix
coefficient `(η ⊗ id) (σ v)` of `σ`. It is well defined because the arrows act by morphisms of
comodules, and it respects comultiplication and counit because `σ` is coassociative and
counital. -/
noncomputable def classify (σ : FibreCoaction G B) : MatrixCoeff G G →ₗc[R] B where
  toLinearMap := (homEquivNat G G B).symm ⟨σ.coact, σ.coact_mem_natural⟩
  counit_comp := σ.counit_comp_of_spec _ fun X =>
    lTensor_homEquivNat_symm_comp_coactObj ⟨σ.coact, σ.coact_mem_natural⟩ X
  map_comp_comul := σ.map_comp_comul_of_spec _ fun X =>
    lTensor_homEquivNat_symm_comp_coactObj ⟨σ.coact, σ.coact_mem_natural⟩ X

/-- The linear map underlying the classifying homomorphism is the one attached to the natural
family of coaction maps by `MatrixCoeff.homEquivNat`. -/
theorem classify_toLinearMap (σ : FibreCoaction G B) :
    (σ.classify : MatrixCoeff G G →ₗ[R] B) =
      (homEquivNat G G B).symm ⟨σ.coact, σ.coact_mem_natural⟩ :=
  rfl

/-- The classifying homomorphism sends a generator to the corresponding matrix coefficient of the
coaction: `[X, η, v] ↦ (η ⊗ id) (σ v)`, read in `B` through `R ⊗ B ≃ B`. -/
@[simp]
theorem classify_mk (σ : FibreCoaction G B) (X : C) (η : Dual R (G.obj X)) (v : G.obj X) :
    σ.classify (MatrixCoeff.mk G G X η v) = TensorProduct.lid R B (η.rTensor B (σ.coact X v)) :=
  homEquivNat_symm_apply_mk ⟨σ.coact, σ.coact_mem_natural⟩ X η v

/-- **The classifying homomorphism carries the universal coaction to the given one**:
`(id ⊗ φ) ∘ ρ_X = σ_X` at every vertex. -/
theorem classify_spec (σ : FibreCoaction G B) (X : C) :
    (σ.classify : MatrixCoeff G G →ₗ[R] B).lTensor (G.obj X) ∘ₗ coactObj G G X = σ.coact X :=
  lTensor_homEquivNat_symm_comp_coactObj ⟨σ.coact, σ.coact_mem_natural⟩ X

theorem classify_spec_apply (σ : FibreCoaction G B) (X : C) (v : G.obj X) :
    (σ.classify : MatrixCoeff G G →ₗ[R] B).lTensor (G.obj X) (coactObj G G X v) = σ.coact X v :=
  LinearMap.congr_fun (σ.classify_spec X) v

/-- A linear map that carries the universal coaction to `σ` is the linear map underlying the
classifying homomorphism of `σ`. In particular it is a homomorphism of coalgebras. -/
theorem eq_classify_of_spec (σ : FibreCoaction G B) (φ : MatrixCoeff G G →ₗ[R] B)
    (h : ∀ X : C, φ.lTensor (G.obj X) ∘ₗ coactObj G G X = σ.coact X) :
    φ = (σ.classify : MatrixCoeff G G →ₗ[R] B) :=
  hom_ext_coactObj fun X => (h X).trans (σ.classify_spec X).symm

/-- **Uniqueness of the classifying homomorphism**: a homomorphism of coalgebras that carries the
universal coaction to `σ` is the classifying homomorphism of `σ`. -/
theorem classify_unique (σ : FibreCoaction G B) (φ : MatrixCoeff G G →ₗc[R] B)
    (h : ∀ X : C,
      (φ : MatrixCoeff G G →ₗ[R] B).lTensor (G.obj X) ∘ₗ coactObj G G X = σ.coact X) :
    φ = σ.classify :=
  CoalgHom.linearMapOfClass_injective (σ.eq_classify_of_spec _ h)

/-- **The universal property of the coalgebra of formal matrix coefficients.** For every coaction
`σ` of a coalgebra `B` on the fibre `G` there is exactly one homomorphism of coalgebras
`φ : MatrixCoeff G G → B` with `(id ⊗ φ) ∘ ρ_X = σ_X` for all vertices `X`. -/
theorem existsUnique_classify (σ : FibreCoaction G B) :
    ∃! φ : MatrixCoeff G G →ₗc[R] B, ∀ X : C,
      (φ : MatrixCoeff G G →ₗ[R] B).lTensor (G.obj X) ∘ₗ coactObj G G X = σ.coact X :=
  ⟨σ.classify, σ.classify_spec, fun φ h => σ.classify_unique φ h⟩

/-- The coaction on the fibre induced by a homomorphism of coalgebras out of the formal matrix
coefficients: the push-forward `(id ⊗ φ) ∘ ρ_X` of the universal coaction. -/
noncomputable def ofCoalgHom (φ : MatrixCoeff G G →ₗc[R] B) : FibreCoaction G B :=
  (universal G).map φ

@[simp]
theorem ofCoalgHom_coact (φ : MatrixCoeff G G →ₗc[R] B) (X : C) :
    (ofCoalgHom φ).coact X =
      (φ : MatrixCoeff G G →ₗ[R] B).lTensor (G.obj X) ∘ₗ coactObj G G X :=
  rfl

/-- The coaction induced by a homomorphism of coalgebras in an arbitrary finite basis `(bᵢ)` of
`G X`: `v ↦ ∑ i, bᵢ ⊗ φ [X, bᵢ*, v]`. -/
theorem ofCoalgHom_coact_apply (φ : MatrixCoeff G G →ₗc[R] B) {X : C} {ι : Type*} [Fintype ι]
    (b : Basis ι R (G.obj X)) (v : G.obj X) :
    (ofCoalgHom φ).coact X v = ∑ i, b i ⊗ₜ[R] φ (MatrixCoeff.mk G G X (b.coord i) v) := by
  rw [ofCoalgHom_coact, LinearMap.comp_apply, coactObj_apply b v]
  simp only [map_sum, LinearMap.lTensor_tmul, CoalgHom.coe_linearMapOfClass]

@[simp]
theorem ofCoalgHom_classify (σ : FibreCoaction G B) : ofCoalgHom σ.classify = σ :=
  ext fun X => σ.classify_spec X

@[simp]
theorem classify_ofCoalgHom (φ : MatrixCoeff G G →ₗc[R] B) : (ofCoalgHom φ).classify = φ :=
  ((ofCoalgHom φ).classify_unique φ fun _ => rfl).symm

variable (G B) in
/-- **Coactions on a fibre are the same as homomorphisms of coalgebras out of its formal matrix
coefficients.** A coaction goes to its classifying homomorphism, and a homomorphism goes to the
push-forward of the universal coaction. So `MatrixCoeff G G` is the universal coalgebra coacting
on the fibre `G`. This is the algebraic core of Tannakian reconstruction and of Nori's
construction of the diagram category. -/
noncomputable def equivCoalgHom : FibreCoaction G B ≃ (MatrixCoeff G G →ₗc[R] B) where
  toFun := classify
  invFun := ofCoalgHom
  left_inv := ofCoalgHom_classify
  right_inv := classify_ofCoalgHom

@[simp]
theorem equivCoalgHom_apply (σ : FibreCoaction G B) : equivCoalgHom G B σ = σ.classify :=
  rfl

@[simp]
theorem equivCoalgHom_symm_apply (φ : MatrixCoeff G G →ₗc[R] B) :
    (equivCoalgHom G B).symm φ = ofCoalgHom φ :=
  rfl

variable (G) in
/-- The universal coaction is classified by the identity. -/
@[simp]
theorem classify_universal : (universal G).classify = CoalgHom.id R (MatrixCoeff G G) :=
  ((universal G).classify_unique _ fun X => by
    rw [universal_coact, CoalgHom.id_toLinearMap, LinearMap.lTensor_id, LinearMap.id_comp]).symm

/-- The classifying homomorphism is natural in the coalgebra: pushing a coaction forward along
`φ` composes its classifying homomorphism with `φ`. -/
theorem classify_map {B' : Type*} [AddCommGroup B'] [Module R B'] [Coalgebra R B']
    (φ : B →ₗc[R] B') (σ : FibreCoaction G B) : (σ.map φ).classify = φ.comp σ.classify :=
  ((σ.map φ).classify_unique _ fun X => by
    rw [map_coact, CoalgHom.comp_toLinearMap, LinearMap.lTensor_comp, LinearMap.comp_assoc,
      classify_spec]).symm

/-- Every coaction on a fibre is the push-forward of the universal coaction along its
classifying homomorphism. -/
theorem map_classify_universal (σ : FibreCoaction G B) : (universal G).map σ.classify = σ :=
  ofCoalgHom_classify σ

end Classify

end FibreCoaction

section Functoriality

variable {D : Type*} [Quiver D] (Φ : C ⥤q D)

namespace MatrixCoeff

/-- The map on formal matrix coefficients of one fibre induced by a prefunctor, as a homomorphism
of coalgebras. -/
noncomputable def mapCoalgHom (G : Fibre R D) :
    MatrixCoeff (G.comap Φ) (G.comap Φ) →ₗc[R] MatrixCoeff G G where
  toLinearMap := map Φ G G
  counit_comp := counit_comp_map Φ G
  map_comp_comul := (comul_comp_map Φ G G G).symm

@[simp]
theorem mapCoalgHom_apply (G : Fibre R D) (x : MatrixCoeff (G.comap Φ) (G.comap Φ)) :
    mapCoalgHom Φ G x = map Φ G G x :=
  rfl

/-- The map induced by a prefunctor carries the universal coaction of the restricted fibres to
the universal coaction at the image vertex. -/
theorem lTensor_map_comp_coactObj (F G : Fibre R D) (X : C) :
    (map Φ F G).lTensor (F.obj (Φ.obj X)) ∘ₗ coactObj (F.comap Φ) (G.comap Φ) X =
      coactObj F G (Φ.obj X) := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply,
    coactObj_apply (F := F.comap Φ) (G := G.comap Φ) (Free.chooseBasis R (F.obj (Φ.obj X))) v,
    coactObj_apply (Free.chooseBasis R (F.obj (Φ.obj X))) v]
  simp only [map_sum, LinearMap.lTensor_tmul, map_mk]

end MatrixCoeff

namespace FibreCoaction

open MatrixCoeff

variable {G : Fibre R D} {B : Type*} [AddCommGroup B] [Module R B] [Coalgebra R B]

/-- The restriction of a coaction along a prefunctor: a coalgebra coacting on a fibre coacts on
its restriction to another quiver. -/
def comap (σ : FibreCoaction G B) : FibreCoaction (G.comap Φ) B where
  coact X := σ.coact (Φ.obj X)
  coassoc X := σ.coassoc (Φ.obj X)
  counit X := σ.counit (Φ.obj X)
  map_comp f := σ.map_comp (Φ.map f)

@[simp]
theorem comap_coact (σ : FibreCoaction G B) (X : C) :
    (σ.comap Φ).coact X = σ.coact (Φ.obj X) :=
  rfl

/-- The classifying homomorphism of a restricted coaction factors through the homomorphism of
coalgebras induced by the prefunctor. -/
theorem classify_comap (σ : FibreCoaction G B) :
    (σ.comap Φ).classify = σ.classify.comp (mapCoalgHom Φ G) :=
  ((σ.comap Φ).classify_unique _ fun X => by
    change ((σ.classify : MatrixCoeff G G →ₗ[R] B) ∘ₗ MatrixCoeff.map Φ G G).lTensor
      (G.obj (Φ.obj X)) ∘ₗ coactObj (G.comap Φ) (G.comap Φ) X = σ.coact (Φ.obj X)
    rw [LinearMap.lTensor_comp, LinearMap.comp_assoc, lTensor_map_comp_coactObj,
      classify_spec]).symm

/-- **Functoriality from the universal property**: the coalgebra `MatrixCoeff G G` coacts on the
restriction of `G` along a prefunctor, and the classifying homomorphism of this coaction is the
map `MatrixCoeff.map` induced by the prefunctor. -/
theorem classify_comap_universal (G : Fibre R D) :
    ((universal G).comap Φ).classify = mapCoalgHom Φ G := by
  rw [classify_comap, classify_universal, CoalgHom.id_comp]

end FibreCoaction

end Functoriality

end MotivicCoaction
