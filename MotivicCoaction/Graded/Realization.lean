/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Realization
public import MotivicCoaction.Functoriality
public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Realizations graded by weight

For mixed Tate motives the de Rham realization is canonically graded by weight: `ℚ(-n)` has
de Rham module of weight `2n`, and every mixed Tate motive has a de Rham module that splits
canonically into pieces of even weight, preserved by all morphisms. This file adds such a
grading to the Betti–de Rham realizations of `MotivicCoaction.Realization`.

A *graded realization* is a realization together with a family `wt : ℤ → Submodule R dR` of
submodules of the de Rham module, such that `dR` is the direct sum of them, in the form of a
`DirectSum.Decomposition`. The base ring `R` is an arbitrary commutative ring, and the pieces are
not assumed to be free: they are direct summands of the finite free module `dR`, and nothing
below needs more. A *morphism* of graded realizations is a morphism of realizations whose de Rham
component sends the piece of weight `n` into the piece of weight `n`, for every `n`.

The category of graded realizations has a forgetful prefunctor to realizations. Restricting the
Betti and de Rham fibres along it gives the two fibres of graded realizations, and with them
the formal periods and the formal de Rham periods of the graded category. These have the same
generators `[X, γ, ω]` as for realizations, but fewer relations, since there are fewer
morphisms. This is what makes the weight grading on de Rham periods well defined
(`MotivicCoaction.Graded.Weight`).

The second half of the file works with one graded realization `X`. It constructs the projection
`X.proj n` of the de Rham module onto its piece of weight `n`, a finite set `X.weights` outside
of which all projections vanish, and the submodule `X.dualWt a` of functionals of weight `a`,
those that vanish on every piece of weight different from `a`. Every morphism of graded
realizations commutes with the projections.

## Main definitions

* `MotivicCoaction.GradedRealization`: a realization with a weight grading of its de Rham module.
* `MotivicCoaction.GradedRealization.Hom`: morphisms preserving the weight pieces, and the
  category structure.
* `MotivicCoaction.GradedRealization.forget`: the forgetful prefunctor to realizations.
* `MotivicCoaction.GradedRealization.bettiFibre`, `MotivicCoaction.GradedRealization.deRhamFibre`.
* `MotivicCoaction.GradedRealization.Periods`, `MotivicCoaction.GradedRealization.DeRhamPeriods`,
  with the generators `pm` and `pdr`, the period map `per` and the coaction `coaction`.
* `MotivicCoaction.GradedRealization.toDeRhamPeriods`: the map to the formal de Rham periods of
  realizations.
* `MotivicCoaction.GradedRealization.proj`, `MotivicCoaction.GradedRealization.weights`,
  `MotivicCoaction.GradedRealization.dualWt`.

## Main statements

* `MotivicCoaction.GradedRealization.deRham_proj`: morphisms commute with the projections onto
  the weight pieces.
* `MotivicCoaction.GradedRealization.sum_proj`: a vector is the sum of its weight components.
* `MotivicCoaction.GradedRealization.sum_comp_proj`: a functional is the sum of its weight
  components.
-/

@[expose] public section

open scoped TensorProduct DirectSum

open Module CategoryTheory

namespace MotivicCoaction

universe u v w

/-- A Betti–de Rham realization whose de Rham module is graded by weight: a family `wt` of
submodules of `dR`, indexed by `ℤ`, such that `dR` is their direct sum. The base ring is an
arbitrary commutative ring and the weight pieces are not assumed to be free. -/
structure GradedRealization (R : Type u) (K : Type v) [CommRing R] [AddCommGroup K] [Module R K]
    extends Realization.{u, v, w} R K where
  /-- The piece of weight `n` of the de Rham module. -/
  wt : ℤ → Submodule R dR
  /-- The de Rham module is the direct sum of its weight pieces. -/
  [decomposition : DirectSum.Decomposition wt]

namespace GradedRealization

attribute [instance] decomposition

variable {R : Type u} {K : Type v} [CommRing R] [AddCommGroup K] [Module R K]

/-- A morphism of graded realizations: a morphism of the underlying realizations whose de Rham
component sends the piece of weight `n` into the piece of weight `n`, for every `n`. -/
@[ext]
structure Hom (X Y : GradedRealization.{u, v, w} R K) where
  /-- The underlying morphism of realizations. -/
  toHom : X.toRealization ⟶ Y.toRealization
  /-- The de Rham component preserves every weight piece. -/
  map_wt : ∀ (n : ℤ) (x : X.dR), x ∈ X.wt n → Realization.Hom.deRham toHom x ∈ Y.wt n

/-- Graded realizations form a category, with the composition of the underlying morphisms of
realizations. -/
instance : Category (GradedRealization.{u, v, w} R K) where
  Hom := Hom
  id X := ⟨𝟙 X.toRealization, fun _ _ hx => hx⟩
  comp f g := ⟨f.toHom ≫ g.toHom, fun n x hx => g.map_wt n _ (f.map_wt n x hx)⟩
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

@[simp]
theorem id_toHom (X : GradedRealization.{u, v, w} R K) : Hom.toHom (𝟙 X) = 𝟙 X.toRealization :=
  rfl

@[simp]
theorem comp_toHom {X Y Z : GradedRealization.{u, v, w} R K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toHom (f ≫ g) = Hom.toHom f ≫ Hom.toHom g :=
  rfl

section Fibres

variable (R K)

/-- The forgetful prefunctor from graded realizations to realizations. -/
abbrev forget : GradedRealization.{u, v, w} R K ⥤q Realization.{u, v, w} R K where
  obj X := X.toRealization
  map f := Hom.toHom f

/-- The Betti fibre of graded realizations, restricted from realizations. -/
abbrev bettiFibre : Fibre R (GradedRealization.{u, v, w} R K) :=
  (Realization.bettiFibre R K).comap (forget R K)

/-- The de Rham fibre of graded realizations, restricted from realizations: a graded
realization goes to its de Rham module, with the grading forgotten. -/
abbrev deRhamFibre : Fibre R (GradedRealization.{u, v, w} R K) :=
  (Realization.deRhamFibre R K).comap (forget R K)

/-- The period pairings of graded realizations, as a comparison between the two fibres. -/
def comparison : Comparison (bettiFibre.{u, v, w} R K) (deRhamFibre R K) K :=
  (Realization.comparison R K).comap (forget R K)

/-- The formal periods of graded realizations: generators `[X, γ, ω]^𝔪`, subject to the relations
coming from morphisms of graded realizations only. -/
abbrev Periods : Type _ :=
  MatrixCoeff (bettiFibre.{u, v, w} R K) (deRhamFibre R K)

/-- The formal de Rham periods of graded realizations: generators `[X, η, ω]^𝔡𝔯` with `η` a
functional on the de Rham module and `ω` in the de Rham module, subject to the relations coming
from morphisms of graded realizations only. They form a coalgebra. -/
abbrev DeRhamPeriods : Type _ :=
  MatrixCoeff (deRhamFibre.{u, v, w} R K) (deRhamFibre R K)

end Fibres

/-- The formal period `[X, γ, ω]^𝔪` of a graded realization. -/
noncomputable def pm (X : GradedRealization.{u, v, w} R K) (γ : Dual R X.B) (ω : X.dR) :
    Periods R K :=
  MatrixCoeff.mk (bettiFibre R K) (deRhamFibre R K) X γ ω

/-- The formal de Rham period `[X, η, ω]^𝔡𝔯` of a graded realization. -/
noncomputable def pdr (X : GradedRealization.{u, v, w} R K) (η : Dual R X.dR) (ω : X.dR) :
    DeRhamPeriods R K :=
  MatrixCoeff.mk (deRhamFibre R K) (deRhamFibre R K) X η ω

variable (R K) in
/-- The period map of graded realizations: `[X, γ, ω]^𝔪 ↦ ∫_γ ω`. -/
noncomputable def per : Periods.{u, v, w} R K →ₗ[R] K :=
  (comparison R K).per

variable (R K) in
/-- The coaction of the formal de Rham periods of graded realizations on their formal periods,
`Δ : 𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯`. -/
noncomputable def coaction :
    Periods.{u, v, w} R K →ₗ[R] Periods R K ⊗[R] DeRhamPeriods R K :=
  MatrixCoeff.comul (bettiFibre R K) (deRhamFibre R K) (deRhamFibre R K)

@[simp]
theorem per_pm (X : GradedRealization.{u, v, w} R K) (γ : Dual R X.B) (ω : X.dR) :
    per R K (pm X γ ω) = X.period γ ω :=
  Comparison.per_mk (comparison R K) X γ ω

@[simp]
theorem pdr_zero_left (X : GradedRealization.{u, v, w} R K) (ω : X.dR) : pdr X 0 ω = 0 :=
  MatrixCoeff.mk_zero_left (F := deRhamFibre R K) (G := deRhamFibre R K) X ω

@[simp]
theorem pdr_zero_right (X : GradedRealization.{u, v, w} R K) (η : Dual R X.dR) :
    pdr X η 0 = 0 :=
  MatrixCoeff.mk_zero_right (F := deRhamFibre R K) (G := deRhamFibre R K) X η

/-- A generator is additive in its functional, for finite sums. -/
theorem pdr_sum_left (X : GradedRealization.{u, v, w} R K) {ι : Type*} (s : Finset ι)
    (η : ι → Dual R X.dR) (ω : X.dR) : pdr X (∑ i ∈ s, η i) ω = ∑ i ∈ s, pdr X (η i) ω :=
  MatrixCoeff.mk_sum_left (F := deRhamFibre R K) (G := deRhamFibre R K) s η ω

/-- A generator is additive in its form, for finite sums. -/
theorem pdr_sum_right (X : GradedRealization.{u, v, w} R K) {ι : Type*} (s : Finset ι)
    (η : Dual R X.dR) (ω : ι → X.dR) : pdr X η (∑ i ∈ s, ω i) = ∑ i ∈ s, pdr X η (ω i) :=
  MatrixCoeff.mk_sum_right (F := deRhamFibre R K) (G := deRhamFibre R K) s η ω

/-- A morphism of graded realizations can be moved from the cycle to the form. -/
theorem pm_comp {X Y : GradedRealization.{u, v, w} R K} (f : X ⟶ Y) (γ : Dual R Y.B)
    (ω : X.dR) :
    pm X (γ ∘ₗ Realization.Hom.betti (Hom.toHom f)) ω =
      pm Y γ (Realization.Hom.deRham (Hom.toHom f) ω) :=
  MatrixCoeff.mk_comp (F := bettiFibre R K) (G := deRhamFibre R K) f γ ω

/-- A morphism of graded realizations can be moved from the functional to the form. -/
theorem pdr_comp {X Y : GradedRealization.{u, v, w} R K} (f : X ⟶ Y) (η : Dual R Y.dR)
    (ω : X.dR) :
    pdr X (η ∘ₗ Realization.Hom.deRham (Hom.toHom f)) ω =
      pdr Y η (Realization.Hom.deRham (Hom.toHom f) ω) :=
  MatrixCoeff.mk_comp (F := deRhamFibre R K) (G := deRhamFibre R K) f η ω

/-- **The coaction formula** for formal periods of graded realizations, in any basis `(bᵢ)` of the
de Rham module: `Δ [X, γ, ω]^𝔪 = ∑ i, [X, γ, bᵢ]^𝔪 ⊗ [X, bᵢ*, ω]^𝔡𝔯`. -/
theorem coaction_pm (X : GradedRealization.{u, v, w} R K) {ι : Type*} [Fintype ι]
    (b : Basis ι R X.dR) (γ : Dual R X.B) (ω : X.dR) :
    coaction R K (pm X γ ω) = ∑ i, pm X γ (b i) ⊗ₜ[R] pdr X (b.coord i) ω :=
  MatrixCoeff.comul_mk (F := bettiFibre R K) (G := deRhamFibre R K) (H := deRhamFibre R K) b γ ω

/-- The comultiplication of formal de Rham periods of graded realizations, in any basis of the
de Rham module: `Δ [X, η, ω]^𝔡𝔯 = ∑ i, [X, η, bᵢ]^𝔡𝔯 ⊗ [X, bᵢ*, ω]^𝔡𝔯`. -/
theorem comul_pdr (X : GradedRealization.{u, v, w} R K) {ι : Type*} [Fintype ι]
    (b : Basis ι R X.dR) (η : Dual R X.dR) (ω : X.dR) :
    Coalgebra.comul (R := R) (pdr X η ω) = ∑ i, pdr X η (b i) ⊗ₜ[R] pdr X (b.coord i) ω :=
  MatrixCoeff.comul_mk (F := deRhamFibre R K) (G := deRhamFibre R K) (H := deRhamFibre R K) b η ω

/-- The counit of formal de Rham periods of graded realizations evaluates the functional on the
form. -/
@[simp]
theorem counit_pdr (X : GradedRealization.{u, v, w} R K) (η : Dual R X.dR) (ω : X.dR) :
    Coalgebra.counit (R := R) (pdr X η ω) = η ω :=
  MatrixCoeff.counit_mk (F := deRhamFibre R K) X η ω

section Forget

variable (R K)

/-- The map from the formal periods of graded realizations to the formal periods of
realizations, `[X, γ, ω]^𝔪 ↦ [X, γ, ω]^𝔪`, induced by the forgetful prefunctor. -/
noncomputable def toPeriods : Periods.{u, v, w} R K →ₗ[R] Realization.Periods.{u, v, w} R K :=
  MatrixCoeff.map (forget R K) (Realization.bettiFibre R K) (Realization.deRhamFibre R K)

/-- The map from the formal de Rham periods of graded realizations to the formal de Rham periods
of realizations, `[X, η, ω]^𝔡𝔯 ↦ [X, η, ω]^𝔡𝔯`, induced by the forgetful prefunctor. It commutes
with the comultiplications and the counits. -/
noncomputable def toDeRhamPeriods :
    DeRhamPeriods.{u, v, w} R K →ₗ[R] Realization.DeRhamPeriods.{u, v, w} R K :=
  MatrixCoeff.map (forget R K) (Realization.deRhamFibre R K) (Realization.deRhamFibre R K)

variable {R K}

@[simp]
theorem toPeriods_pm (X : GradedRealization.{u, v, w} R K) (γ : Dual R X.B) (ω : X.dR) :
    toPeriods R K (pm X γ ω) = Realization.pm X.toRealization γ ω :=
  MatrixCoeff.map_mk (forget R K) (Realization.bettiFibre R K) (Realization.deRhamFibre R K) X γ ω

@[simp]
theorem toDeRhamPeriods_pdr (X : GradedRealization.{u, v, w} R K) (η : Dual R X.dR)
    (ω : X.dR) : toDeRhamPeriods R K (pdr X η ω) = Realization.pdr X.toRealization η ω :=
  MatrixCoeff.map_mk (forget R K) (Realization.deRhamFibre R K) (Realization.deRhamFibre R K)
    X η ω

/-- Forgetting the grading commutes with the comultiplication of formal de Rham periods. -/
theorem comul_comp_toDeRhamPeriods :
    Coalgebra.comul (R := R) ∘ₗ toDeRhamPeriods.{u, v, w} R K =
      TensorProduct.map (toDeRhamPeriods R K) (toDeRhamPeriods R K) ∘ₗ
        Coalgebra.comul (R := R) :=
  MatrixCoeff.comul_comp_map (forget R K) (Realization.deRhamFibre R K)
    (Realization.deRhamFibre R K) (Realization.deRhamFibre R K)

/-- Forgetting the grading commutes with the counit of formal de Rham periods. -/
theorem counit_comp_toDeRhamPeriods :
    Coalgebra.counit (R := R) ∘ₗ toDeRhamPeriods.{u, v, w} R K = Coalgebra.counit (R := R) :=
  MatrixCoeff.counit_comp_map (forget R K) (Realization.deRhamFibre R K)

end Forget

section Projections

/-! ### The projections onto the weight pieces of one graded realization -/

variable (X : GradedRealization.{u, v, w} R K)

/-- The projection of the de Rham module onto its piece of weight `n`, along the other pieces. -/
noncomputable def proj (n : ℤ) : X.dR →ₗ[R] X.dR :=
  (X.wt n).subtype ∘ₗ DirectSum.component R ℤ (fun i => X.wt i) n ∘ₗ
    (DirectSum.decomposeLinearEquiv X.wt).toLinearMap

theorem proj_apply (n : ℤ) (x : X.dR) : X.proj n x = (DirectSum.decompose X.wt x n : X.dR) :=
  rfl

theorem proj_mem (n : ℤ) (x : X.dR) : X.proj n x ∈ X.wt n :=
  (DirectSum.decompose X.wt x n).2

variable {X} in
theorem proj_of_mem {n : ℤ} {x : X.dR} (hx : x ∈ X.wt n) : X.proj n x = x :=
  DirectSum.decompose_of_mem_same X.wt hx

variable {X} in
theorem proj_of_mem_ne {m n : ℤ} {x : X.dR} (hx : x ∈ X.wt m) (h : m ≠ n) : X.proj n x = 0 :=
  DirectSum.decompose_of_mem_ne X.wt hx h

@[simp]
theorem proj_proj (n : ℤ) (x : X.dR) : X.proj n (X.proj n x) = X.proj n x :=
  proj_of_mem (X.proj_mem n x)

theorem proj_proj_of_ne {m n : ℤ} (h : m ≠ n) (x : X.dR) : X.proj n (X.proj m x) = 0 :=
  proj_of_mem_ne (X.proj_mem m x) h

open Classical in
/-- A finite set of weights outside of which all weight pieces vanish: the weights of the
components of the vectors of the basis chosen by `Module.Free.chooseBasis`. -/
noncomputable def weights : Finset ℤ :=
  Finset.univ.biUnion fun i => (DirectSum.decompose X.wt (Free.chooseBasis R X.dR i)).support

/-- The projection onto a weight outside `X.weights` is zero. -/
theorem proj_eq_zero {n : ℤ} (hn : n ∉ X.weights) : X.proj n = 0 := by
  classical
  refine (Free.chooseBasis R X.dR).ext fun i => ?_
  have h := fun h' => hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h'⟩)
  rw [LinearMap.zero_apply, proj_apply, DFinsupp.notMem_support_iff.mp h]
  rfl

/-- **A vector is the sum of its weight components**, over any finite set of weights containing
`X.weights`. -/
theorem sum_proj {s : Finset ℤ} (hs : X.weights ⊆ s) (x : X.dR) : ∑ n ∈ s, X.proj n x = x := by
  refine DirectSum.Decomposition.inductionOn X.wt ?_ ?_ ?_ x
  · simp
  · intro i m
    rw [Finset.sum_eq_single i (fun n _ hn => proj_of_mem_ne m.2 (Ne.symm hn)) (fun hi => ?_),
      proj_of_mem m.2]
    rw [X.proj_eq_zero fun h => hi (hs h), LinearMap.zero_apply]
  · intro x y hx hy
    simp only [map_add, Finset.sum_add_distrib, hx, hy]

/-- **Morphisms of graded realizations commute with the projections onto the weight pieces.**
This is why the relations between formal de Rham periods of graded realizations are
homogeneous. -/
theorem deRham_proj {X Y : GradedRealization.{u, v, w} R K} (f : X ⟶ Y) (n : ℤ) (x : X.dR) :
    Realization.Hom.deRham (Hom.toHom f) (X.proj n x) =
      Y.proj n (Realization.Hom.deRham (Hom.toHom f) x) := by
  refine DirectSum.Decomposition.inductionOn X.wt ?_ ?_ ?_ x
  · simp
  · intro i m
    by_cases h : i = n
    · subst h
      rw [proj_of_mem m.2, proj_of_mem (Hom.map_wt f i _ m.2)]
    · rw [proj_of_mem_ne m.2 h, proj_of_mem_ne (Hom.map_wt f i _ m.2) h, map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]

/-- The functionals of weight `a` on the de Rham module: those that vanish on every piece of
weight different from `a`. The generator `[X, η, ω]^𝔡𝔯` with `η` of weight `a` and `ω` of weight
`b` has weight `b - a`. -/
def dualWt (a : ℤ) : Submodule R (Dual R X.dR) where
  carrier := {η | ∀ m, m ≠ a → ∀ x ∈ X.wt m, η x = 0}
  add_mem' {η η'} hη hη' m hm x hx := by
    rw [LinearMap.add_apply, hη m hm x hx, hη' m hm x hx, add_zero]
  zero_mem' _ _ _ _ := rfl
  smul_mem' r η hη m hm x hx := by
    rw [LinearMap.smul_apply, hη m hm x hx, smul_zero]

theorem mem_dualWt {a : ℤ} {η : Dual R X.dR} :
    η ∈ X.dualWt a ↔ ∀ m, m ≠ a → ∀ x ∈ X.wt m, η x = 0 :=
  Iff.rfl

variable {X} in
/-- A functional of weight `a` vanishes on vectors of weight `b ≠ a`. -/
theorem apply_eq_zero_of_mem_dualWt {a b : ℤ} {η : Dual R X.dR} (hη : η ∈ X.dualWt a)
    {x : X.dR} (hx : x ∈ X.wt b) (h : b ≠ a) : η x = 0 :=
  hη b h x hx

/-- The component of weight `a` of a functional, `η ∘ proj a`, has weight `a`. -/
theorem comp_proj_mem_dualWt (η : Dual R X.dR) (a : ℤ) : η ∘ₗ X.proj a ∈ X.dualWt a := by
  intro m hm x hx
  rw [LinearMap.comp_apply, proj_of_mem_ne hx hm, map_zero]

variable {X} in
/-- A functional of weight `a` is its own component of weight `a`. -/
theorem comp_proj_of_mem_dualWt {a : ℤ} {η : Dual R X.dR} (hη : η ∈ X.dualWt a) :
    η ∘ₗ X.proj a = η := by
  ext x
  refine DirectSum.Decomposition.inductionOn X.wt ?_ ?_ ?_ x
  · simp
  · intro i m
    rw [LinearMap.comp_apply]
    by_cases h : i = a
    · subst h
      rw [proj_of_mem m.2]
    · rw [proj_of_mem_ne m.2 h, map_zero, hη i h m m.2]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

variable {X} in
/-- The components of weight `n ≠ a` of a functional of weight `a` vanish. -/
theorem comp_proj_eq_zero_of_mem_dualWt {a n : ℤ} {η : Dual R X.dR} (hη : η ∈ X.dualWt a)
    (h : n ≠ a) : η ∘ₗ X.proj n = 0 :=
  LinearMap.ext fun x => hη n h _ (X.proj_mem n x)

/-- **A functional is the sum of its weight components**, over any finite set of weights
containing `X.weights`. -/
theorem sum_comp_proj {s : Finset ℤ} (hs : X.weights ⊆ s) (η : Dual R X.dR) :
    ∑ a ∈ s, η ∘ₗ X.proj a = η := by
  ext x
  rw [LinearMap.sum_apply]
  simp only [LinearMap.comp_apply]
  rw [← map_sum, X.sum_proj hs]

/-- **The dual basis of a homogeneous basis is homogeneous**: if every vector `bᵢ` of a basis has
weight `dᵢ`, then the coordinate functional `bᵢ*` has weight `dᵢ`. -/
theorem coord_mem_dualWt {ι : Type*} (b : Basis ι R X.dR) {d : ι → ℤ}
    (hb : ∀ i, b i ∈ X.wt (d i)) (i : ι) : b.coord i ∈ X.dualWt (d i) := by
  classical
  intro m hm x hx
  have key : b.coord i ∘ₗ X.proj m = 0 := by
    refine b.ext fun j => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    by_cases hj : d j = m
    · rw [proj_of_mem (hj ▸ hb j), Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_of_ne']
      rintro rfl
      exact hm hj.symm
    · rw [proj_of_mem_ne (hb j) hj, map_zero]
  rw [← proj_of_mem hx]
  exact LinearMap.congr_fun key x

end Projections

end GradedRealization

end MotivicCoaction
