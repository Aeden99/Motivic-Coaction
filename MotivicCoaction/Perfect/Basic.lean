/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Functoriality
public import MotivicCoaction.Realization

/-!
# Perfect realizations and the inverse of the period comparison

A Betti–de Rham realization `(B, dR, P)` over `R` with periods in a commutative `R`-algebra `K`
(see `MotivicCoaction.Realization`) is *perfect* when its period pairing `P : B* × dR → K` is
invertible over `K`. This is the situation of Brown's category of realizations, in which the
comparison between de Rham and Betti cohomology is an isomorphism after extending scalars to `K`.
The inverse is recorded as a second pairing, the *inverse period pairing* `Q : dR* × B → K`, and
the two conditions `Q P = 1` and `P Q = 1` read, in bases `(bᵢ)` of `B` and `(dⱼ)` of `dR`,

`∑ i, Q η bᵢ * P bᵢ* ω = η ω`   and   `∑ j, P γ dⱼ * Q dⱼ* x = γ x`,

for functionals `η` on `dR`, `γ` on `B` and vectors `ω` of `dR`, `x` of `B`. In matrices, with the
rows of `P` indexed by cycles and its columns by forms, these are the two matrix identities
`Q P = 1` and `P Q = 1`.

## Composition of pairings

The two sums are instances of one operation. A pairing `q : A × V → K` and a pairing
`p : V* × W → K` with `V` finite free compose to the pairing

`(q ⬝ p) (a, w) = ∑ i, q (a, vᵢ) * p (vᵢ*, w)`   (`Pairing.comp`),

which does not depend on the basis `(vᵢ)` of `V`, because it is obtained by inserting the
coevaluation element of `V`. In matrices this is the matrix product, the evaluation pairing
`V* × V → K` (`Pairing.eval`) is the identity matrix, and the composition is associative and
unital. The first part of this file develops this calculus for single modules. The composition of
comparisons of `MotivicCoaction.Period` is this operation at every vertex
(`Comparison.comp_pairing_eq_comp`). A realization is then perfect when there is a pairing `Q`
with `Q ⬝ P = eval` and `P ⬝ Q = eval`, and `Q` is unique (`PerfectRealization.ext_toRealization`).

## Morphisms

A morphism of perfect realizations is a morphism of the underlying realizations, so perfect
realizations form a full subcategory. Nothing has to be required of the inverse pairings: a
morphism `f : X ⟶ Y` satisfies `P_X (γ ∘ f_B, ω) = P_Y (γ, f_dR ω)`, in matrices `A P_X = P_Y D`,
and multiplying by `Q_Y` on the left and by `Q_X` on the right gives `Q_Y A = D Q_X`, that is

`Q_X (η ∘ f_dR, x) = Q_Y (η, f_B x)`   (`PerfectRealization.invPeriod_comp`).

Hence the inverse period pairings form a comparison between the de Rham fibre and the Betti
fibre, in this order, and it is inverse to the period comparison for the composition of
comparisons.

## Main definitions

* `MotivicCoaction.Pairing.comp`, `MotivicCoaction.Pairing.eval`: composition of pairings and
  the evaluation pairing.
* `MotivicCoaction.PerfectRealization`: a realization with an inverse period pairing.
* `MotivicCoaction.PerfectRealization.ofBases`: a realization whose period matrix in some bases
  has a two-sided inverse is perfect.
* `MotivicCoaction.PerfectRealization.forget`: the forgetful prefunctor to realizations.
* `MotivicCoaction.PerfectRealization.bettiFibre`,
  `MotivicCoaction.PerfectRealization.deRhamFibre`: the two fibres.
* `MotivicCoaction.PerfectRealization.comparison`,
  `MotivicCoaction.PerfectRealization.invComparison`: the period comparison and its inverse.
* `MotivicCoaction.PerfectRealization.Periods`, `MotivicCoaction.PerfectRealization.DeRhamPeriods`,
  `MotivicCoaction.PerfectRealization.pm`, `MotivicCoaction.PerfectRealization.pdr`,
  `MotivicCoaction.PerfectRealization.per`, `MotivicCoaction.PerfectRealization.invPer`: formal
  periods of perfect realizations and the two period maps.
* `MotivicCoaction.PerfectRealization.ofMatrix`: the perfect realization with period matrix `P`
  and inverse matrix `Q`.

## Main statements

* `MotivicCoaction.Pairing.comp_apply`: the composite pairing in an arbitrary finite basis.
* `MotivicCoaction.Pairing.comp_assoc`, `MotivicCoaction.Pairing.eval_comp`,
  `MotivicCoaction.Pairing.comp_eval`: composition of pairings is associative and unital.
* `MotivicCoaction.Pairing.comp_compl₂_left`: a linear map can be moved across the middle module.
* `MotivicCoaction.PerfectRealization.sum_invPeriod_mul_period`,
  `MotivicCoaction.PerfectRealization.sum_period_mul_invPeriod`: the two inverse identities in
  arbitrary finite bases.
* `MotivicCoaction.PerfectRealization.invPeriod_comp`: morphisms are compatible with the inverse
  period pairings.
* `MotivicCoaction.PerfectRealization.invComparison_comp_comparison`,
  `MotivicCoaction.PerfectRealization.comparison_comp_invComparison`: the two composites of the
  period comparison and the inverse comparison are the evaluation comparisons.
* `MotivicCoaction.PerfectRealization.mul_invPer_per_comul`,
  `MotivicCoaction.PerfectRealization.mul_per_invPer_comul`: the inverse period map is the
  inverse of the period map for the convolution along the comultiplication.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

universe u v w w'

namespace Pairing

/-! ### Composition of pairings

A pairing between the dual of `M` and `N` with values in `K` is a bilinear map
`Dual R M →ₗ[R] N →ₗ[R] K`. With bases of `M` and `N` it is a matrix with entries in `K`, and the
operations of this section are the matrix product and the identity matrix. -/

variable {R : Type*} [CommRing R] {K : Type*} [CommRing K] [Algebra R K]

section Eval

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

variable (R K) in
/-- The evaluation pairing of a module with itself: `⟨γ, v⟩ = γ v`, viewed in `K`. It is the unit
for the composition of pairings. -/
def eval (M : Type*) [AddCommGroup M] [Module R M] : Dual R M →ₗ[R] M →ₗ[R] K :=
  (LinearMap.id : Dual R M →ₗ[R] M →ₗ[R] R).compr₂ (Algebra.linearMap R K)

@[simp]
theorem eval_apply (γ : Dual R M) (v : M) : eval R K M γ v = algebraMap R K (γ v) :=
  rfl

/-- Two pairings `M* × N → K` are equal if they have the same matrix in a finite basis of `M` and
a basis of `N`. -/
theorem ext_basis {ι κ : Type*} [Finite ι] (b : Basis ι R M) (c : Basis κ R N)
    {p p' : Dual R M →ₗ[R] N →ₗ[R] K}
    (h : ∀ i j, p (b.coord i) (c j) = p' (b.coord i) (c j)) : p = p' := by
  classical
  refine b.dualBasis.ext fun i => c.ext fun j => ?_
  simpa using h i j

end Eval

section Comp

variable {A A' U V V' W W' : Type*}
variable [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
variable [AddCommGroup U] [Module R U] [Module.Free R U] [Module.Finite R U]
variable [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
variable [AddCommGroup V'] [Module R V'] [Module.Free R V'] [Module.Finite R V']
variable [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']

/-- The composite of a pairing `q : A × V → K` and a pairing `p : V* × W → K` over a finite free
module `V`: the pairing `A × W → K` given by `(a, w) ↦ ∑ i, q (a, vᵢ) * p (vᵢ*, w)` for any basis
`(vᵢ)` of `V`. It is defined without a basis, by inserting the coevaluation element of `V`. In
matrices this is the matrix product. -/
noncomputable def comp (q : A →ₗ[R] V →ₗ[R] K) (p : Dual R V →ₗ[R] W →ₗ[R] K) :
    A →ₗ[R] W →ₗ[R] K :=
  TensorProduct.curry
    (LinearMap.mul' R K ∘ₗ TensorProduct.map (TensorProduct.lift q) (TensorProduct.lift p.flip) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A W V (Dual R V)).toLinearMap ∘ₗ
      (TensorProduct.mk R (A ⊗[R] W) (V ⊗[R] Dual R V)).flip (coev R V))

/-- **The composite of two pairings in an arbitrary finite basis** `(bᵢ)` of the middle module:
`(q ⬝ p) (a, w) = ∑ i, q (a, bᵢ) * p (bᵢ*, w)`. -/
theorem comp_apply {ι : Type*} [Fintype ι] (b : Basis ι R V) (q : A →ₗ[R] V →ₗ[R] K)
    (p : Dual R V →ₗ[R] W →ₗ[R] K) (a : A) (w : W) :
    comp q p a w = ∑ i, q a (b i) * p (b.coord i) w := by
  simp [comp, coev_eq_sum b, map_sum]

/-- Composing with the evaluation pairing on the left does nothing. -/
@[simp]
theorem eval_comp (p : Dual R V →ₗ[R] W →ₗ[R] K) : comp (eval R K V) p = p := by
  refine LinearMap.ext₂ fun γ w => ?_
  rw [comp_apply (Free.chooseBasis R V)]
  conv_rhs => rw [← (Free.chooseBasis R V).sum_dual_apply_smul_coord γ]
  simp only [eval_apply, ← Algebra.smul_def, LinearMap.map_sum₂, LinearMap.map_smul₂]

/-- Composing with the evaluation pairing on the right does nothing. -/
@[simp]
theorem comp_eval (q : A →ₗ[R] V →ₗ[R] K) : comp q (eval R K V) = q := by
  refine LinearMap.ext₂ fun a v => ?_
  rw [comp_apply (Free.chooseBasis R V)]
  conv_rhs => rw [← (Free.chooseBasis R V).sum_repr v]
  simp only [eval_apply, Basis.coord_apply, mul_comm (q a _), ← Algebra.smul_def, map_sum,
    map_smul]

/-- Composition of pairings is associative. -/
theorem comp_assoc (q : A →ₗ[R] U →ₗ[R] K) (p : Dual R U →ₗ[R] V →ₗ[R] K)
    (r : Dual R V →ₗ[R] W →ₗ[R] K) : comp (comp q p) r = comp q (comp p r) := by
  refine LinearMap.ext₂ fun a w => ?_
  rw [comp_apply (Free.chooseBasis R V), comp_apply (Free.chooseBasis R U)]
  simp only [comp_apply (Free.chooseBasis R U) q p, comp_apply (Free.chooseBasis R V) p r,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Composition of pairings is natural in the first variable. -/
theorem comp_comp_left (q : A →ₗ[R] V →ₗ[R] K) (p : Dual R V →ₗ[R] W →ₗ[R] K)
    (f : A' →ₗ[R] A) : comp (q ∘ₗ f) p = comp q p ∘ₗ f := by
  refine LinearMap.ext₂ fun a w => ?_
  simp only [comp_apply (Free.chooseBasis R V), LinearMap.comp_apply]

/-- Composition of pairings is natural in the last variable. -/
theorem comp_compl₂ (q : A →ₗ[R] V →ₗ[R] K) (p : Dual R V →ₗ[R] W →ₗ[R] K) (g : W' →ₗ[R] W) :
    comp q (p.compl₂ g) = (comp q p).compl₂ g := by
  refine LinearMap.ext₂ fun a w => ?_
  simp only [comp_apply (Free.chooseBasis R V), LinearMap.compl₂_apply]

/-- **A linear map can be moved across the middle module of a composite pairing**: for
`g : V → V'`, composing `q (·, g ·)` with `p` over `V` is the same as composing `q` with
`p (· ∘ g, ·)` over `V'`. This is the dinaturality of the coevaluation,
`MotivicCoaction.sum_map_tmul_coord`. In matrices it is the associativity `(q g) p = q (g p)`. -/
theorem comp_compl₂_left (q : A →ₗ[R] V' →ₗ[R] K) (g : V →ₗ[R] V')
    (p : Dual R V →ₗ[R] W →ₗ[R] K) : comp (q.compl₂ g) p = comp q (p ∘ₗ g.dualMap) := by
  refine LinearMap.ext₂ fun a w => ?_
  rw [comp_apply (Free.chooseBasis R V), comp_apply (Free.chooseBasis R V')]
  have key := congrArg (TensorProduct.lift ((LinearMap.mul R K).compl₁₂ (q a) (p.flip w)))
    (sum_map_tmul_coord (Free.chooseBasis R V) (Free.chooseBasis R V') g)
  simpa [map_sum, LinearMap.dualMap_apply'] using key

/-- **Inverses of pairings are unique**: a left inverse of a pairing agrees with every right
inverse. -/
theorem eq_of_comp_eq_eval {q q' : Dual R U →ₗ[R] V →ₗ[R] K} {p : Dual R V →ₗ[R] U →ₗ[R] K}
    (h : comp q p = eval R K U) (h' : comp p q' = eval R K V) : q = q' := by
  rw [← comp_eval q, ← h', ← comp_assoc, h, eval_comp]

end Comp

end Pairing

namespace Comparison

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C] {F G H : Fibre R C} {K : Type*}
  [CommRing K] [Algebra R K]

/-- The pairing of a composite comparison is the composite of the two pairings at every
vertex. -/
theorem comp_pairing_eq_comp (c : Comparison F G K) (d : Comparison G H K) (X : C) :
    (c.comp d).pairing X = Pairing.comp (c.pairing X) (d.pairing X) :=
  LinearMap.ext₂ fun γ v => by
    rw [comp_pairing c d (Free.chooseBasis R (G.obj X)),
      Pairing.comp_apply (Free.chooseBasis R (G.obj X))]

/-- The pairing of the evaluation comparison is the evaluation pairing at every vertex. -/
theorem refl_pairing_eq_eval (X : C) : (refl F K).pairing X = Pairing.eval R K (F.obj X) :=
  LinearMap.ext₂ fun γ v => refl_pairing X γ v

end Comparison

/-- A *perfect* Betti–de Rham realization over `R` with periods in a commutative `R`-algebra `K`:
a realization together with an inverse of its period pairing. In bases of the Betti and of the
de Rham module, the matrix of `invPeriod` is the inverse of the period matrix. The two conditions
are stated with the composition `Pairing.comp` of pairings, which involves no choice of basis;
`PerfectRealization.sum_invPeriod_mul_period` and `PerfectRealization.sum_period_mul_invPeriod`
state them in arbitrary finite bases. -/
structure PerfectRealization (R : Type u) (K : Type v) [CommRing R] [CommRing K] [Algebra R K]
    extends Realization.{u, v, w} R K where
  /-- The inverse period pairing `Q : dR* × B → K`. Its matrix is the inverse of the period
  matrix. -/
  invPeriod : Dual R dR →ₗ[R] B →ₗ[R] K
  /-- The inverse period pairing is a left inverse of the period pairing, `Q P = 1`: in a basis
  `(bᵢ)` of `B`, `∑ i, Q η bᵢ * P bᵢ* ω = η ω`. -/
  invPeriod_comp_period : Pairing.comp invPeriod period = Pairing.eval R K dR
  /-- The inverse period pairing is a right inverse of the period pairing, `P Q = 1`: in a basis
  `(dⱼ)` of `dR`, `∑ j, P γ dⱼ * Q dⱼ* x = γ x`. -/
  period_comp_invPeriod : Pairing.comp period invPeriod = Pairing.eval R K B

namespace PerfectRealization

open Realization (Hom)

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

section Identities

/-! ### The inverse identities in bases -/

/-- **The first inverse identity** `Q P = 1` in an arbitrary finite basis `(bᵢ)` of the Betti
module: `∑ i, Q η bᵢ * P bᵢ* ω = η ω`. -/
theorem sum_invPeriod_mul_period (X : PerfectRealization.{u, v, w} R K) {ι : Type*} [Fintype ι]
    (b : Basis ι R X.B) (η : Dual R X.dR) (ω : X.dR) :
    ∑ i, X.invPeriod η (b i) * X.period (b.coord i) ω = algebraMap R K (η ω) := by
  rw [← Pairing.comp_apply b, X.invPeriod_comp_period, Pairing.eval_apply]

/-- **The second inverse identity** `P Q = 1` in an arbitrary finite basis `(dⱼ)` of the de Rham
module: `∑ j, P γ dⱼ * Q dⱼ* x = γ x`. -/
theorem sum_period_mul_invPeriod (X : PerfectRealization.{u, v, w} R K) {κ : Type*} [Fintype κ]
    (d : Basis κ R X.dR) (γ : Dual R X.B) (x : X.B) :
    ∑ j, X.period γ (d j) * X.invPeriod (d.coord j) x = algebraMap R K (γ x) := by
  rw [← Pairing.comp_apply d, X.period_comp_invPeriod, Pairing.eval_apply]

/-- **A realization whose period matrix has a two-sided inverse is perfect.** Given bases `(bᵢ)`
of the Betti module and `(dⱼ)` of the de Rham module, it is enough to check the two inverse
identities on the entries of the matrices `P i j = P bᵢ* dⱼ` and `Q j i = Q dⱼ* bᵢ`. -/
noncomputable abbrev ofBases (X : Realization.{u, v, w} R K)
    (Q : Dual R X.dR →ₗ[R] X.B →ₗ[R] K) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (b : Basis ι R X.B) (d : Basis κ R X.dR)
    (hQP : ∀ j j', ∑ i, Q (d.coord j) (b i) * X.period (b.coord i) (d j') =
      if j = j' then 1 else 0)
    (hPQ : ∀ i i', ∑ j, X.period (b.coord i) (d j) * Q (d.coord j) (b i') =
      if i = i' then 1 else 0) :
    PerfectRealization.{u, v, w} R K where
  toRealization := X
  invPeriod := Q
  invPeriod_comp_period := Pairing.ext_basis d d fun j j' => by
    rw [Pairing.comp_apply b, hQP, Pairing.eval_apply, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
    simp [eq_comm]
  period_comp_invPeriod := Pairing.ext_basis b b fun i i' => by
    rw [Pairing.comp_apply d, hPQ, Pairing.eval_apply, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
    simp [eq_comm]

/-- **The inverse period pairing is unique**: any left inverse of the period pairing of a perfect
realization is its inverse period pairing. -/
theorem eq_invPeriod_of_comp_period (X : PerfectRealization.{u, v, w} R K)
    {Q : Dual R X.dR →ₗ[R] X.B →ₗ[R] K} (h : Pairing.comp Q X.period = Pairing.eval R K X.dR) :
    Q = X.invPeriod :=
  Pairing.eq_of_comp_eq_eval h X.period_comp_invPeriod

/-- Being perfect is a property of a realization: two perfect realizations with the same
underlying realization are equal. -/
theorem ext_toRealization {X Y : PerfectRealization.{u, v, w} R K}
    (h : X.toRealization = Y.toRealization) : X = Y := by
  obtain ⟨X, Q, h₁, h₂⟩ := X
  obtain ⟨Y, Q', h₁', h₂'⟩ := Y
  obtain rfl : X = Y := h
  obtain rfl : Q = Q' := Pairing.eq_of_comp_eq_eval h₁ h₂'
  rfl

end Identities

section Category

/-! ### The category of perfect realizations -/

/-- Perfect realizations form a category, the full subcategory of the category of realizations:
a morphism is a morphism of the underlying realizations. Compatibility with the inverse period
pairings is automatic, see `PerfectRealization.invPeriod_comp`. -/
instance : Category (PerfectRealization.{u, v, w} R K) where
  Hom X Y := X.toRealization ⟶ Y.toRealization
  id X := 𝟙 X.toRealization
  comp f g := f ≫ g
  id_comp f := Category.id_comp (obj := Realization R K) f
  comp_id f := Category.comp_id (obj := Realization R K) f
  assoc f g h := Category.assoc (obj := Realization R K) f g h

variable (R K) in
/-- The forgetful prefunctor from perfect realizations to realizations. It is the identity on
morphisms. -/
abbrev forget : PerfectRealization.{u, v, w} R K ⥤q Realization.{u, v, w} R K where
  obj X := X.toRealization
  map f := f

@[simp]
theorem id_betti (X : PerfectRealization.{u, v, w} R K) : Hom.betti (𝟙 X) = LinearMap.id :=
  rfl

@[simp]
theorem id_deRham (X : PerfectRealization.{u, v, w} R K) : Hom.deRham (𝟙 X) = LinearMap.id :=
  rfl

@[simp]
theorem comp_betti {X Y Z : PerfectRealization.{u, v, w} R K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.betti (f ≫ g) = Hom.betti g ∘ₗ Hom.betti f :=
  rfl

@[simp]
theorem comp_deRham {X Y Z : PerfectRealization.{u, v, w} R K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.deRham (f ≫ g) = Hom.deRham g ∘ₗ Hom.deRham f :=
  rfl

/-- Two morphisms of perfect realizations are equal if their Betti and de Rham components are
equal. -/
@[ext]
theorem hom_ext {X Y : PerfectRealization.{u, v, w} R K} {f g : X ⟶ Y}
    (hB : Hom.betti f = Hom.betti g) (hdR : Hom.deRham f = Hom.deRham g) : f = g :=
  Hom.ext hB hdR

/-- **Morphisms are compatible with the inverse period pairings**, as an identity of pairings:
in matrices, `A P_X = P_Y D` implies `Q_Y A = D Q_X`. The proof is the computation
`D Q_X = Q_Y P_Y D Q_X = Q_Y A P_X Q_X = Q_Y A` with composites of pairings. -/
theorem invPeriod_comp_dualMap {X Y : PerfectRealization.{u, v, w} R K} (f : X ⟶ Y) :
    X.invPeriod ∘ₗ (Hom.deRham f).dualMap = Y.invPeriod.compl₂ (Hom.betti f) := by
  have h : X.period ∘ₗ (Hom.betti f).dualMap = Y.period.compl₂ (Hom.deRham f) :=
    LinearMap.ext₂ fun γ ω => Hom.period_comp f γ ω
  calc X.invPeriod ∘ₗ (Hom.deRham f).dualMap
      = Pairing.comp (Pairing.eval R K Y.dR) (X.invPeriod ∘ₗ (Hom.deRham f).dualMap) :=
        (Pairing.eval_comp _).symm
    _ = Pairing.comp ((Pairing.comp Y.invPeriod Y.period).compl₂ (Hom.deRham f)) X.invPeriod := by
        rw [Y.invPeriod_comp_period, Pairing.comp_compl₂_left]
    _ = Pairing.comp (Pairing.comp (Y.invPeriod.compl₂ (Hom.betti f)) X.period) X.invPeriod := by
        rw [← Pairing.comp_compl₂, ← h, Pairing.comp_compl₂_left]
    _ = Y.invPeriod.compl₂ (Hom.betti f) := by
        rw [Pairing.comp_assoc, X.period_comp_invPeriod, Pairing.comp_eval]

/-- **Morphisms are compatible with the inverse period pairings**: for a morphism `f : X ⟶ Y` of
perfect realizations, `Q_X (η ∘ f_dR, x) = Q_Y (η, f_B x)`. Nothing is assumed of `f` beyond its
compatibility with the period pairings. -/
theorem invPeriod_comp {X Y : PerfectRealization.{u, v, w} R K} (f : X ⟶ Y) (η : Dual R Y.dR)
    (x : X.B) : X.invPeriod (η ∘ₗ Hom.deRham f) x = Y.invPeriod η (Hom.betti f x) :=
  LinearMap.congr_fun₂ (invPeriod_comp_dualMap f) η x

end Category

section Fibres

/-! ### The fibres, the period comparison and its inverse -/

variable (R K)

/-- The Betti fibre on perfect realizations: the restriction of the Betti fibre of
realizations. -/
abbrev bettiFibre : Fibre R (PerfectRealization.{u, v, w} R K) :=
  (Realization.bettiFibre R K).comap (forget R K)

/-- The de Rham fibre on perfect realizations: the restriction of the de Rham fibre of
realizations. -/
abbrev deRhamFibre : Fibre R (PerfectRealization.{u, v, w} R K) :=
  (Realization.deRhamFibre R K).comap (forget R K)

/-- The period comparison between the Betti and the de Rham fibre on perfect realizations: the
restriction of the period comparison of realizations. -/
def comparison : Comparison (bettiFibre.{u, v, w} R K) (deRhamFibre R K) K :=
  (Realization.comparison R K).comap (forget R K)

/-- **The inverse comparison**: the inverse period pairings form a comparison between the
de Rham fibre and the Betti fibre, in this order. That it is compatible with morphisms is
`PerfectRealization.invPeriod_comp`. -/
def invComparison : Comparison (deRhamFibre.{u, v, w} R K) (bettiFibre R K) K where
  pairing X := X.invPeriod
  pairing_comp f η x := invPeriod_comp f η x

variable {R K}

@[simp]
theorem comparison_pairing (X : PerfectRealization.{u, v, w} R K) :
    (comparison R K).pairing X = X.period :=
  rfl

@[simp]
theorem invComparison_pairing (X : PerfectRealization.{u, v, w} R K) :
    (invComparison R K).pairing X = X.invPeriod :=
  rfl

variable (R K)

/-- **The inverse comparison is a left inverse of the period comparison**: their composite
through the Betti fibre is the evaluation comparison of the de Rham fibre. In matrices,
`Q P = 1`. -/
@[simp]
theorem invComparison_comp_comparison :
    (invComparison.{u, v, w} R K).comp (comparison R K) =
      Comparison.refl (deRhamFibre R K) K := by
  ext X η ω
  rw [Comparison.comp_pairing_eq_comp, Comparison.refl_pairing_eq_eval]
  exact LinearMap.congr_fun₂ X.invPeriod_comp_period η ω

/-- **The inverse comparison is a right inverse of the period comparison**: their composite
through the de Rham fibre is the evaluation comparison of the Betti fibre. In matrices,
`P Q = 1`. -/
@[simp]
theorem comparison_comp_invComparison :
    (comparison.{u, v, w} R K).comp (invComparison R K) = Comparison.refl (bettiFibre R K) K := by
  ext X γ x
  rw [Comparison.comp_pairing_eq_comp, Comparison.refl_pairing_eq_eval]
  exact LinearMap.congr_fun₂ X.period_comp_invPeriod γ x

end Fibres

section FormalPeriods

/-! ### Formal periods of perfect realizations

The formal periods of the category of perfect realizations are defined as for all realizations.
They map to the formal periods of `MotivicCoaction.Realization` by forgetting that the
realizations are perfect. What is new is a second period map, attached to the inverse comparison
and defined on the formal matrix coefficients between the de Rham fibre and the Betti fibre. -/

variable (R K)

/-- The formal periods of the category of perfect realizations: generators `[X, γ, ω]^𝔪` with
`γ` a functional on the Betti module and `ω` in the de Rham module of a perfect realization. -/
abbrev Periods : Type _ :=
  MatrixCoeff (bettiFibre.{u, v, w} R K) (deRhamFibre R K)

/-- The formal de Rham periods of the category of perfect realizations: generators
`[X, η, ω]^𝔡𝔯` with `η` a functional on the de Rham module and `ω` in the de Rham module. They
form a coalgebra. -/
abbrev DeRhamPeriods : Type _ :=
  MatrixCoeff (deRhamFibre.{u, v, w} R K) (deRhamFibre R K)

variable {R K}

/-- The formal period `[X, γ, ω]^𝔪` of a perfect realization. -/
noncomputable def pm (X : PerfectRealization.{u, v, w} R K) (γ : Dual R X.B) (ω : X.dR) :
    Periods R K :=
  MatrixCoeff.mk (bettiFibre R K) (deRhamFibre R K) X γ ω

/-- The formal de Rham period `[X, η, ω]^𝔡𝔯` of a perfect realization. -/
noncomputable def pdr (X : PerfectRealization.{u, v, w} R K) (η : Dual R X.dR) (ω : X.dR) :
    DeRhamPeriods R K :=
  MatrixCoeff.mk (deRhamFibre R K) (deRhamFibre R K) X η ω

variable (R K) in
/-- The period map on the formal periods of perfect realizations: `[X, γ, ω]^𝔪 ↦ ∫_γ ω`. -/
noncomputable def per : Periods.{u, v, w} R K →ₗ[R] K :=
  (comparison R K).per

variable (R K) in
/-- The inverse period map, the period map of the inverse comparison: it sends the generator
`[X, η, x]`, with `η` a functional on the de Rham module and `x` in the Betti module, to the
inverse period `Q η x`. -/
noncomputable def invPer :
    MatrixCoeff (deRhamFibre.{u, v, w} R K) (bettiFibre R K) →ₗ[R] K :=
  (invComparison R K).per

variable (R K) in
/-- The coaction of the formal de Rham periods of perfect realizations on their formal periods,
`Δ : 𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯`. -/
noncomputable def coaction :
    Periods.{u, v, w} R K →ₗ[R] Periods R K ⊗[R] DeRhamPeriods R K :=
  MatrixCoeff.comul (bettiFibre R K) (deRhamFibre R K) (deRhamFibre R K)

@[simp]
theorem per_pm (X : PerfectRealization.{u, v, w} R K) (γ : Dual R X.B) (ω : X.dR) :
    per R K (pm X γ ω) = X.period γ ω :=
  Comparison.per_mk (comparison R K) X γ ω

@[simp]
theorem invPer_mk (X : PerfectRealization.{u, v, w} R K) (η : Dual R X.dR) (x : X.B) :
    invPer R K (MatrixCoeff.mk (deRhamFibre R K) (bettiFibre R K) X η x) = X.invPeriod η x :=
  Comparison.per_mk (invComparison R K) X η x

@[simp]
theorem pm_zero_left (X : PerfectRealization.{u, v, w} R K) (ω : X.dR) : pm X 0 ω = 0 :=
  MatrixCoeff.mk_zero_left (F := bettiFibre R K) (G := deRhamFibre R K) X ω

@[simp]
theorem pm_zero_right (X : PerfectRealization.{u, v, w} R K) (γ : Dual R X.B) : pm X γ 0 = 0 :=
  MatrixCoeff.mk_zero_right (F := bettiFibre R K) (G := deRhamFibre R K) X γ

@[simp]
theorem pdr_zero_left (X : PerfectRealization.{u, v, w} R K) (ω : X.dR) : pdr X 0 ω = 0 :=
  MatrixCoeff.mk_zero_left (F := deRhamFibre R K) (G := deRhamFibre R K) X ω

@[simp]
theorem pdr_zero_right (X : PerfectRealization.{u, v, w} R K) (η : Dual R X.dR) :
    pdr X η 0 = 0 :=
  MatrixCoeff.mk_zero_right (F := deRhamFibre R K) (G := deRhamFibre R K) X η

/-- A morphism can be moved from the cycle to the form. -/
theorem pm_comp {X Y : PerfectRealization.{u, v, w} R K} (f : X ⟶ Y) (γ : Dual R Y.B)
    (ω : X.dR) : pm X (γ ∘ₗ Hom.betti f) ω = pm Y γ (Hom.deRham f ω) :=
  MatrixCoeff.mk_comp (F := bettiFibre R K) (G := deRhamFibre R K) f γ ω

/-- A morphism can be moved from the functional to the form. -/
theorem pdr_comp {X Y : PerfectRealization.{u, v, w} R K} (f : X ⟶ Y) (η : Dual R Y.dR)
    (ω : X.dR) : pdr X (η ∘ₗ Hom.deRham f) ω = pdr Y η (Hom.deRham f ω) :=
  MatrixCoeff.mk_comp (F := deRhamFibre R K) (G := deRhamFibre R K) f η ω

/-- The coaction formula for formal periods of perfect realizations, in any basis `(dⱼ)` of the
de Rham module: `Δ [X, γ, ω]^𝔪 = ∑ j, [X, γ, dⱼ]^𝔪 ⊗ [X, dⱼ*, ω]^𝔡𝔯`. -/
theorem coaction_pm (X : PerfectRealization.{u, v, w} R K) {κ : Type*} [Fintype κ]
    (d : Basis κ R X.dR) (γ : Dual R X.B) (ω : X.dR) :
    coaction R K (pm X γ ω) = ∑ j, pm X γ (d j) ⊗ₜ[R] pdr X (d.coord j) ω :=
  MatrixCoeff.comul_mk (F := bettiFibre R K) (G := deRhamFibre R K) (H := deRhamFibre R K) d γ ω

/-- The comultiplication of formal de Rham periods of perfect realizations, in any basis of the
de Rham module. -/
theorem comul_pdr (X : PerfectRealization.{u, v, w} R K) {κ : Type*} [Fintype κ]
    (d : Basis κ R X.dR) (η : Dual R X.dR) (ω : X.dR) :
    Coalgebra.comul (R := R) (pdr X η ω) = ∑ j, pdr X η (d j) ⊗ₜ[R] pdr X (d.coord j) ω :=
  MatrixCoeff.comul_mk (F := deRhamFibre R K) (G := deRhamFibre R K) (H := deRhamFibre R K) d η ω

/-- The counit of formal de Rham periods evaluates the functional on the form. -/
@[simp]
theorem counit_pdr (X : PerfectRealization.{u, v, w} R K) (η : Dual R X.dR) (ω : X.dR) :
    Coalgebra.counit (R := R) (pdr X η ω) = η ω :=
  MatrixCoeff.counit_mk (F := deRhamFibre R K) X η ω

variable (R K) in
/-- The map from the formal periods of perfect realizations to the formal periods of all
realizations, which forgets that a realization is perfect: `[X, γ, ω]^𝔪 ↦ [X, γ, ω]^𝔪`. -/
noncomputable def toPeriods : Periods.{u, v, w} R K →ₗ[R] Realization.Periods R K :=
  MatrixCoeff.map (forget R K) (Realization.bettiFibre R K) (Realization.deRhamFibre R K)

variable (R K) in
/-- The map from the formal de Rham periods of perfect realizations to the formal de Rham
periods of all realizations: `[X, η, ω]^𝔡𝔯 ↦ [X, η, ω]^𝔡𝔯`. -/
noncomputable def toDeRhamPeriods :
    DeRhamPeriods.{u, v, w} R K →ₗ[R] Realization.DeRhamPeriods R K :=
  MatrixCoeff.map (forget R K) (Realization.deRhamFibre R K) (Realization.deRhamFibre R K)

@[simp]
theorem toPeriods_pm (X : PerfectRealization.{u, v, w} R K) (γ : Dual R X.B) (ω : X.dR) :
    toPeriods R K (pm X γ ω) = Realization.pm X.toRealization γ ω :=
  MatrixCoeff.map_mk (forget R K) (Realization.bettiFibre R K) (Realization.deRhamFibre R K) X γ ω

@[simp]
theorem toDeRhamPeriods_pdr (X : PerfectRealization.{u, v, w} R K) (η : Dual R X.dR)
    (ω : X.dR) : toDeRhamPeriods R K (pdr X η ω) = Realization.pdr X.toRealization η ω :=
  MatrixCoeff.map_mk (forget R K) (Realization.deRhamFibre R K) (Realization.deRhamFibre R K)
    X η ω

variable (R K) in
/-- The period map of perfect realizations is the restriction of the period map of all
realizations. -/
theorem per_eq_per_comp_toPeriods :
    per.{u, v, w} R K = Realization.per R K ∘ₗ toPeriods R K :=
  Comparison.per_comap (forget R K) (Realization.comparison R K)

variable (R K) in
/-- Forgetting that realizations are perfect commutes with the coaction. -/
theorem coaction_comp_toPeriods :
    Realization.coaction R K ∘ₗ toPeriods.{u, v, w} R K =
      TensorProduct.map (toPeriods R K) (toDeRhamPeriods R K) ∘ₗ coaction R K :=
  MatrixCoeff.comul_comp_map (forget R K) (Realization.bettiFibre R K)
    (Realization.deRhamFibre R K) (Realization.deRhamFibre R K)

variable (R K) in
/-- **The inverse period map is a left inverse of the period map for convolution**: splitting a
formal de Rham period through the Betti fibre, taking the inverse period of the left factor and
the period of the right factor, and multiplying, gives the counit. On generators this is the
identity `Q P = 1`. -/
theorem mul_invPer_per_comul :
    LinearMap.mul' R K ∘ₗ TensorProduct.map (invPer.{u, v, w} R K) (per R K) ∘ₗ
        MatrixCoeff.comul (deRhamFibre R K) (bettiFibre R K) (deRhamFibre R K) =
      Algebra.linearMap R K ∘ₗ MatrixCoeff.counit (deRhamFibre R K) := by
  rw [invPer, per, ← Comparison.per_comp, invComparison_comp_comparison, Comparison.per_refl]

variable (R K) in
/-- **The inverse period map is a right inverse of the period map for convolution**: splitting a
formal matrix coefficient of the Betti fibre through the de Rham fibre, taking the period of the
left factor and the inverse period of the right factor, and multiplying, gives the counit. On
generators this is the identity `P Q = 1`. -/
theorem mul_per_invPer_comul :
    LinearMap.mul' R K ∘ₗ TensorProduct.map (per.{u, v, w} R K) (invPer R K) ∘ₗ
        MatrixCoeff.comul (bettiFibre R K) (deRhamFibre R K) (bettiFibre R K) =
      Algebra.linearMap R K ∘ₗ MatrixCoeff.counit (bettiFibre R K) := by
  rw [invPer, per, ← Comparison.per_comp, comparison_comp_invComparison, Comparison.per_refl]

end FormalPeriods

section Matrix

/-! ### Matrix realizations -/

variable {m n : Type w'} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

variable (R) in
/-- **The perfect realization with period matrix `P` and inverse matrix `Q`.** Its underlying
realization is `Realization.ofMatrix R P`, with Betti module `m → R` and de Rham module `n → R`,
and its inverse period pairing has matrix `Q`: the `j`-th coordinate functional of the de Rham
module and the `i`-th basis vector of the Betti module pair to `Q j i`. The hypotheses are the
matrix identities `P Q = 1` and `Q P = 1`. The index types `m` and `n` are allowed to differ; the
square case is `m = n`. -/
noncomputable abbrev ofMatrix (P : m → n → K) (Q : n → m → K)
    (hPQ : ∀ i i', ∑ j, P i j * Q j i' = if i = i' then 1 else 0)
    (hQP : ∀ j j', ∑ i, Q j i * P i j' = if j = j' then 1 else 0) : PerfectRealization R K :=
  ofBases (Realization.ofMatrix R P) (Realization.matrixPairing R Q) (Pi.basisFun R m)
    (Pi.basisFun R n)
    (fun j j' => by simpa [Realization.basisFun_coord] using hQP j j')
    (fun i i' => by simpa [Realization.basisFun_coord] using hPQ i i')

variable (P : m → n → K) (Q : n → m → K)
  (hPQ : ∀ i i', ∑ j, P i j * Q j i' = if i = i' then 1 else 0)
  (hQP : ∀ j j', ∑ i, Q j i * P i j' = if j = j' then 1 else 0)

/-- The periods of a perfect matrix realization are the entries of its period matrix. -/
theorem ofMatrix_period_proj_single (i : m) (j : n) :
    (ofMatrix R P Q hPQ hQP).period (LinearMap.proj i) (Pi.single j 1) = P i j :=
  Realization.matrixPairing_proj_single P i j

/-- **The inverse periods of a perfect matrix realization are the entries of the inverse
matrix.** -/
theorem ofMatrix_invPeriod_proj_single (j : n) (i : m) :
    (ofMatrix R P Q hPQ hQP).invPeriod (LinearMap.proj j) (Pi.single i 1) = Q j i :=
  Realization.matrixPairing_proj_single Q j i

/-- The period map on the formal periods of a perfect matrix realization gives the entries of
the period matrix. -/
theorem per_pm_ofMatrix (i : m) (j : n) :
    per R K (pm (ofMatrix R P Q hPQ hQP) (LinearMap.proj i) (Pi.single j 1)) = P i j := by
  simp

/-- The inverse period map on the generators of a perfect matrix realization gives the entries
of the inverse matrix. -/
theorem invPer_mk_ofMatrix (j : n) (i : m) :
    invPer R K (MatrixCoeff.mk (deRhamFibre R K) (bettiFibre R K) (ofMatrix R P Q hPQ hQP)
      (LinearMap.proj j) (Pi.single i 1)) = Q j i := by
  simp

end Matrix

end PerfectRealization

end MotivicCoaction
