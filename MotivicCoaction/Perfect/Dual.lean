/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Perfect.Tensor
public import MotivicCoaction.Tensor.Dual

/-!
# Duals of perfect realizations

Let `X = (B, dR, P)` be a perfect realization over `R` with periods in `K`, with inverse period
pairing `Q : dR* × B → K` (see `MotivicCoaction.Perfect.Basic`). Its *dual* `X^∨` has Betti module
`B*`, de Rham module `dR*`, period pairing `P^∨` and inverse period pairing `Q^∨` given by

`P^∨ (ev_x, η) = Q (η, x)`   and   `Q^∨ (ev_ω, γ) = P (γ, ω)`,

where `ev_x` is the functional `γ ↦ γ x` on `B*`. Every functional on `B*` is of this form, because
`B` is finite free and the evaluation map `B → B**` is an isomorphism (`Module.evalEquiv`), and
likewise for `dR`. In bases, with the rows of a period matrix indexed by cycles and its columns by
forms, the period matrix of `X^∨` is the transpose of the inverse of the period matrix of `X`:
`P^∨ = Qᵀ` and `Q^∨ = Pᵀ` (`PerfectRealization.dual_period_dualBasis`,
`PerfectRealization.dual_invPeriod_dualBasis`).

## Transposed pairings

Both pairings of `X^∨` come from one operation. The *transpose* of a pairing `p : A × N → K`, for
`N` finite free, is the pairing `pᵀ : N** × A → K` with `pᵀ (ev_n, a) = p (a, n)`
(`Pairing.transpose`). It reverses the composition of pairings of `MotivicCoaction.Perfect.Basic`,

`pᵀ ⬝ qᵀ = (q ⬝ p)ᵀ`   (`Pairing.comp_transpose`),

as the transposition of matrices reverses products, and it sends the evaluation pairing of `M` to
the evaluation pairing of `M*` (`Pairing.transpose_eval`). Hence `P^∨ = Qᵀ` and `Q^∨ = Pᵀ` satisfy
`Q^∨ ⬝ P^∨ = (Q ⬝ P)ᵀ = 1` and `P^∨ ⬝ Q^∨ = (P ⬝ Q)ᵀ = 1`, so that `X^∨` is again perfect.

## The structure morphisms

* The transpose of a morphism `f : X ⟶ Y` is the morphism `f^∨ : Y^∨ ⟶ X^∨` whose components are
  the transposes of the two linear maps of `f` (`PerfectRealization.dualMap`). It respects the
  period pairings of the duals because `f` respects the inverse period pairings
  (`PerfectRealization.invPeriod_comp`).
* The evaluation `ev X : X^∨ ⊗ X ⟶ 𝟙` is the contraction `γ ⊗ x ↦ γ x` on the Betti side and on
  the de Rham side (`PerfectRealization.ev`). It respects the period pairings because of the first
  inverse identity `Q P = 1`: the period of `X^∨ ⊗ X` along the contraction of the Betti modules
  is the contraction of the de Rham modules (`PerfectRealization.dual_tensor_period_contractLeft`).
* The coevaluation `coev X : 𝟙 ⟶ X ⊗ X^∨` sends `1` to the coevaluation element `∑ i, bᵢ ⊗ bᵢ*` of
  the Betti module and to that of the de Rham module (`PerfectRealization.coev`). It respects the
  period pairings because of the second inverse identity `P Q = 1`
  (`PerfectRealization.tensor_dual_period_coev`).

These are the data of duals in the tensor quiver of perfect realizations. The instances
`DualQuiver` and `Fibre.Dual` built from them, and the resulting Hopf algebra of formal de Rham
periods, are in `MotivicCoaction.Perfect.Hopf`.

## Main definitions

* `MotivicCoaction.Pairing.transpose`: the transpose of a pairing.
* `MotivicCoaction.PerfectRealization.dual`: the dual of a perfect realization.
* `MotivicCoaction.PerfectRealization.dualMap`: the transpose of a morphism.
* `MotivicCoaction.PerfectRealization.ev`, `MotivicCoaction.PerfectRealization.coev`: the
  evaluation and coevaluation morphisms.

## Main statements

* `MotivicCoaction.Pairing.comp_transpose`: transposition reverses the composition of pairings.
* `MotivicCoaction.Pairing.transpose_eval`: the transpose of an evaluation pairing.
* `MotivicCoaction.PerfectRealization.dual_period_eval`,
  `MotivicCoaction.PerfectRealization.dual_invPeriod_eval`: the two pairings of the dual.
* `MotivicCoaction.PerfectRealization.dualMap_id`,
  `MotivicCoaction.PerfectRealization.dualMap_comp`: transposition of morphisms is a contravariant
  functor.
* `MotivicCoaction.PerfectRealization.dual_tensor_period_contractLeft`,
  `MotivicCoaction.PerfectRealization.tensor_dual_period_coev`: the two period computations behind
  `ev` and `coev`.

## Implementation notes

The dual of a realization whose modules live in `Type w` has modules in `Type (max u w)`, where
`R : Type u`, so `dual` and `dualMap` go from `PerfectRealization.{u, v, w} R K` to
`PerfectRealization.{u, v, max u w} R K`. The evaluation and the coevaluation involve the unit
realization, whose modules are `R`, and are stated for `PerfectRealization.{u, v, u} R K`, as in
`MotivicCoaction.Perfect.Tensor`.

Inside the namespace `MotivicCoaction.PerfectRealization`, the name `coev` refers to the
coevaluation morphism of this file. The coevaluation element of a module is written
`MotivicCoaction.coev R M` there.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory TensorProduct

namespace MotivicCoaction

universe u v w

namespace Pairing

/-! ### Transposed pairings -/

variable {R : Type*} [CommRing R] {K : Type*} [CommRing K] [Algebra R K]

section Helpers

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The inverse of the evaluation isomorphism `M ≃ M**` sends the evaluation at `m` back to
`m`. -/
@[simp]
theorem evalEquiv_symm_eval [Module.IsReflexive R M] (m : M) :
    (evalEquiv R M).symm (Dual.eval R M m) = m :=
  (evalEquiv R M).symm_apply_apply m

/-- The coordinate functionals of the basis of `M*` dual to a basis `(bᵢ)` of `M` are the
evaluations at the `bᵢ`. -/
theorem coord_dualBasis {ι : Type*} [DecidableEq ι] [Finite ι] (b : Basis ι R M) (i : ι) :
    b.dualBasis.coord i = Dual.eval R M (b i) := by
  ext l
  simp [Basis.coord_apply]

/-- A functional on `R` is multiplication by its value at `1`. -/
theorem apply_eq_mul (γ : Dual R R) (r : R) : γ r = r * γ 1 := by
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- Composing a functional `M → R` with a functional on `R` multiplies it by the value at `1`. -/
theorem comp_eq_smul (γ : Dual R R) (φ : M →ₗ[R] R) : γ ∘ₗ φ = γ 1 • φ := by
  ext x
  rw [LinearMap.comp_apply, apply_eq_mul, LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- The contraction `γ ⊗ x ↦ γ x` in a finite basis `(bᵢ)` of `M`: it is the sum of the products
`ev_{bᵢ} ⊠ bᵢ*` of a functional on `M*` and a functional on `M`. -/
theorem contractLeft_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι R M) :
    contractLeft R M =
      ∑ i, dualDistrib R (Dual R M) M (Dual.eval R M (b i) ⊗ₜ[R] b.coord i) := by
  refine TensorProduct.ext' fun γ x => ?_
  rw [contractLeft_apply, LinearMap.sum_apply]
  simp only [dualDistrib_apply, Dual.eval_apply, Basis.coord_apply]
  exact (sum_apply_mul_repr b γ x).symm

end Helpers

section Transpose

variable {A N N' : Type*} [AddCommGroup A] [Module R A]
variable [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
variable [AddCommGroup N'] [Module R N'] [Module.Free R N'] [Module.Finite R N']

/-- The *transpose* of a pairing `p : A × N → K` with `N` finite free: the pairing `N** × A → K`
given by `pᵀ (ev_n, a) = p (a, n)`, where `ev_n` is the evaluation at `n`. Every functional on
`N*` is such an evaluation, because `N → N**` is an isomorphism (`Module.evalEquiv`). In bases
this is the transposition of matrices. -/
noncomputable def transpose (p : A →ₗ[R] N →ₗ[R] K) : Dual R (Dual R N) →ₗ[R] A →ₗ[R] K :=
  p.flip ∘ₗ (evalEquiv R N).symm.toLinearMap

theorem transpose_apply (p : A →ₗ[R] N →ₗ[R] K) (φ : Dual R (Dual R N)) (a : A) :
    transpose p φ a = p a ((evalEquiv R N).symm φ) :=
  rfl

/-- The defining formula of the transpose: `pᵀ (ev_n, a) = p (a, n)`. -/
@[simp]
theorem transpose_apply_eval (p : A →ₗ[R] N →ₗ[R] K) (n : N) (a : A) :
    transpose p (Dual.eval R N n) a = p a n := by
  rw [transpose_apply, evalEquiv_symm_eval]

/-- The evaluation isomorphism is natural: for a linear map `g : N → N'`, the double transpose
`φ ↦ φ ∘ g*` from `N**` to `N'**`, read through the isomorphisms `N ≃ N**` and `N' ≃ N'**`, is
`g`. -/
theorem evalEquiv_symm_comp_dualMap (g : N →ₗ[R] N') (φ : Dual R (Dual R N)) :
    (evalEquiv R N').symm (φ ∘ₗ g.dualMap) = g ((evalEquiv R N).symm φ) := by
  rw [LinearEquiv.symm_apply_eq]
  ext ψ
  rw [evalEquiv_apply, Dual.eval_apply, ← LinearMap.comp_apply ψ g, apply_evalEquiv_symm_apply]
  rfl

/-- The transpose is natural in the module that is dualized twice: for `g : N → N'`,
`pᵀ (φ ∘ g*) = (p ∘ g)ᵀ (φ)`, where `p ∘ g` is the pairing `(a, n) ↦ p (a, g n)`. -/
theorem transpose_comp_dualMap (p : A →ₗ[R] N' →ₗ[R] K) (g : N →ₗ[R] N')
    (φ : Dual R (Dual R N)) : transpose p (φ ∘ₗ g.dualMap) = transpose (p.compl₂ g) φ := by
  ext a
  rw [transpose_apply, transpose_apply, evalEquiv_symm_comp_dualMap, LinearMap.compl₂_apply]

variable (R K) in
/-- **The transpose of the evaluation pairing of `M` is the evaluation pairing of `M*`.** In
matrices, the transpose of the identity matrix is the identity matrix. -/
theorem transpose_eval (M : Type*) [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] : transpose (eval R K M) = eval R K (Dual R M) := by
  refine LinearMap.ext₂ fun φ γ => ?_
  rw [transpose_apply, eval_apply, eval_apply, apply_evalEquiv_symm_apply]

end Transpose

section Comp

variable {A V W : Type*} [AddCommGroup A] [Module R A]
variable [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
variable [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]

/-- **Transposition reverses the composition of pairings**: `pᵀ ⬝ qᵀ = (q ⬝ p)ᵀ`. In matrices,
the transpose of a product is the product of the transposes in the opposite order. The proof
computes the left side in the basis of `V*` dual to a basis of `V`. -/
theorem comp_transpose (q : A →ₗ[R] V →ₗ[R] K) (p : Dual R V →ₗ[R] W →ₗ[R] K) :
    comp (transpose p) (transpose q) = transpose (comp q p) := by
  classical
  refine LinearMap.ext₂ fun φ a => ?_
  rw [comp_apply (Free.chooseBasis R V).dualBasis, transpose_apply (comp q p),
    comp_apply (Free.chooseBasis R V)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord_dualBasis, transpose_apply_eval, transpose_apply, Basis.coe_dualBasis, mul_comm]

end Comp

section TensorPairing

variable {A W : Type*} [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
variable {V : Type*} [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

/-- The functional `γ ⊠ ev_x` on `V ⊗ V*` takes the value `γ x` on the coevaluation element. -/
theorem dualDistrib_coev (γ : Dual R V) (x : V) :
    dualDistrib R V (Dual R V) (γ ⊗ₜ[R] Dual.eval R V x) (coev R V) = γ x := by
  rw [coev_eq_sum (Free.chooseBasis R V), map_sum]
  simp only [dualDistrib_apply, Dual.eval_apply, Basis.coord_apply]
  exact sum_apply_mul_repr _ γ x

/-- **The contraction, paired by a tensor product of pairings, is a composite of pairings**: for
`q : A × V → K` and `p : V* × W → K`, the pairing `qᵀ ⊗ p` between `(V* ⊗ V)*` and `A ⊗ W` takes
the value `(q ⬝ p) (a, w)` on the contraction and `a ⊗ w`. -/
theorem tensorPairing_transpose_contractLeft (q : A →ₗ[R] V →ₗ[R] K)
    (p : Dual R V →ₗ[R] W →ₗ[R] K) (a : A) (w : W) :
    Realization.tensorPairing (transpose q) p (contractLeft R V) (a ⊗ₜ[R] w) = comp q p a w := by
  rw [contractLeft_eq_sum (Free.chooseBasis R V), comp_apply (Free.chooseBasis R V), map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Realization.tensorPairing_dualDistrib_tmul, transpose_apply_eval]

/-- **The coevaluation element, paired by a tensor product of pairings, is a composite of
pairings**: for `p : M* × V → K` and `q : V* × N → K`, the pairing `p ⊗ qᵀ` between
`(M ⊗ N*)*` and `V ⊗ V*` takes the value `(p ⬝ q) (γ, n)` on `γ ⊠ ev_n` and the coevaluation
element of `V`. -/
theorem tensorPairing_transpose_coev {M N : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Free R N]
    [Module.Finite R N] (p : Dual R M →ₗ[R] V →ₗ[R] K) (q : Dual R V →ₗ[R] N →ₗ[R] K)
    (γ : Dual R M) (n : N) :
    Realization.tensorPairing p (transpose q)
        (dualDistrib R M (Dual R N) (γ ⊗ₜ[R] Dual.eval R N n)) (coev R V) =
      comp p q γ n := by
  rw [coev_eq_sum (Free.chooseBasis R V), comp_apply (Free.chooseBasis R V), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Realization.tensorPairing_dualDistrib_tmul, transpose_apply_eval]

end TensorPairing

end Pairing

namespace PerfectRealization

open Realization (Hom)

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

section Dual

/-! ### The dual of a perfect realization -/

/-- **The dual of a perfect realization** `X = (B, dR, P)` with inverse period pairing `Q`: the
perfect realization with Betti module `B*`, de Rham module `dR*`, period pairing
`P^∨ (ev_x, η) = Q (η, x)` and inverse period pairing `Q^∨ (ev_ω, γ) = P (γ, ω)`. The two pairings
are the transposes `Qᵀ` and `Pᵀ`, and the two inverse identities for `X^∨` are the transposes of
those for `X`. -/
noncomputable abbrev dual (X : PerfectRealization.{u, v, w} R K) :
    PerfectRealization.{u, v, max u w} R K where
  B := Dual R X.B
  dR := Dual R X.dR
  period := Pairing.transpose X.invPeriod
  invPeriod := Pairing.transpose X.period
  invPeriod_comp_period := by
    change Pairing.comp (Pairing.transpose X.period) (Pairing.transpose X.invPeriod) =
      Pairing.eval R K (Dual R X.dR)
    rw [Pairing.comp_transpose, X.invPeriod_comp_period, Pairing.transpose_eval]
  period_comp_invPeriod := by
    change Pairing.comp (Pairing.transpose X.invPeriod) (Pairing.transpose X.period) =
      Pairing.eval R K (Dual R X.B)
    rw [Pairing.comp_transpose, X.period_comp_invPeriod, Pairing.transpose_eval]

variable (X : PerfectRealization.{u, v, w} R K)

/-- **The period pairing of the dual**: `P^∨ (ev_x, η) = Q (η, x)`. -/
theorem dual_period_eval (x : X.B) (η : Dual R X.dR) :
    (dual X).period (Dual.eval R X.B x) η = X.invPeriod η x :=
  Pairing.transpose_apply_eval X.invPeriod x η

/-- **The inverse period pairing of the dual**: `Q^∨ (ev_ω, γ) = P (γ, ω)`. -/
theorem dual_invPeriod_eval (ω : X.dR) (γ : Dual R X.B) :
    (dual X).invPeriod (Dual.eval R X.dR ω) γ = X.period γ ω :=
  Pairing.transpose_apply_eval X.period ω γ

/-- **The period matrix of the dual is the transpose of the inverse period matrix**: in the
bases dual to bases `(bᵢ)` of the Betti module and `(dⱼ)` of the de Rham module,
`P^∨ (bᵢ**, dⱼ*) = Q (dⱼ*, bᵢ)`. -/
theorem dual_period_dualBasis {ι κ : Type*} [DecidableEq ι] [Finite ι] [DecidableEq κ]
    [Finite κ] (b : Basis ι R X.B) (d : Basis κ R X.dR) (i : ι) (j : κ) :
    (dual X).period (b.dualBasis.coord i) (d.dualBasis j) = X.invPeriod (d.coord j) (b i) := by
  rw [Pairing.coord_dualBasis, Basis.coe_dualBasis, dual_period_eval]

/-- **The inverse period matrix of the dual is the transpose of the period matrix**: in the
bases dual to bases `(bᵢ)` of the Betti module and `(dⱼ)` of the de Rham module,
`Q^∨ (dⱼ**, bᵢ*) = P (bᵢ*, dⱼ)`. -/
theorem dual_invPeriod_dualBasis {ι κ : Type*} [DecidableEq ι] [Finite ι] [DecidableEq κ]
    [Finite κ] (b : Basis ι R X.B) (d : Basis κ R X.dR) (i : ι) (j : κ) :
    (dual X).invPeriod (d.dualBasis.coord j) (b.dualBasis i) = X.period (b.coord i) (d j) := by
  rw [Pairing.coord_dualBasis, Basis.coe_dualBasis, dual_invPeriod_eval]

end Dual

section DualMap

/-! ### The transpose of a morphism -/

variable {X Y Z : PerfectRealization.{u, v, w} R K}

/-- **The transpose of a morphism** `f : X ⟶ Y` of perfect realizations: the morphism
`f^∨ : Y^∨ ⟶ X^∨` whose Betti and de Rham components are the transposes `γ ↦ γ ∘ f_B` and
`η ↦ η ∘ f_dR` of those of `f`. It respects the period pairings of the duals, which are the
transposed inverse period pairings, because `f` respects the inverse period pairings
(`PerfectRealization.invPeriod_comp`). -/
def dualMap (f : X ⟶ Y) : dual Y ⟶ dual X where
  betti := (Hom.betti f).dualMap
  deRham := (Hom.deRham f).dualMap
  period_comp φ η := by
    change Pairing.transpose Y.invPeriod (φ ∘ₗ (Hom.betti f).dualMap) η =
      Pairing.transpose X.invPeriod φ ((Hom.deRham f).dualMap η)
    rw [Pairing.transpose_comp_dualMap, Pairing.transpose_apply, Pairing.transpose_apply,
      LinearMap.compl₂_apply, LinearMap.dualMap_apply', invPeriod_comp]

@[simp]
theorem dualMap_betti (f : X ⟶ Y) : Hom.betti (dualMap f) = (Hom.betti f).dualMap :=
  rfl

@[simp]
theorem dualMap_deRham (f : X ⟶ Y) : Hom.deRham (dualMap f) = (Hom.deRham f).dualMap :=
  rfl

/-- The transpose of the identity is the identity. -/
@[simp]
theorem dualMap_id (X : PerfectRealization.{u, v, w} R K) : dualMap (𝟙 X) = 𝟙 (dual X) :=
  hom_ext LinearMap.dualMap_id LinearMap.dualMap_id

/-- **Transposition reverses composition**: `(f ≫ g)^∨ = g^∨ ≫ f^∨`. -/
theorem dualMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) : dualMap (f ≫ g) = dualMap g ≫ dualMap f :=
  hom_ext rfl rfl

end DualMap

section Evaluation

/-! ### Evaluation and coevaluation -/

variable (X : PerfectRealization.{u, v, u} R K)

/-- **The period of `X^∨ ⊗ X` along the contraction** of the Betti modules is the contraction of
the de Rham modules, viewed in `K`: `(Qᵀ ⊗ P) (contraction, η ⊗ ω) = (Q ⬝ P) (η, ω) = η ω`. This
is the first inverse identity `Q P = 1`. -/
theorem dual_tensor_period_contractLeft :
    ((dual X).tensor X).period (contractLeft R X.B) =
      Algebra.linearMap R K ∘ₗ contractLeft R X.dR := by
  refine TensorProduct.ext' fun η ω => ?_
  change Realization.tensorPairing (Pairing.transpose X.invPeriod) X.period (contractLeft R X.B)
      (η ⊗ₜ[R] ω) = _
  rw [Pairing.tensorPairing_transpose_contractLeft, X.invPeriod_comp_period]
  rfl

/-- **The period of `X ⊗ X^∨` along any cycle and the coevaluation element** of the de Rham module
is the value of the cycle on the coevaluation element of the Betti module:
`(P ⊗ Qᵀ) (δ, ∑ⱼ dⱼ ⊗ dⱼ*) = δ (∑ᵢ bᵢ ⊗ bᵢ*)`. On `δ = γ ⊠ ev_x` this is the second inverse
identity `(P ⬝ Q) (γ, x) = γ x`. -/
theorem tensor_dual_period_coev (δ : Dual R (X.B ⊗[R] Dual R X.B)) :
    (X.tensor (dual X)).period δ (MotivicCoaction.coev R X.dR) =
      algebraMap R K (δ (MotivicCoaction.coev R X.B)) := by
  have h := Realization.dual_tensor_hom_ext (M := X.B) (N := Dual R X.B)
    (φ := (Realization.tensorPairing X.period (Pairing.transpose X.invPeriod)).flip
      (MotivicCoaction.coev R X.dR))
    (ψ := Algebra.linearMap R K ∘ₗ Dual.eval R _ (MotivicCoaction.coev R X.B)) fun γ φ => by
      obtain ⟨x, rfl⟩ := (evalEquiv R X.B).surjective φ
      rw [evalEquiv_apply, LinearMap.flip_apply, Pairing.tensorPairing_transpose_coev,
        X.period_comp_invPeriod, Pairing.eval_apply, LinearMap.comp_apply, Dual.eval_apply,
        Pairing.dualDistrib_coev, Algebra.linearMap_apply]
  exact LinearMap.congr_fun h δ

/-- **The evaluation morphism** `ev X : X^∨ ⊗ X ⟶ 𝟙`: on the Betti side and on the de Rham side it
is the contraction `γ ⊗ x ↦ γ x` of a module with its dual. It respects the period pairings
because of the first inverse identity `Q P = 1`, see
`PerfectRealization.dual_tensor_period_contractLeft`. -/
noncomputable def ev : (dual X).tensor X ⟶ tensorUnit R K where
  betti := contractLeft R X.B
  deRham := contractLeft R X.dR
  period_comp γ t := by
    change ((dual X).tensor X).period (γ ∘ₗ contractLeft R X.B) t =
      algebraMap R K (γ (contractLeft R X.dR t))
    rw [Pairing.comp_eq_smul, LinearMap.map_smul, LinearMap.smul_apply,
      dual_tensor_period_contractLeft, LinearMap.comp_apply, Algebra.linearMap_apply,
      Algebra.smul_def, ← map_mul, Pairing.apply_eq_mul γ (contractLeft R X.dR t), mul_comm]

/-- **The coevaluation morphism** `coev X : 𝟙 ⟶ X ⊗ X^∨`: on the Betti side it sends `1` to the
coevaluation element `∑ i, bᵢ ⊗ bᵢ*` of the Betti module, and on the de Rham side to that of the
de Rham module. It respects the period pairings because of the second inverse identity `P Q = 1`,
see `PerfectRealization.tensor_dual_period_coev`. -/
noncomputable def coev : tensorUnit R K ⟶ X.tensor (dual X) where
  betti := LinearMap.toSpanSingleton R _ (MotivicCoaction.coev R X.B)
  deRham := LinearMap.toSpanSingleton R _ (MotivicCoaction.coev R X.dR)
  period_comp δ r := by
    change algebraMap R K (δ (r • MotivicCoaction.coev R X.B)) =
      (X.tensor (dual X)).period δ (r • MotivicCoaction.coev R X.dR)
    rw [LinearMap.map_smul δ, LinearMap.map_smul ((X.tensor (dual X)).period δ),
      tensor_dual_period_coev, smul_eq_mul, Algebra.smul_def, map_mul]

@[simp]
theorem ev_betti : Hom.betti (ev X) = contractLeft R X.B :=
  rfl

@[simp]
theorem ev_deRham : Hom.deRham (ev X) = contractLeft R X.dR :=
  rfl

@[simp]
theorem coev_betti :
    Hom.betti (coev X) = LinearMap.toSpanSingleton R _ (MotivicCoaction.coev R X.B) :=
  rfl

@[simp]
theorem coev_deRham :
    Hom.deRham (coev X) = LinearMap.toSpanSingleton R _ (MotivicCoaction.coev R X.dR) :=
  rfl

end Evaluation

end PerfectRealization

end MotivicCoaction
