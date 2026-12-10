/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Realization
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Morphisms of matrix realizations

Let `P : m → n → K` and `P' : m' → n' → K` be period matrices, so that `ofMatrix R P` has Betti
module `m → R`, de Rham module `n → R`, cycles `γᵢ = LinearMap.proj i`, forms
`ωⱼ = Pi.single j 1`, and `∫_{γᵢ} ωⱼ = P i j` (see `MotivicCoaction.Realization.ofMatrix`).
Give a linear map from `m → R` to `m' → R` on the Betti side and a linear map from `n → R` to
`n' → R` on the de Rham side by their matrices `A : m' → m → R` and `D : n' → n → R` in the
standard bases. The cycle `γ'ᵢ` then pulls back to `∑ k, A i k • γₖ`, the form `ωⱼ` is sent to
`∑ l, D l j • ω'ₗ`, and the two maps respect the period pairings exactly when the two ways of
integrating agree:

`∑ k, A i k • P k j = ∑ l, D l j • P' i l`,   that is,   `A * P = P' * D`.

Such a pair is a morphism `homOfMatrices P P' A D h : ofMatrix R P ⟶ ofMatrix R P'`, and every
morphism between matrix realizations is of this form, with the matrices of its two linear maps
(`MotivicCoaction.Realization.sum_smul_eq_of_hom`, `MotivicCoaction.Realization.eq_homOfMatrices`).
The relation of formal periods attached to it says that the formal period matrices satisfy the
same identity,

`A * P^𝔪 = P'^𝔪 * D`,   `D * P^𝔡𝔯 = P'^𝔡𝔯 * D`,

where `P^𝔪 i j = [ofMatrix R P, γᵢ, ωⱼ]^𝔪` and `P^𝔡𝔯 k j = [ofMatrix R P, ωₖ*, ωⱼ]^𝔡𝔯`. To check
the compatibility with the periods it is enough to test it on a basis of the dual of the Betti
module and a basis of the de Rham module, because both sides are bilinear
(`MotivicCoaction.Realization.period_comp_of_basis`).

Two special cases are written out, because they are how extensions are built from blocks. In
both, `Q : m' → n' → K` is the submatrix of `P : m → n → K` on the rows `e : m' ↪ m` and the
columns `f : n' ↪ n`.

* *A block that is a subobject.* If the other rows of `P` vanish on the columns `f`, the
  inclusions along `e` and `f` form a morphism `ofMatrix R Q ⟶ ofMatrix R P`
  (`MotivicCoaction.Realization.blockIncl`). For an upper triangular `P` and initial segments `e`
  and `f` this is the inclusion of an upper left block.
* *A block that is a quotient.* If the rows `e` of `P` vanish outside the columns `f`, the
  restrictions along `e` and `f` form a morphism `ofMatrix R P ⟶ ofMatrix R Q`
  (`MotivicCoaction.Realization.blockProj`). For an upper triangular `P` and final segments `e`
  and `f` this is the projection onto a lower right block.

In both cases the relation of formal periods identifies the formal periods of the block with
formal periods of the big realization, and shows that the formal periods outside the block that
the morphism sees are zero.

## Main definitions

* `MotivicCoaction.Realization.homOfMatrices`: the morphism of matrix realizations given by two
  matrices with `A * P = P' * D`.
* `MotivicCoaction.Realization.blockIncl`: the inclusion of a block that is a subobject.
* `MotivicCoaction.Realization.blockProj`: the projection onto a block that is a quotient.

## Main statements

* `MotivicCoaction.Realization.period_comp_of_basis`: compatibility with the period pairings can
  be checked on bases.
* `MotivicCoaction.Realization.sum_smul_eq_of_hom`,
  `MotivicCoaction.Realization.eq_homOfMatrices`: every morphism of matrix realizations comes from
  two matrices with `A * P = P' * D`.
* `MotivicCoaction.Realization.sum_smul_pm_ofMatrix`,
  `MotivicCoaction.Realization.sum_smul_pdr_ofMatrix`: the relations `A * P^𝔪 = P'^𝔪 * D` and
  `D * P^𝔡𝔯 = P'^𝔡𝔯 * D` between generators.
* `MotivicCoaction.Realization.pm_blockIncl`, `MotivicCoaction.Realization.pm_blockProj` and
  their companions: the formal periods of a block are formal periods of the big realization.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

namespace Realization

universe u v w w'

variable {R : Type u} {K : Type v} [CommRing R] [AddCommGroup K] [Module R K]

section Linearity

/-! ### Linearity of the generators

The generators `[X, γ, ω]^𝔪` and `[X, η, ω]^𝔡𝔯` are linear in each slot. On matrix
realizations, whose modules are function types, `simp` does not find these lemmas, because the
type of the functional is stated through the realization; use them with `rw` or as terms. -/

variable (X : Realization.{u, v, w} R K)

theorem pm_add_left (γ γ' : Dual R X.B) (ω : X.dR) :
    pm X (γ + γ') ω = pm X γ ω + pm X γ' ω :=
  MatrixCoeff.mk_add_left (F := bettiFibre R K) (G := deRhamFibre R K) X γ γ' ω

theorem pm_add_right (γ : Dual R X.B) (ω ω' : X.dR) :
    pm X γ (ω + ω') = pm X γ ω + pm X γ ω' :=
  MatrixCoeff.mk_add_right (F := bettiFibre R K) (G := deRhamFibre R K) X γ ω ω'

theorem pm_smul_left (r : R) (γ : Dual R X.B) (ω : X.dR) : pm X (r • γ) ω = r • pm X γ ω :=
  MatrixCoeff.mk_smul_left (F := bettiFibre R K) (G := deRhamFibre R K) X r γ ω

theorem pm_smul_right (r : R) (γ : Dual R X.B) (ω : X.dR) : pm X γ (r • ω) = r • pm X γ ω :=
  MatrixCoeff.mk_smul_right (F := bettiFibre R K) (G := deRhamFibre R K) X r γ ω

theorem pm_sum_left {ι : Type*} (s : Finset ι) (γ : ι → Dual R X.B) (ω : X.dR) :
    pm X (∑ i ∈ s, γ i) ω = ∑ i ∈ s, pm X (γ i) ω :=
  MatrixCoeff.mk_sum_left (F := bettiFibre R K) (G := deRhamFibre R K) s γ ω

theorem pm_sum_right {ι : Type*} (s : Finset ι) (γ : Dual R X.B) (ω : ι → X.dR) :
    pm X γ (∑ i ∈ s, ω i) = ∑ i ∈ s, pm X γ (ω i) :=
  MatrixCoeff.mk_sum_right (F := bettiFibre R K) (G := deRhamFibre R K) s γ ω

theorem pdr_add_left (η η' : Dual R X.dR) (ω : X.dR) :
    pdr X (η + η') ω = pdr X η ω + pdr X η' ω :=
  MatrixCoeff.mk_add_left (F := deRhamFibre R K) (G := deRhamFibre R K) X η η' ω

theorem pdr_add_right (η : Dual R X.dR) (ω ω' : X.dR) :
    pdr X η (ω + ω') = pdr X η ω + pdr X η ω' :=
  MatrixCoeff.mk_add_right (F := deRhamFibre R K) (G := deRhamFibre R K) X η ω ω'

theorem pdr_smul_left (r : R) (η : Dual R X.dR) (ω : X.dR) : pdr X (r • η) ω = r • pdr X η ω :=
  MatrixCoeff.mk_smul_left (F := deRhamFibre R K) (G := deRhamFibre R K) X r η ω

theorem pdr_smul_right (r : R) (η : Dual R X.dR) (ω : X.dR) : pdr X η (r • ω) = r • pdr X η ω :=
  MatrixCoeff.mk_smul_right (F := deRhamFibre R K) (G := deRhamFibre R K) X r η ω

theorem pdr_sum_left {ι : Type*} (s : Finset ι) (η : ι → Dual R X.dR) (ω : X.dR) :
    pdr X (∑ i ∈ s, η i) ω = ∑ i ∈ s, pdr X (η i) ω :=
  MatrixCoeff.mk_sum_left (F := deRhamFibre R K) (G := deRhamFibre R K) s η ω

theorem pdr_sum_right {ι : Type*} (s : Finset ι) (η : Dual R X.dR) (ω : ι → X.dR) :
    pdr X η (∑ i ∈ s, ω i) = ∑ i ∈ s, pdr X η (ω i) :=
  MatrixCoeff.mk_sum_right (F := deRhamFibre R K) (G := deRhamFibre R K) s η ω

end Linearity

section Basis

/-- **Compatibility with the period pairings can be checked on bases.** Let `b` be a basis of the
Betti module of `Y` and `d` a basis of the de Rham module of `X`. Two linear maps `fB` and `fD`
satisfy `⟨γ ∘ fB, ω⟩ = ⟨γ, fD ω⟩` for all `γ` and `ω` as soon as they do for the coordinate
functionals of `b` and the vectors of `d`: both sides are bilinear in `(γ, ω)`, and the
coordinate functionals form a basis of the dual. -/
theorem period_comp_of_basis {X Y : Realization.{u, v, w} R K} {ι κ : Type*} [Finite ι]
    (b : Basis ι R Y.B) (d : Basis κ R X.dR) (fB : X.B →ₗ[R] Y.B) (fD : X.dR →ₗ[R] Y.dR)
    (h : ∀ i j, X.period (b.coord i ∘ₗ fB) (d j) = Y.period (b.coord i) (fD (d j)))
    (γ : Dual R Y.B) (ω : X.dR) : X.period (γ ∘ₗ fB) ω = Y.period γ (fD ω) := by
  classical
  have h' : X.period ∘ₗ fB.dualMap = Y.period.compl₂ fD :=
    b.dualBasis.ext fun i => d.ext fun j => by
      rw [LinearMap.comp_apply, LinearMap.dualMap_apply', LinearMap.compl₂_apply,
        Basis.coe_dualBasis]
      exact h i j
  exact LinearMap.congr_fun₂ h' γ ω

end Basis

section MulVecLin

variable {m m' : Type*} [Fintype m]

/-- The `i`-th coordinate of the linear map with matrix `A` is the combination of the coordinate
functionals with the coefficients of the `i`-th row of `A`. -/
theorem proj_comp_mulVecLin (A : Matrix m' m R) (i : m') :
    LinearMap.proj i ∘ₗ A.mulVecLin = ∑ k, A i k • LinearMap.proj k :=
  LinearMap.ext fun x => by
    simp [Matrix.mulVec, dotProduct, LinearMap.sum_apply]

/-- The linear map with matrix `A` sends the `k`-th standard basis vector to the combination of
the standard basis vectors with the coefficients of the `k`-th column of `A`. -/
theorem mulVecLin_single_one [DecidableEq m] [Fintype m'] [DecidableEq m'] (A : Matrix m' m R)
    (k : m) : A.mulVecLin (Pi.single k 1) = ∑ i, A i k • Pi.single i 1 := by
  ext i
  simp [Pi.single_apply]

end MulVecLin

section Matrix

variable {m n m' n' : Type w'} [Fintype m] [Fintype n] [DecidableEq m] [Fintype m'] [Fintype n']
  [DecidableEq m']

/-- The linear maps with matrices `A` and `D` respect the period pairings of `ofMatrix R P` and
`ofMatrix R P'` when `A * P = P' * D`. -/
theorem matrixPairing_comp_mulVecLin (P : m → n → K) (P' : m' → n' → K) (A : m' → m → R)
    (D : n' → n → R) (h : ∀ i j, ∑ k, A i k • P k j = ∑ l, D l j • P' i l)
    (γ : Dual R (m' → R)) (ω : n → R) :
    matrixPairing R P (γ ∘ₗ (Matrix.of A).mulVecLin) ω =
      matrixPairing R P' γ ((Matrix.of D).mulVecLin ω) := by
  classical
  refine period_comp_of_basis (X := ofMatrix R P) (Y := ofMatrix R P') (Pi.basisFun R m')
    (Pi.basisFun R n) _ _ (fun i j => ?_) γ ω
  rw [basisFun_coord, Pi.basisFun_apply, proj_comp_mulVecLin, mulVecLin_single_one]
  simpa [map_sum, LinearMap.sum_apply] using h i j

/-- **The morphism of matrix realizations given by two matrices.** For period matrices
`P : m → n → K` and `P' : m' → n' → K`, matrices `A : m' → m → R` and `D : n' → n → R` with
`A * P = P' * D` define a morphism `ofMatrix R P ⟶ ofMatrix R P'`: on the Betti side the linear
map with matrix `A`, on the de Rham side the linear map with matrix `D`. -/
noncomputable def homOfMatrices (P : m → n → K) (P' : m' → n' → K) (A : m' → m → R)
    (D : n' → n → R) (h : ∀ i j, ∑ k, A i k • P k j = ∑ l, D l j • P' i l) :
    ofMatrix R P ⟶ ofMatrix R P' where
  betti := (Matrix.of A).mulVecLin
  deRham := (Matrix.of D).mulVecLin
  period_comp := matrixPairing_comp_mulVecLin P P' A D h

variable (P : m → n → K) (P' : m' → n' → K) (A : m' → m → R) (D : n' → n → R)
  (h : ∀ i j, ∑ k, A i k • P k j = ∑ l, D l j • P' i l)

theorem homOfMatrices_betti : Hom.betti (homOfMatrices P P' A D h) = (Matrix.of A).mulVecLin :=
  rfl

theorem homOfMatrices_deRham :
    Hom.deRham (homOfMatrices P P' A D h) = (Matrix.of D).mulVecLin :=
  rfl

/-- On the Betti side the `k`-th basis vector goes to the `k`-th column of `A`. -/
@[simp]
theorem homOfMatrices_betti_single (k : m) :
    Hom.betti (homOfMatrices P P' A D h) (Pi.single k 1) = ∑ i, A i k • Pi.single i 1 :=
  mulVecLin_single_one (Matrix.of A) k

/-- On the de Rham side the `j`-th form goes to the `j`-th column of `D`. -/
@[simp]
theorem homOfMatrices_deRham_single [DecidableEq n] [DecidableEq n'] (j : n) :
    Hom.deRham (homOfMatrices P P' A D h) (Pi.single j 1) = ∑ l, D l j • Pi.single l 1 :=
  mulVecLin_single_one (Matrix.of D) j

/-- The `i`-th cycle pulls back to the `i`-th row of `A`. -/
@[simp]
theorem proj_comp_homOfMatrices_betti (i : m') :
    LinearMap.proj i ∘ₗ Hom.betti (homOfMatrices P P' A D h) = ∑ k, A i k • LinearMap.proj k :=
  proj_comp_mulVecLin (Matrix.of A) i

/-- The `l`-th coordinate functional of the de Rham module pulls back to the `l`-th row of `D`. -/
@[simp]
theorem proj_comp_homOfMatrices_deRham (l : n') :
    LinearMap.proj l ∘ₗ Hom.deRham (homOfMatrices P P' A D h) = ∑ j, D l j • LinearMap.proj j :=
  proj_comp_mulVecLin (Matrix.of D) l

/-- **Conversely, the matrices of a morphism of matrix realizations satisfy `A * P = P' * D`**,
where `A i k` is the `i`-th coordinate of the image of the `k`-th basis vector on the Betti side
and `D l j` the `l`-th coordinate of the image of the `j`-th form on the de Rham side. -/
theorem sum_smul_eq_of_hom [DecidableEq n] (f : ofMatrix R P ⟶ ofMatrix R P') (i : m') (j : n) :
    ∑ k, Hom.betti f (Pi.single k 1) i • P k j =
      ∑ l, Hom.deRham f (Pi.single j 1) l • P' i l := by
  have h := f.period_comp (LinearMap.proj i) (Pi.single j 1)
  change matrixPairing R P _ _ = matrixPairing R P' _ _ at h
  simpa [matrixPairing_apply, Pi.single_apply] using h

/-- **Every morphism of matrix realizations is given by its two matrices**: it is
`homOfMatrices` of the matrices of its linear maps on the Betti and on the de Rham side. -/
theorem eq_homOfMatrices [DecidableEq n] (f : ofMatrix R P ⟶ ofMatrix R P') :
    f = homOfMatrices P P' (fun i k => Hom.betti f (Pi.single k 1) i)
      (fun l j => Hom.deRham f (Pi.single j 1) l) (sum_smul_eq_of_hom P P' f) := by
  classical
  refine Hom.ext ((Pi.basisFun R m).ext fun k => ?_) ((Pi.basisFun R n).ext fun j => ?_)
  · rw [Pi.basisFun_apply, homOfMatrices_betti_single]
    ext i
    simp [Pi.single_apply]
  · rw [Pi.basisFun_apply, homOfMatrices_deRham_single]
    ext l
    simp [Pi.single_apply]

include h in
/-- **The relation between formal periods given by a morphism of matrix realizations.** If
`A * P = P' * D`, then the formal period matrices satisfy `A * P^𝔪 = P'^𝔪 * D`:
`∑ k, A i k • [ofMatrix R P, γₖ, ωⱼ]^𝔪 = ∑ l, D l j • [ofMatrix R P', γ'ᵢ, ω'ₗ]^𝔪`. -/
theorem sum_smul_pm_ofMatrix [DecidableEq n] [DecidableEq n'] (i : m') (j : n) :
    ∑ k, A i k • pm (ofMatrix R P) (LinearMap.proj k) (Pi.single j 1) =
      ∑ l, D l j • pm (ofMatrix R P') (LinearMap.proj i) (Pi.single l 1) := by
  have key := pm_comp (homOfMatrices P P' A D h) (LinearMap.proj i) (Pi.single j 1)
  rw [proj_comp_homOfMatrices_betti, homOfMatrices_deRham_single, pm_sum_left,
    pm_sum_right] at key
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    (key.trans (Finset.sum_congr rfl fun l _ => ?_))
  · exact (pm_smul_left _ _ _ _).symm
  · exact pm_smul_right _ _ _ _

include A h in
/-- **The relation between formal de Rham periods given by a morphism of matrix realizations.**
If `A * P = P' * D`, then the formal de Rham period matrices satisfy `D * P^𝔡𝔯 = P'^𝔡𝔯 * D`:
`∑ k, D i k • [ofMatrix R P, ωₖ*, ωⱼ]^𝔡𝔯 = ∑ l, D l j • [ofMatrix R P', ω'ᵢ*, ω'ₗ]^𝔡𝔯`. -/
theorem sum_smul_pdr_ofMatrix [DecidableEq n] [DecidableEq n'] (i : n') (j : n) :
    ∑ k, D i k • pdr (ofMatrix R P) (LinearMap.proj k) (Pi.single j 1) =
      ∑ l, D l j • pdr (ofMatrix R P') (LinearMap.proj i) (Pi.single l 1) := by
  have key := pdr_comp (homOfMatrices P P' A D h) (LinearMap.proj i) (Pi.single j 1)
  rw [proj_comp_homOfMatrices_deRham, homOfMatrices_deRham_single, pdr_sum_left,
    pdr_sum_right] at key
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    (key.trans (Finset.sum_congr rfl fun l _ => ?_))
  · exact (pdr_smul_left _ _ _ _).symm
  · exact pdr_smul_right _ _ _ _

end Matrix

section Block

/-! ### Blocks that are subobjects or quotients

Let `P : m → n → K` be a period matrix and `Q : m' → n' → K` its submatrix on the rows `e` and
the columns `f`, for embeddings `e : m' ↪ m` and `f : n' ↪ n`. -/

variable {m n m' n' : Type w'} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Fintype m'] [Fintype n'] [DecidableEq m']
variable (P : m → n → K) (Q : m' → n' → K) (e : m' ↪ m) (f : n' ↪ n)
  (hQ : ∀ i j, P (e i) (f j) = Q i j)

section Incl

variable (h₀ : ∀ i ∉ Set.range e, ∀ j, P i (f j) = 0)

variable (R) in
/-- **The inclusion of a block that is a subobject.** If `Q` is the submatrix of `P` on the rows
`e` and the columns `f`, and the other rows of `P` vanish on the columns `f`, then the linear maps
sending the `k`-th basis vector of `m' → R` to the `e k`-th basis vector of `m → R`, and the
`j`-th form of `n' → R` to the `f j`-th form of `n → R`, form a morphism
`ofMatrix R Q ⟶ ofMatrix R P`. For an upper triangular `P` and initial segments `e` and `f` this
is the inclusion of the upper left block. -/
noncomputable def blockIncl : ofMatrix R Q ⟶ ofMatrix R P :=
  homOfMatrices Q P (fun i k => if i = e k then 1 else 0) (fun l j => if l = f j then 1 else 0)
    fun i j => by
      by_cases hi : i ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hi
        simp [hQ]
      · have hne : ∀ k, i ≠ e k := fun k hk => hi ⟨k, hk.symm⟩
        simp [hne, h₀ i hi]

@[simp]
theorem blockIncl_betti_single (k : m') :
    Hom.betti (blockIncl R P Q e f hQ h₀) (Pi.single k 1) = Pi.single (e k) 1 := by
  rw [blockIncl, homOfMatrices_betti_single]
  simp

@[simp]
theorem blockIncl_deRham_single [DecidableEq n'] (j : n') :
    Hom.deRham (blockIncl R P Q e f hQ h₀) (Pi.single j 1) = Pi.single (f j) 1 := by
  rw [blockIncl, homOfMatrices_deRham_single]
  simp

@[simp]
theorem proj_comp_blockIncl_betti (i : m') :
    LinearMap.proj (e i) ∘ₗ Hom.betti (blockIncl R P Q e f hQ h₀) = LinearMap.proj i := by
  rw [blockIncl, proj_comp_homOfMatrices_betti]
  simp

theorem proj_comp_blockIncl_betti_of_notMem (i : m) (hi : i ∉ Set.range e) :
    LinearMap.proj i ∘ₗ Hom.betti (blockIncl R P Q e f hQ h₀) = 0 := by
  have hne : ∀ k, i ≠ e k := fun k hk => hi ⟨k, hk.symm⟩
  rw [blockIncl, proj_comp_homOfMatrices_betti]
  simp [hne]

@[simp]
theorem proj_comp_blockIncl_deRham (l : n') :
    LinearMap.proj (f l) ∘ₗ Hom.deRham (blockIncl R P Q e f hQ h₀) = LinearMap.proj l := by
  classical
  rw [blockIncl, proj_comp_homOfMatrices_deRham]
  simp

theorem proj_comp_blockIncl_deRham_of_notMem (l : n) (hl : l ∉ Set.range f) :
    LinearMap.proj l ∘ₗ Hom.deRham (blockIncl R P Q e f hQ h₀) = 0 := by
  have hne : ∀ j, l ≠ f j := fun j hj => hl ⟨j, hj.symm⟩
  rw [blockIncl, proj_comp_homOfMatrices_deRham]
  simp [hne]

variable (R)

include hQ h₀ in
/-- **The formal periods of a block that is a subobject are formal periods of the big
realization**: `[ofMatrix R P, γ_{e i}, ω_{f j}]^𝔪 = [ofMatrix R Q, γᵢ, ωⱼ]^𝔪`. -/
theorem pm_blockIncl [DecidableEq n'] (i : m') (j : n') :
    pm (ofMatrix R P) (LinearMap.proj (e i)) (Pi.single (f j) 1) =
      pm (ofMatrix R Q) (LinearMap.proj i) (Pi.single j 1) := by
  have key := pm_comp (blockIncl R P Q e f hQ h₀) (LinearMap.proj (e i)) (Pi.single j 1)
  rw [proj_comp_blockIncl_betti, blockIncl_deRham_single] at key
  exact key.symm

include hQ h₀ in
/-- The formal de Rham periods of a block that is a subobject are formal de Rham periods of the
big realization: `[ofMatrix R P, ω_{f l}*, ω_{f j}]^𝔡𝔯 = [ofMatrix R Q, ωₗ*, ωⱼ]^𝔡𝔯`. -/
theorem pdr_blockIncl [DecidableEq n'] (l j : n') :
    pdr (ofMatrix R P) (LinearMap.proj (f l)) (Pi.single (f j) 1) =
      pdr (ofMatrix R Q) (LinearMap.proj l) (Pi.single j 1) := by
  have key := pdr_comp (blockIncl R P Q e f hQ h₀) (LinearMap.proj (f l)) (Pi.single j 1)
  rw [proj_comp_blockIncl_deRham, blockIncl_deRham_single] at key
  exact key.symm

include h₀ in
omit [Fintype m'] [Fintype n'] [DecidableEq m'] in
/-- If the rows of `P` outside `e` vanish on the columns `f`, the corresponding formal periods
vanish: `[ofMatrix R P, γᵢ, ω_{f j}]^𝔪 = 0` for `i` outside the range of `e`. -/
theorem pm_blockIncl_of_notMem (i : m) (hi : i ∉ Set.range e) (j : n') :
    pm (ofMatrix R P) (LinearMap.proj i) (Pi.single (f j) 1) = 0 := by
  classical
  let : Fintype m' := Fintype.ofInjective e e.injective
  let : Fintype n' := Fintype.ofInjective f f.injective
  have key := pm_comp (blockIncl R P (fun i j => P (e i) (f j)) e f (fun _ _ => rfl) h₀)
    (LinearMap.proj i) (Pi.single j 1)
  rw [proj_comp_blockIncl_betti_of_notMem _ _ e f _ h₀ i hi, blockIncl_deRham_single,
    pm_zero_left] at key
  exact key.symm

include h₀ in
omit [Fintype m'] [Fintype n'] [DecidableEq m'] in
/-- If the rows of `P` outside `e` vanish on the columns `f`, the formal de Rham periods of the
coordinate functionals outside `f` on the forms `f` vanish:
`[ofMatrix R P, ωₗ*, ω_{f j}]^𝔡𝔯 = 0` for `l` outside the range of `f`. -/
theorem pdr_blockIncl_of_notMem (l : n) (hl : l ∉ Set.range f) (j : n') :
    pdr (ofMatrix R P) (LinearMap.proj l) (Pi.single (f j) 1) = 0 := by
  classical
  let : Fintype m' := Fintype.ofInjective e e.injective
  let : Fintype n' := Fintype.ofInjective f f.injective
  have key := pdr_comp (blockIncl R P (fun i j => P (e i) (f j)) e f (fun _ _ => rfl) h₀)
    (LinearMap.proj l) (Pi.single j 1)
  rw [proj_comp_blockIncl_deRham_of_notMem _ _ e f _ h₀ l hl, blockIncl_deRham_single,
    pdr_zero_left] at key
  exact key.symm

end Incl

section Proj

variable (h₀ : ∀ i, ∀ j ∉ Set.range f, P (e i) j = 0)

variable (R) in
/-- **The projection onto a block that is a quotient.** If `Q` is the submatrix of `P` on the rows
`e` and the columns `f`, and the rows `e` of `P` vanish outside the columns `f`, then restriction
of functions along `e` and along `f` is a morphism `ofMatrix R P ⟶ ofMatrix R Q`. On bases, the
cycle `γᵢ` of `ofMatrix R Q` pulls back to `γ_{e i}`, the form `ω_{f j}` goes to `ωⱼ`, and the
other forms go to zero. For an upper triangular `P` and final segments `e` and `f` this is the
projection onto the lower right block. -/
noncomputable def blockProj : ofMatrix R P ⟶ ofMatrix R Q :=
  homOfMatrices P Q (fun i k => if k = e i then 1 else 0) (fun l j => if j = f l then 1 else 0)
    fun i j => by
      classical
      by_cases hj : j ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hj
        simp [hQ]
      · have hne : ∀ l, j ≠ f l := fun l hl => hj ⟨l, hl.symm⟩
        simp [hne, h₀ i j hj]

@[simp]
theorem proj_comp_blockProj_betti (i : m') :
    LinearMap.proj i ∘ₗ Hom.betti (blockProj R P Q e f hQ h₀) = LinearMap.proj (e i) := by
  rw [blockProj, proj_comp_homOfMatrices_betti]
  simp

@[simp]
theorem blockProj_deRham_single [DecidableEq n'] (j : n') :
    Hom.deRham (blockProj R P Q e f hQ h₀) (Pi.single (f j) 1) = Pi.single j 1 := by
  rw [blockProj, homOfMatrices_deRham_single]
  simp

theorem blockProj_deRham_single_of_notMem (j : n) (hj : j ∉ Set.range f) :
    Hom.deRham (blockProj R P Q e f hQ h₀) (Pi.single j 1) = 0 := by
  classical
  have hne : ∀ l, j ≠ f l := fun l hl => hj ⟨l, hl.symm⟩
  rw [blockProj, homOfMatrices_deRham_single]
  simp [hne]

@[simp]
theorem proj_comp_blockProj_deRham (l : n') :
    LinearMap.proj l ∘ₗ Hom.deRham (blockProj R P Q e f hQ h₀) = LinearMap.proj (f l) := by
  rw [blockProj, proj_comp_homOfMatrices_deRham]
  simp

variable (R)

include hQ h₀ in
/-- **The formal periods of a block that is a quotient are formal periods of the big
realization**: `[ofMatrix R P, γ_{e i}, ω_{f j}]^𝔪 = [ofMatrix R Q, γᵢ, ωⱼ]^𝔪`. -/
theorem pm_blockProj [DecidableEq n'] (i : m') (j : n') :
    pm (ofMatrix R P) (LinearMap.proj (e i)) (Pi.single (f j) 1) =
      pm (ofMatrix R Q) (LinearMap.proj i) (Pi.single j 1) := by
  have key := pm_comp (blockProj R P Q e f hQ h₀) (LinearMap.proj i) (Pi.single (f j) 1)
  rw [proj_comp_blockProj_betti, blockProj_deRham_single] at key
  exact key

include hQ h₀ in
/-- The formal de Rham periods of a block that is a quotient are formal de Rham periods of the
big realization: `[ofMatrix R P, ω_{f l}*, ω_{f j}]^𝔡𝔯 = [ofMatrix R Q, ωₗ*, ωⱼ]^𝔡𝔯`. -/
theorem pdr_blockProj [DecidableEq n'] (l j : n') :
    pdr (ofMatrix R P) (LinearMap.proj (f l)) (Pi.single (f j) 1) =
      pdr (ofMatrix R Q) (LinearMap.proj l) (Pi.single j 1) := by
  have key := pdr_comp (blockProj R P Q e f hQ h₀) (LinearMap.proj l) (Pi.single (f j) 1)
  rw [proj_comp_blockProj_deRham, blockProj_deRham_single] at key
  exact key

include h₀ in
omit [Fintype m'] [Fintype n'] [DecidableEq m'] in
/-- If the rows `e` of `P` vanish outside the columns `f`, the corresponding formal periods
vanish: `[ofMatrix R P, γ_{e i}, ωⱼ]^𝔪 = 0` for `j` outside the range of `f`. -/
theorem pm_blockProj_of_notMem (i : m') (j : n) (hj : j ∉ Set.range f) :
    pm (ofMatrix R P) (LinearMap.proj (e i)) (Pi.single j 1) = 0 := by
  classical
  let : Fintype m' := Fintype.ofInjective e e.injective
  let : Fintype n' := Fintype.ofInjective f f.injective
  have key := pm_comp (blockProj R P (fun i j => P (e i) (f j)) e f (fun _ _ => rfl) h₀)
    (LinearMap.proj i) (Pi.single j 1)
  rw [proj_comp_blockProj_betti, blockProj_deRham_single_of_notMem _ _ e f _ h₀ j hj,
    pm_zero_right] at key
  exact key

include h₀ in
omit [Fintype m'] [Fintype n'] [DecidableEq m'] in
/-- If the rows `e` of `P` vanish outside the columns `f`, the formal de Rham periods of the
coordinate functionals `f` on the forms outside `f` vanish:
`[ofMatrix R P, ω_{f l}*, ωⱼ]^𝔡𝔯 = 0` for `j` outside the range of `f`. -/
theorem pdr_blockProj_of_notMem (l : n') (j : n) (hj : j ∉ Set.range f) :
    pdr (ofMatrix R P) (LinearMap.proj (f l)) (Pi.single j 1) = 0 := by
  classical
  let : Fintype m' := Fintype.ofInjective e e.injective
  let : Fintype n' := Fintype.ofInjective f f.injective
  have key := pdr_comp (blockProj R P (fun i j => P (e i) (f j)) e f (fun _ _ => rfl) h₀)
    (LinearMap.proj l) (Pi.single j 1)
  rw [proj_comp_blockProj_deRham, blockProj_deRham_single_of_notMem _ _ e f _ h₀ j hj,
    pdr_zero_right] at key
  exact key

end Proj

end Block

end Realization

end MotivicCoaction
