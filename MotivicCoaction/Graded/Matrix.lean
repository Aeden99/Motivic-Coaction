/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Graded.Weight

/-!
# Graded matrix realizations

A function `d : n → ℤ` grades the module `n → R`: the piece of weight `k` consists of the vectors
supported on the coordinates `j` with `d j = k`, so that the `j`-th standard basis vector has
weight `d j`. This file constructs this grading, as a `DirectSum.Decomposition`, and the graded
version of the matrix realization `Realization.ofMatrix R P`, in which the `j`-th form `ωⱼ` has
weight `d j`.

In a graded matrix realization the standard basis is homogeneous, so the coproduct of the de Rham
period matrix, `Δ P^𝔡𝔯 = P^𝔡𝔯 ⊗ P^𝔡𝔯`, is computed in a homogeneous basis: the entry
`[ωᵢ*, ωⱼ]^𝔡𝔯` has weight `d j - d i`, and each term `[ωᵢ*, ωₖ]^𝔡𝔯 ⊗ [ωₖ*, ωⱼ]^𝔡𝔯` of its coproduct
has weights `d k - d i` and `d j - d k`.

## Main definitions

* `MotivicCoaction.GradedRealization.piWt`: the grading of `n → R` by a weight function.
* `MotivicCoaction.GradedRealization.instDecompositionPiWt`: its decomposition.
* `MotivicCoaction.GradedRealization.ofMatrix`: the graded matrix realization.

## Main statements

* `MotivicCoaction.GradedRealization.map_mem_piWt`: a linear map that sends every basis vector
  to a vector of the same weight preserves the weight pieces.
* `MotivicCoaction.GradedRealization.pdr_ofMatrix_mem_weight`: the entry `[ωᵢ*, ωⱼ]^𝔡𝔯` has
  weight `d j - d i`.
* `MotivicCoaction.GradedRealization.comul_pdr_ofMatrix`: `Δ P^𝔡𝔯 = P^𝔡𝔯 ⊗ P^𝔡𝔯`.
* `MotivicCoaction.GradedRealization.comul_pdr_ofMatrix_mem_tensorGrading`: the coproduct of an
  entry is homogeneous, term by term.
-/

@[expose] public section

open scoped TensorProduct DirectSum

open Module

namespace MotivicCoaction

namespace GradedRealization

universe u v w'

section PiGrading

variable (R : Type u) [CommRing R] {n : Type w'} (d : n → ℤ)

/-- The piece of weight `k` of `n → R` for the grading in which the `j`-th standard basis vector
has weight `d j`: the vectors supported on the coordinates `j` with `d j = k`. -/
def piWt (k : ℤ) : Submodule R (n → R) where
  carrier := {x | ∀ j, d j ≠ k → x j = 0}
  add_mem' {x y} hx hy j hj := by rw [Pi.add_apply, hx j hj, hy j hj, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r x hx j hj := by rw [Pi.smul_apply, hx j hj, smul_zero]

/-- The projection of `n → R` onto its piece of weight `k`: the coordinates `j` with `d j ≠ k`
are set to zero. -/
def piProj (k : ℤ) : (n → R) →ₗ[R] (n → R) where
  toFun x j := if d j = k then x j else 0
  map_add' x y := by
    ext j
    by_cases h : d j = k <;> simp [h]
  map_smul' r x := by
    ext j
    by_cases h : d j = k <;> simp [h]

variable {R d}

theorem piProj_apply (k : ℤ) (x : n → R) (j : n) :
    piProj R d k x j = if d j = k then x j else 0 :=
  rfl

theorem piProj_mem (k : ℤ) (x : n → R) : piProj R d k x ∈ piWt R d k := fun j hj => by
  simp [piProj_apply, hj]

theorem piProj_of_mem {k : ℤ} {x : n → R} (hx : x ∈ piWt R d k) : piProj R d k x = x := by
  ext j
  by_cases h : d j = k
  · simp [piProj_apply, h]
  · simp [piProj_apply, h, hx j h]

theorem piProj_of_mem_ne {k k' : ℤ} {x : n → R} (hx : x ∈ piWt R d k) (h : k ≠ k') :
    piProj R d k' x = 0 := by
  ext j
  by_cases hj : d j = k'
  · simp [piProj_apply, hj, hx j fun h' => h (h'.symm.trans hj)]
  · simp [piProj_apply, hj]

/-- The standard basis vector `Pi.single j r` has weight `d j`. -/
theorem single_mem_piWt [DecidableEq n] (j : n) (r : R) : Pi.single j r ∈ piWt R d (d j) := by
  intro j' hj'
  have h : j' ≠ j := fun h => hj' (congrArg d h)
  simp [h]

/-- **A linear map that sends every standard basis vector to a vector of the same weight
preserves the weight pieces.** -/
theorem map_mem_piWt [Finite n] [DecidableEq n] {n' : Type*} {d' : n' → ℤ}
    (f : (n → R) →ₗ[R] (n' → R)) (hf : ∀ j, f (Pi.single j 1) ∈ piWt R d' (d j)) {k : ℤ}
    {x : n → R} (hx : x ∈ piWt R d k) : f x ∈ piWt R d' k := by
  cases nonempty_fintype n
  rw [pi_eq_sum_univ' x, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : d j = k
  · rw [map_smul]
    exact Submodule.smul_mem _ _ (hj ▸ hf j)
  · rw [hx j hj, zero_smul, map_zero]
    exact zero_mem _

variable (R d) [Fintype n]

/-- The decomposition of `n → R` into its weight pieces, `x ↦ ∑ k, piProj k x`, the sum running
over the weights that occur. -/
noncomputable def piDecompose : (n → R) →ₗ[R] ⨁ k, piWt R d k :=
  ∑ k ∈ Finset.univ.image d,
    DirectSum.lof R ℤ (fun k => piWt R d k) k ∘ₗ
      (piProj R d k).codRestrict (piWt R d k) (piProj_mem k)

theorem coeLinearMap_comp_piDecompose :
    DirectSum.coeLinearMap (piWt R d) ∘ₗ piDecompose R d = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun j => ?_
  simp only [LinearMap.comp_apply, piDecompose, LinearMap.sum_apply, map_sum,
    DirectSum.lof_eq_of, DirectSum.coeLinearMap_of, LinearMap.codRestrict_apply,
    Finset.sum_apply, piProj_apply, Finset.sum_ite_eq, Finset.mem_image_of_mem d
      (Finset.mem_univ j), ite_true, LinearMap.id_apply]

theorem piDecompose_comp_coeLinearMap :
    piDecompose R d ∘ₗ DirectSum.coeLinearMap (piWt R d) = LinearMap.id := by
  refine DirectSum.linearMap_ext R fun k => LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of,
    DirectSum.coeLinearMap_of]
  rw [piDecompose, LinearMap.sum_apply]
  have h₀ : ∀ k' ∈ Finset.univ.image d, k' ≠ k →
      (DirectSum.lof R ℤ (fun k => piWt R d k) k' ∘ₗ
        (piProj R d k').codRestrict (piWt R d k') (piProj_mem k')) y = 0 := by
    intro k' _ hk'
    have h : (piProj R d k').codRestrict (piWt R d k') (piProj_mem k') y = 0 :=
      Subtype.ext (piProj_of_mem_ne y.2 (Ne.symm hk'))
    rw [LinearMap.comp_apply, h, map_zero]
  by_cases hk : k ∈ Finset.univ.image d
  · rw [Finset.sum_eq_single_of_mem k hk h₀, LinearMap.comp_apply, DirectSum.lof_eq_of]
    congr 1
    exact Subtype.ext (piProj_of_mem y.2)
  · have hy : y = 0 := Subtype.ext <| funext fun j =>
      y.2 j fun h => hk (h ▸ Finset.mem_image_of_mem d (Finset.mem_univ j))
    rw [Finset.sum_eq_zero fun k' hk' => h₀ k' hk' fun h => hk (h ▸ hk'), hy, map_zero]

/-- The grading of `n → R` by a weight function `d`, as a direct sum decomposition. -/
noncomputable instance instDecompositionPiWt : DirectSum.Decomposition (piWt R d) :=
  DirectSum.Decomposition.ofLinearMap _ (piDecompose R d) (coeLinearMap_comp_piDecompose R d)
    (piDecompose_comp_coeLinearMap R d)

end PiGrading

section Matrix

variable {R : Type u} [CommRing R] {K : Type v} [AddCommGroup K] [Module R K]
variable {m n : Type w'} [Fintype m] [Fintype n] [DecidableEq m]

variable (R) in
/-- The graded matrix realization: the realization `Realization.ofMatrix R P`, with Betti module
`m → R`, de Rham module `n → R` and period matrix `P`, graded so that the `j`-th form
`ωⱼ = Pi.single j 1` has weight `d j`. -/
noncomputable abbrev ofMatrix (P : m → n → K) (d : n → ℤ) : GradedRealization R K where
  toRealization := Realization.ofMatrix R P
  wt := piWt R d

/-- The form `ωⱼ` of a graded matrix realization has weight `d j`. -/
theorem single_mem_wt [DecidableEq n] (P : m → n → K) (d : n → ℤ) (j : n) (r : R) :
    (Pi.single j r : n → R) ∈ (ofMatrix R P d).wt (d j) :=
  single_mem_piWt j r

/-- The coordinate functional `ωⱼ*` of a graded matrix realization has weight `d j`. -/
theorem proj_mem_dualWt (P : m → n → K) (d : n → ℤ) (j : n) :
    (LinearMap.proj j : Dual R (n → R)) ∈ (ofMatrix R P d).dualWt (d j) :=
  fun _ hk _ hx => hx j (Ne.symm hk)

variable [DecidableEq n]

/-- **The entry `[ωᵢ*, ωⱼ]^𝔡𝔯` of the de Rham period matrix of a graded matrix realization has
weight `d j - d i`.** -/
theorem pdr_ofMatrix_mem_weight (P : m → n → K) (d : n → ℤ) (i j : n) :
    pdr (ofMatrix R P d) (LinearMap.proj i) (Pi.single j 1) ∈ weight R K (d j - d i) :=
  pdr_mem_weight (proj_mem_dualWt P d i) (single_mem_wt P d j 1) rfl

/-- The comultiplication of the de Rham periods of a graded matrix realization is matrix
multiplication, `Δ P^𝔡𝔯 = P^𝔡𝔯 ⊗ P^𝔡𝔯`. -/
theorem comul_pdr_ofMatrix (P : m → n → K) (d : n → ℤ) (i j : n) :
    Coalgebra.comul (R := R) (pdr (ofMatrix R P d) (LinearMap.proj i) (Pi.single j 1)) =
      ∑ k, pdr (ofMatrix R P d) (LinearMap.proj i) (Pi.single k 1) ⊗ₜ[R]
        pdr (ofMatrix R P d) (LinearMap.proj k) (Pi.single j 1) := by
  rw [comul_pdr (ofMatrix R P d) (Pi.basisFun R n)]
  simp only [Pi.basisFun_apply, Realization.basisFun_coord]

/-- **The coproduct of an entry of the de Rham period matrix is homogeneous, term by term**: in
`Δ [ωᵢ*, ωⱼ]^𝔡𝔯 = ∑ k, [ωᵢ*, ωₖ]^𝔡𝔯 ⊗ [ωₖ*, ωⱼ]^𝔡𝔯` the two factors have weights `d k - d i`
and `d j - d k`, of sum `d j - d i`. -/
theorem comul_pdr_ofMatrix_mem_tensorGrading (P : m → n → K) (d : n → ℤ) (i j : n) :
    Coalgebra.comul (R := R) (pdr (ofMatrix R P d) (LinearMap.proj i) (Pi.single j 1)) ∈
      tensorGrading (weight R K) (weight R K) (d j - d i) := by
  rw [comul_pdr_ofMatrix]
  exact Submodule.sum_mem _ fun k _ => tmul_mem_tensorGrading
    (pdr_ofMatrix_mem_weight P d i k) (pdr_ofMatrix_mem_weight P d k j) (by omega)

/-- The counit of the de Rham periods of a graded matrix realization is the identity matrix. -/
theorem counit_pdr_ofMatrix (P : m → n → K) (d : n → ℤ) (i j : n) :
    Coalgebra.counit (R := R) (pdr (ofMatrix R P d) (LinearMap.proj i) (Pi.single j 1)) =
      if i = j then 1 else 0 := by
  simp [Pi.single_apply]

end Matrix

end GradedRealization

end MotivicCoaction
