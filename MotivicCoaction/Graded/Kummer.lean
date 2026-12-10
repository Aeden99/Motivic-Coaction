/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Graded.Matrix
public import MotivicCoaction.Examples.Kummer

/-!
# The weights of the de Rham logarithm

The Kummer realization `K_x`, with period matrix `!![1, ℓ; 0, t]` (`ℓ = log x`, `t = 2πi`), is
an extension `0 → ℚ(0) → K_x → ℚ(-1) → 0` (`MotivicCoaction.Examples.Kummer`). Its de Rham module
is graded by weight, with `ω₀` (the image of the generator of `ℚ(0)`) of weight `0` and
`ω₁ = dz / z` of weight `2`, as the de Rham module of `ℚ(-1)` has weight `2`. This file builds
the three graded realizations and the two morphisms of the extension as morphisms of graded
realizations, and computes the weights of the de Rham periods:

* `1^𝔡𝔯 = [ℚ(0), ω*, ω]^𝔡𝔯` has weight `0 - 0 = 0`;
* `𝕃^𝔡𝔯 = [ℚ(-1), ω*, ω]^𝔡𝔯` has weight `2 - 2 = 0`;
* `log^𝔡𝔯 = [K_x, ω₀*, ω₁]^𝔡𝔯` has weight `2 - 0 = 2`.

This agrees with the coproduct `Δ log^𝔡𝔯 = 1^𝔡𝔯 ⊗ log^𝔡𝔯 + log^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`, whose two terms have
weights `0 + 2` and `2 + 0`, and with the vanishing of the counit on `log^𝔡𝔯`. The coproduct is
recomputed here among the formal de Rham periods of graded realizations, where only morphisms
preserving the weights give relations; both morphisms used are of this kind. Forgetting the
grading sends the three graded de Rham periods to those of `MotivicCoaction.Examples.Kummer`.

## Main definitions

* `MotivicCoaction.GradedKummer.unit`, `MotivicCoaction.GradedKummer.lefschetz`,
  `MotivicCoaction.GradedKummer.kummer`: the graded realizations `ℚ(0)`, `ℚ(-1)` and `K_x`.
* `MotivicCoaction.GradedKummer.ofUnit`, `MotivicCoaction.GradedKummer.toLefschetz`: the two
  morphisms of the extension, as morphisms of graded realizations.
* `MotivicCoaction.GradedKummer.onedr`, `MotivicCoaction.GradedKummer.lefdr`,
  `MotivicCoaction.GradedKummer.logdr`: the graded de Rham periods `1^𝔡𝔯`, `𝕃^𝔡𝔯`, `log^𝔡𝔯`.

## Main statements

* `MotivicCoaction.GradedKummer.onedr_mem_weight`, `MotivicCoaction.GradedKummer.lefdr_mem_weight`,
  `MotivicCoaction.GradedKummer.logdr_mem_weight`: the weights `0`, `0` and `2`.
* `MotivicCoaction.GradedKummer.comul_logdr`: `Δ log^𝔡𝔯 = 1^𝔡𝔯 ⊗ log^𝔡𝔯 + log^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`.
* `MotivicCoaction.GradedKummer.comul_logdr_mem_tensorGrading`: the coproduct of `log^𝔡𝔯` is
  homogeneous of weight `2`, term by term.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

namespace GradedKummer

open GradedRealization

universe u v

variable (R : Type u) (K : Type v) [CommRing R] [CommRing K] [Algebra R K]

/-- The graded unit realization `ℚ(0)`: period `1`, and its form has weight `0`. -/
noncomputable abbrev unit : GradedRealization.{u, v, u} R K :=
  ofMatrix R ![![(1 : K)]] ![0]

variable {K}

/-- The graded Lefschetz realization `ℚ(-1)`: period `t`, and its form has weight `2`. -/
noncomputable abbrev lefschetz (t : K) : GradedRealization.{u, v, u} R K :=
  ofMatrix R ![![t]] ![2]

/-- The graded Kummer realization: period matrix `!![1, ℓ; 0, t]`, with `ω₀` of weight `0` and
`ω₁ = dz / z` of weight `2`. -/
noncomputable abbrev kummer (ℓ t : K) : GradedRealization.{u, v, u} R K :=
  ofMatrix R ![![1, ℓ], ![0, t]] ![0, 2]

section Morphisms

/-- The de Rham component of the inclusion `ℚ(0) → K_x` sends the form of `ℚ(0)` to `ω₀`, which
has weight `0`. -/
theorem ofUnit_single (ℓ t : K) (j : Fin 1) :
    Realization.Hom.deRham (Kummer.ofUnit R ℓ t) (Pi.single j 1) ∈
      piWt R ![(0 : ℤ), 2] (![(0 : ℤ)] j) := by
  rw [Fin.fin_one_eq_zero j]
  have h : Realization.Hom.deRham (Kummer.ofUnit R ℓ t) (Pi.single 0 1) = Pi.single 0 1 := by
    simp [Kummer.ofUnit]
  rw [h]
  exact single_mem_piWt (d := ![(0 : ℤ), 2]) 0 1

/-- The de Rham component of the projection `K_x → ℚ(-1)` kills `ω₀` and sends `ω₁` to the form
of `ℚ(-1)`, which has weight `2`. -/
theorem toLefschetz_single (ℓ t : K) (j : Fin 2) :
    Realization.Hom.deRham (Kummer.toLefschetz R ℓ t) (Pi.single j 1) ∈
      piWt R ![(2 : ℤ)] (![(0 : ℤ), 2] j) := by
  fin_cases j
  · have h : Realization.Hom.deRham (Kummer.toLefschetz R ℓ t) (Pi.single 0 1) = 0 := by
      simp [Kummer.toLefschetz]
    simp only [Fin.zero_eta, h]
    exact zero_mem _
  · have h : Realization.Hom.deRham (Kummer.toLefschetz R ℓ t) (Pi.single 1 1) =
        Pi.single 0 1 := by
      simp [Kummer.toLefschetz]
    simp only [Fin.mk_one, h]
    exact single_mem_piWt (d := ![(2 : ℤ)]) 0 1

/-- The inclusion `ℚ(0) → K_x` of the unit into the Kummer realization, as a morphism of graded
realizations. -/
noncomputable def ofUnit (ℓ t : K) : unit R K ⟶ kummer R ℓ t where
  toHom := Kummer.ofUnit R ℓ t
  map_wt _ _ hx := map_mem_piWt _ (ofUnit_single R ℓ t) hx

/-- The projection `K_x → ℚ(-1)` of the Kummer realization onto the Lefschetz realization, as a
morphism of graded realizations. -/
noncomputable def toLefschetz (ℓ t : K) : kummer R ℓ t ⟶ lefschetz R t where
  toHom := Kummer.toLefschetz R ℓ t
  map_wt _ _ hx := map_mem_piWt _ (toLefschetz_single R ℓ t) hx

end Morphisms

section Periods

variable (K) in
/-- The graded de Rham period `1^𝔡𝔯 = [ℚ(0), ω*, ω]^𝔡𝔯`. -/
noncomputable def onedr : DeRhamPeriods.{u, v, u} R K :=
  pdr (unit R K) (LinearMap.proj 0) (Pi.single 0 1)

/-- The graded de Rham Lefschetz period `𝕃^𝔡𝔯 = [ℚ(-1), ω*, ω]^𝔡𝔯`. -/
noncomputable def lefdr (t : K) : DeRhamPeriods.{u, v, u} R K :=
  pdr (lefschetz R t) (LinearMap.proj 0) (Pi.single 0 1)

/-- The graded de Rham logarithm `log^𝔡𝔯 = [K_x, ω₀*, ω₁]^𝔡𝔯`. -/
noncomputable def logdr (ℓ t : K) : DeRhamPeriods.{u, v, u} R K :=
  pdr (kummer R ℓ t) (LinearMap.proj 0) (Pi.single 1 1)

variable (K) in
/-- Forgetting the grading sends `1^𝔡𝔯` to the de Rham period `1^𝔡𝔯` of realizations. -/
theorem toDeRhamPeriods_onedr : toDeRhamPeriods R K (onedr R K) = Kummer.onedr R K :=
  toDeRhamPeriods_pdr _ _ _

/-- Forgetting the grading sends `𝕃^𝔡𝔯` to the de Rham period `𝕃^𝔡𝔯` of realizations. -/
theorem toDeRhamPeriods_lefdr (t : K) : toDeRhamPeriods R K (lefdr R t) = Kummer.lefdr R t :=
  toDeRhamPeriods_pdr _ _ _

/-- Forgetting the grading sends `log^𝔡𝔯` to the de Rham period `log^𝔡𝔯` of realizations. -/
theorem toDeRhamPeriods_logdr (ℓ t : K) :
    toDeRhamPeriods R K (logdr R ℓ t) = Kummer.logdr R ℓ t :=
  toDeRhamPeriods_pdr _ _ _

end Periods

section Weights

variable (K) in
/-- **`1^𝔡𝔯` has weight `0`**: the form of `ℚ(0)` and its dual functional both have weight `0`. -/
theorem onedr_mem_weight : onedr R K ∈ weight R K 0 :=
  pdr_mem_weight (proj_mem_dualWt _ _ 0) (single_mem_wt _ _ 0 1) (by simp)

/-- **`𝕃^𝔡𝔯` has weight `0`**: the form of `ℚ(-1)` and its dual functional both have weight
`2`. -/
theorem lefdr_mem_weight (t : K) : lefdr R t ∈ weight R K 0 :=
  pdr_mem_weight (proj_mem_dualWt _ _ 0) (single_mem_wt _ _ 0 1) (by simp)

/-- **`log^𝔡𝔯` has weight `2`**: the form `ω₁` has weight `2` and the functional `ω₀*` has
weight `0`. -/
theorem logdr_mem_weight (ℓ t : K) : logdr R ℓ t ∈ weight R K 2 :=
  pdr_mem_weight (proj_mem_dualWt _ _ 0) (single_mem_wt _ _ 1 1) (by simp)

/-- The counit vanishes on `log^𝔡𝔯`, as it must on an element of nonzero weight. -/
theorem counit_logdr (ℓ t : K) : Coalgebra.counit (R := R) (logdr R ℓ t) = 0 :=
  counit_eq_zero_of_mem_weight (by norm_num) (logdr_mem_weight R ℓ t)

end Weights

section Coproduct

/-! ### The entries of the de Rham period matrix of the graded Kummer realization

The relations coming from the two graded morphisms identify two of the entries of
`P^𝔡𝔯 = !![1^𝔡𝔯, log^𝔡𝔯; 0, 𝕃^𝔡𝔯]`. -/

theorem pdr_kummer_zero_zero (ℓ t : K) :
    pdr (kummer R ℓ t) (LinearMap.proj 0) (Pi.single 0 1) = onedr R K := by
  have h := pdr_comp (ofUnit R ℓ t) (LinearMap.proj 0) (Pi.single 0 1)
  have h₁ : (LinearMap.proj 0 : Dual R (kummer R ℓ t).dR) ∘ₗ
      Realization.Hom.deRham (Hom.toHom (ofUnit R ℓ t)) = LinearMap.proj 0 := by
    ext
    simp [ofUnit, Kummer.ofUnit]
  have h₂ : Realization.Hom.deRham (Hom.toHom (ofUnit R ℓ t)) (Pi.single 0 1) =
      Pi.single 0 1 := by
    simp [ofUnit, Kummer.ofUnit]
  rw [h₁, h₂] at h
  exact h.symm

theorem pdr_kummer_one_one (ℓ t : K) :
    pdr (kummer R ℓ t) (LinearMap.proj 1) (Pi.single 1 1) = lefdr R t := by
  have h := pdr_comp (toLefschetz R ℓ t) (LinearMap.proj 0) (Pi.single 1 1)
  have h₁ : (LinearMap.proj 0 : Dual R (lefschetz R t).dR) ∘ₗ
      Realization.Hom.deRham (Hom.toHom (toLefschetz R ℓ t)) = LinearMap.proj 1 := by
    ext
    simp [toLefschetz, Kummer.toLefschetz]
  have h₂ : Realization.Hom.deRham (Hom.toHom (toLefschetz R ℓ t)) (Pi.single 1 1) =
      Pi.single 0 1 := by
    simp [toLefschetz, Kummer.toLefschetz]
  rw [h₁, h₂] at h
  exact h

/-- **The coproduct of the graded de Rham logarithm**:
`Δ log^𝔡𝔯 = 1^𝔡𝔯 ⊗ log^𝔡𝔯 + log^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`. -/
theorem comul_logdr (ℓ t : K) :
    Coalgebra.comul (R := R) (logdr R ℓ t) =
      onedr R K ⊗ₜ[R] logdr R ℓ t + logdr R ℓ t ⊗ₜ[R] lefdr R t := by
  rw [logdr, comul_pdr_ofMatrix, Fin.sum_univ_two, pdr_kummer_zero_zero, pdr_kummer_one_one]

/-- The graded de Rham Lefschetz period is group-like: `Δ 𝕃^𝔡𝔯 = 𝕃^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`. -/
theorem comul_lefdr (t : K) :
    Coalgebra.comul (R := R) (lefdr R t) = lefdr R t ⊗ₜ[R] lefdr R t := by
  rw [lefdr, comul_pdr_ofMatrix, Fin.sum_univ_one]

/-- **The coproduct of `log^𝔡𝔯` is homogeneous of weight `2`, term by term**: in
`Δ log^𝔡𝔯 = 1^𝔡𝔯 ⊗ log^𝔡𝔯 + log^𝔡𝔯 ⊗ 𝕃^𝔡𝔯` the first term has weights `(0, 2)` and the second
has weights `(2, 0)`. -/
theorem comul_logdr_mem_tensorGrading (ℓ t : K) :
    Coalgebra.comul (R := R) (logdr R ℓ t) ∈ tensorGrading (weight R K) (weight R K) 2 := by
  rw [comul_logdr]
  exact add_mem
    (tmul_mem_tensorGrading (onedr_mem_weight R K) (logdr_mem_weight R ℓ t) (by norm_num))
    (tmul_mem_tensorGrading (logdr_mem_weight R ℓ t) (lefdr_mem_weight R t) (by norm_num))

end Coproduct

end GradedKummer

end MotivicCoaction
