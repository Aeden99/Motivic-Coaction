/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Perfect.Hopf

/-!
# The single-valued dilogarithm

Let `a b c : K` and let `t` be a unit of `K`. The *perfect dilogarithm realization* `M` is the
perfect matrix realization (`PerfectRealization.ofMatrix`) with Betti and de Rham modules `R³`,
the unipotent period matrix `P` and its inverse `Q`,

`P = !![1, a, b; 0, t, t * c; 0, 0, t ^ 2]`,
`Q = !![1, -a * t⁻¹, (a * c - b) * t⁻²; 0, t⁻¹, -c * t⁻²; 0, 0, t⁻²]`.

The rows of `P` are indexed by cycles and its columns by the forms `d₀, d₁, d₂`, the basis vectors
of the de Rham module. With `a = Li₁ z = -log (1 - z)`, `b = Li₂ z`, `c = log z` and `t = 2πi`
this is the unipotent period matrix of the dilogarithm, with cycles as rows. Here `a`, `b` and
`c` are parameters: only their roles as `Li₁ z`, `Li₂ z` and `log z` are suggested, and no
analytic property of them is used. The function `Li₂` is not in Mathlib, and the cohomology from
which the dilogarithm comes is not constructed; the realization is the matrix realization with
this period matrix.

## The single-valued period matrix

Let `σ` be an endomorphism of the `R`-algebra `K` with `σ t = -t`, for instance complex
conjugation and `t = 2πi`. By `MotivicCoaction.Perfect.SingleValued`, the single-valued period of
the generator `[M, dⱼ*, dₖ]^𝔡𝔯` is the entry `(j, k)` of the matrix `σ(Q) P`. Since `σ` is a ring
homomorphism, `σ(Q)` is the inverse of `σ(P)`, so the single-valued period matrix is
`σ(P)⁻¹ P`. From `σ t = -t` one gets `σ (t⁻¹) = -t⁻¹`, hence

`σ(Q) = !![1, σ a * t⁻¹, (σ a * σ c - σ b) * t⁻²; 0, -t⁻¹, -σ c * t⁻²; 0, 0, t⁻²]`,

and multiplying by `P` gives (`PerfectDilog.sv_pdr_dilog`)

`σ(P)⁻¹ P = !![1, a + σ a, b - σ b + σ a * (c + σ c); 0, -1, -(c + σ c); 0, 0, 1]`.

For instance the corner entry is `b + σ a * t⁻¹ * (t * c) + (σ a * σ c - σ b) * t⁻² * t²`, which
is `b - σ b + σ a * (c + σ c)`. Writing `Li₁^𝔡𝔯 = [M, d₀*, d₁]^𝔡𝔯` and `Li₂^𝔡𝔯 = [M, d₀*, d₂]^𝔡𝔯`,

`sv (Li₁^𝔡𝔯) = a + σ a`   and   `sv (Li₂^𝔡𝔯) = b - σ b + σ a * (c + σ c)`.

## The Bloch–Wigner function

Over the complex numbers take `R = ℚ`, complex conjugation for `σ`, `t = 2πi`, `a = -log (1 - z)`
and `c = log z` with the principal branch of the logarithm, and `b` arbitrary. Then
`c + σ c = 2 log |z|` and `σ a = -log |1 - z| + i arg (1 - z)`, so

`sv (Li₂^𝔡𝔯) = -2 log |z| log |1 - z| + 2 i (Im b + arg (1 - z) log |z|)`

(`PerfectDilog.sv_li2dr_complex_re`, `PerfectDilog.sv_li2dr_complex_im`). When `b = Li₂ z`, the
number `sv (Li₂^𝔡𝔯)` is the single-valued dilogarithm `Li₂ z - Li₂ z̄ + log |z|² Li₁ z̄`, and its
imaginary part is twice the Bloch–Wigner function `D(z) = Im Li₂(z) + arg (1 - z) log |z|`. In the
same way `sv (Li₁^𝔡𝔯) = -log |1 - z|²` (`PerfectDilog.sv_li1dr_complex`). The formulas hold for
every `z`, with Mathlib's convention `log 0 = 0` at the points `z = 0` and `z = 1`.

## The entries of the matrix of de Rham periods

The upper left block of `P` is the Kummer matrix `!![1, a; 0, t]` and the entries below it vanish,
so the perfect Kummer realization `K_a` of `MotivicCoaction.Perfect.SingleValued` is a
subrealization of `M` (`PerfectDilog.ofKummer`). The last row of `P` is `(0, 0, t²)`, so `M` maps
onto the rank one realization `ℚ(-2)` with period `t²` (`PerfectDilog.toLefschetzSq`). For the
dilogarithm, `K_a` is the step `W₂ M` of the weight filtration and `ℚ(-2)` is the quotient
`M / W₂ M`. The relations attached to the two morphisms identify the entries of the matrix of
formal de Rham periods,

`P^𝔡𝔯 = !![1, Li₁^𝔡𝔯, Li₂^𝔡𝔯; 0, 𝕃^𝔡𝔯, (𝕃 log)^𝔡𝔯; 0, 0, 𝕃₂^𝔡𝔯]`,

where `Li₁^𝔡𝔯` is the de Rham logarithm of `K_a` (`PerfectDilog.li1dr_eq_logdr`), `𝕃^𝔡𝔯` is the
de Rham Lefschetz period, `(𝕃 log)^𝔡𝔯 = [M, d₁*, d₂]^𝔡𝔯` and `𝕃₂^𝔡𝔯` is the de Rham period of
`ℚ(-2)`. The matrix formula for the comultiplication then reads

`Δ Li₂^𝔡𝔯 = 1 ⊗ Li₂^𝔡𝔯 + Li₁^𝔡𝔯 ⊗ (𝕃 log)^𝔡𝔯 + Li₂^𝔡𝔯 ⊗ 𝕃₂^𝔡𝔯`

(`PerfectDilog.comul_li2dr`), and the antipode of `Li₁^𝔡𝔯` is that of the de Rham logarithm,
`S(Li₁^𝔡𝔯) = -Li₁^𝔡𝔯 * S(𝕃^𝔡𝔯)`.

## Main definitions

* `MotivicCoaction.PerfectDilog.dilogMatrix`, `MotivicCoaction.PerfectDilog.dilogInvMatrix`: the
  period matrix of the dilogarithm and its inverse.
* `MotivicCoaction.PerfectDilog.dilog`: the perfect dilogarithm realization.
* `MotivicCoaction.PerfectDilog.li1dr`, `MotivicCoaction.PerfectDilog.li2dr`,
  `MotivicCoaction.PerfectDilog.lefLogdr`: the formal de Rham periods `Li₁^𝔡𝔯`, `Li₂^𝔡𝔯` and
  `(𝕃 log)^𝔡𝔯`.
* `MotivicCoaction.PerfectDilog.ofKummer`, `MotivicCoaction.PerfectDilog.toLefschetzSq`: the
  inclusion of the Kummer realization and the projection onto `ℚ(-2)`.

## Main statements

* `MotivicCoaction.PerfectDilog.sv_pdr_dilog`: the single-valued period matrix `σ(P)⁻¹ P`.
* `MotivicCoaction.PerfectDilog.sv_li1dr`, `MotivicCoaction.PerfectDilog.sv_li2dr`:
  `sv (Li₁^𝔡𝔯) = a + σ a` and `sv (Li₂^𝔡𝔯) = b - σ b + σ a * (c + σ c)`.
* `MotivicCoaction.PerfectDilog.sv_li2dr_complex_im`,
  `MotivicCoaction.PerfectDilog.sv_li2dr_complex_re`: over the complex numbers, the imaginary part
  of the single-valued dilogarithm is twice the Bloch–Wigner function, and its real part is
  `-2 log |z| log |1 - z|`.
* `MotivicCoaction.PerfectDilog.li1dr_eq_logdr`: `Li₁^𝔡𝔯` is the de Rham logarithm of `K_a`.
* `MotivicCoaction.PerfectDilog.comul_li1dr`, `MotivicCoaction.PerfectDilog.comul_li2dr`,
  `MotivicCoaction.PerfectDilog.comul_lefLogdr`: the coproducts.
* `MotivicCoaction.PerfectDilog.antipode_li1dr`: the antipode of `Li₁^𝔡𝔯`.

## Implementation notes

The realization lives in `PerfectRealization.{u, v, u} R K`, where the Hopf algebra structure of
`MotivicCoaction.Perfect.Hopf` is available, so that `1`, products and the antipode of formal
de Rham periods make sense. The number `t⁻²` is written `((t⁻¹ : Kˣ) : K) ^ 2`. The period
`𝕃₂^𝔡𝔯` is `PerfectKummer.lefdr R (t ^ 2)`, the de Rham period of a separate rank one
realization. Identifying it with `(𝕃^𝔡𝔯)²`, and `(𝕃 log)^𝔡𝔯` with the product of `𝕃^𝔡𝔯` and the
de Rham logarithm of `c`, would need isomorphisms with tensor products of realizations, which are
not constructed here.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

universe u v

namespace PerfectDilog

open PerfectRealization PerfectKummer

open Realization (Hom)

variable (R : Type u) {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

section Matrices

/-! ### The period matrix and its inverse -/

/-- The unipotent period matrix `!![1, a, b; 0, t, t * c; 0, 0, t ^ 2]` of the dilogarithm, with
rows indexed by cycles and columns by forms. With `a = Li₁ z`, `b = Li₂ z`, `c = log z` and
`t = 2πi` it is the period matrix of the dilogarithm. -/
def dilogMatrix (a b c : K) (t : Kˣ) : Fin 3 → Fin 3 → K :=
  ![![1, a, b], ![0, (t : K), t * c], ![0, 0, (t : K) ^ 2]]

/-- The inverse `!![1, -a * t⁻¹, (a * c - b) * t⁻²; 0, t⁻¹, -c * t⁻²; 0, 0, t⁻²]` of the period
matrix of the dilogarithm, for a unit `t`. -/
def dilogInvMatrix (a b c : K) (t : Kˣ) : Fin 3 → Fin 3 → K :=
  ![![1, -a * ((t⁻¹ : Kˣ) : K), (a * c - b) * ((t⁻¹ : Kˣ) : K) ^ 2],
    ![0, ((t⁻¹ : Kˣ) : K), -c * ((t⁻¹ : Kˣ) : K) ^ 2], ![0, 0, ((t⁻¹ : Kˣ) : K) ^ 2]]

/-- The matrix `dilogInvMatrix a b c t` is a right inverse of the period matrix: `P Q = 1`. -/
theorem dilogMatrix_mul_dilogInvMatrix (a b c : K) (t : Kˣ) (i i' : Fin 3) :
    ∑ j, dilogMatrix a b c t i j * dilogInvMatrix a b c t j i' = if i = i' then 1 else 0 := by
  have h : (t : K) * ((t⁻¹ : Kˣ) : K) = 1 := Units.mul_inv t
  fin_cases i <;> fin_cases i' <;> simp [dilogMatrix, dilogInvMatrix, Fin.sum_univ_three]
  · ring
  · ring
  · linear_combination ((t : K) * ((t⁻¹ : Kˣ) : K) + 1) * h

/-- The matrix `dilogInvMatrix a b c t` is a left inverse of the period matrix: `Q P = 1`. -/
theorem dilogInvMatrix_mul_dilogMatrix (a b c : K) (t : Kˣ) (j j' : Fin 3) :
    ∑ i, dilogInvMatrix a b c t j i * dilogMatrix a b c t i j' = if j = j' then 1 else 0 := by
  have h : ((t⁻¹ : Kˣ) : K) * (t : K) = 1 := Units.inv_mul t
  fin_cases j <;> fin_cases j' <;> simp [dilogMatrix, dilogInvMatrix, Fin.sum_univ_three]
  · linear_combination ((a * c - b) * (((t⁻¹ : Kˣ) : K) * t) - b) * h
  · linear_combination (-c * (((t⁻¹ : Kˣ) : K) * t + 1)) * h
  · linear_combination (((t⁻¹ : Kˣ) : K) * t + 1) * h

end Matrices

/-! ### The realization and its formal de Rham periods -/

/-- **The perfect dilogarithm realization** `M`, with Betti and de Rham modules `R³`, period
matrix `dilogMatrix a b c t` and inverse period matrix `dilogInvMatrix a b c t`. The basis vectors
of its de Rham module are written `d₀, d₁, d₂`. -/
noncomputable abbrev dilog (a b c : K) (t : Kˣ) : PerfectRealization.{u, v, u} R K :=
  ofMatrix R (dilogMatrix a b c t) (dilogInvMatrix a b c t)
    (dilogMatrix_mul_dilogInvMatrix a b c t) (dilogInvMatrix_mul_dilogMatrix a b c t)

/-- The formal de Rham period `Li₁^𝔡𝔯 = [M, d₀*, d₁]^𝔡𝔯` of the dilogarithm realization, the
de Rham counterpart of the entry `a`, in the role of `Li₁ z = -log (1 - z)`. It is the de Rham
logarithm of the Kummer realization of `a` (`PerfectDilog.li1dr_eq_logdr`). -/
noncomputable def li1dr (a b c : K) (t : Kˣ) : DeRhamPeriods.{u, v, u} R K :=
  pdr (dilog R a b c t) (LinearMap.proj 0) (Pi.single 1 1)

/-- The formal de Rham period `Li₂^𝔡𝔯 = [M, d₀*, d₂]^𝔡𝔯` of the dilogarithm realization, the
de Rham counterpart of the entry `b`, in the role of `Li₂ z`. -/
noncomputable def li2dr (a b c : K) (t : Kˣ) : DeRhamPeriods.{u, v, u} R K :=
  pdr (dilog R a b c t) (LinearMap.proj 0) (Pi.single 2 1)

/-- The formal de Rham period `(𝕃 log)^𝔡𝔯 = [M, d₁*, d₂]^𝔡𝔯` of the dilogarithm realization, the
de Rham counterpart of the entry `t * c`, in the role of `2πi log z`. -/
noncomputable def lefLogdr (a b c : K) (t : Kˣ) : DeRhamPeriods.{u, v, u} R K :=
  pdr (dilog R a b c t) (LinearMap.proj 1) (Pi.single 2 1)

section SingleValued

/-! ### The single-valued period matrix -/

variable (σ : K →ₐ[R] K)

/-- **The single-valued period matrix of the dilogarithm.** If `σ t = -t`, the single-valued
periods of the generators `[M, dⱼ*, dₖ]^𝔡𝔯` are the entries of
`σ(P)⁻¹ P = !![1, a + σ a, b - σ b + σ a * (c + σ c); 0, -1, -(c + σ c); 0, 0, 1]`. -/
theorem sv_pdr_dilog (a b c : K) (t : Kˣ) (hσ : σ (t : K) = -t) (j k : Fin 3) :
    sv σ (pdr (dilog R a b c t) (LinearMap.proj j) (Pi.single k 1)) =
      ![![1, a + σ a, b - σ b + σ a * (c + σ c)], ![0, -1, -(c + σ c)], ![0, 0, 1]] j k := by
  have h := map_inv_mul_of_map_eq_neg R σ t hσ
  rw [sv_pdr_ofMatrix]
  fin_cases j <;> fin_cases k <;> simp [dilogMatrix, dilogInvMatrix, Fin.sum_univ_three]
  · linear_combination (-σ a) * h
  · linear_combination (-σ a * c + (σ a * σ c - σ b) * (σ ((t⁻¹ : Kˣ) : K) * t - 1)) * h
  · linear_combination h
  · linear_combination (c - σ c * (σ ((t⁻¹ : Kˣ) : K) * t - 1)) * h
  · linear_combination (σ ((t⁻¹ : Kˣ) : K) * t - 1) * h

/-- **The single-valued `Li₁`**: `sv (Li₁^𝔡𝔯) = a + σ a` when `σ t = -t`. For complex conjugation
and `a = -log (1 - z)` this is `-log |1 - z|²` (`PerfectDilog.sv_li1dr_complex`). -/
theorem sv_li1dr (a b c : K) (t : Kˣ) (hσ : σ (t : K) = -t) :
    sv σ (li1dr R a b c t) = a + σ a := by
  rw [li1dr, sv_pdr_dilog R σ a b c t hσ]
  simp

/-- **The single-valued dilogarithm**: `sv (Li₂^𝔡𝔯) = b - σ b + σ a * (c + σ c)` when `σ t = -t`.
For complex conjugation, `a = Li₁ z`, `b = Li₂ z` and `c = log z` this is
`Li₂ z - Li₂ z̄ + log |z|² Li₁ z̄`. -/
theorem sv_li2dr (a b c : K) (t : Kˣ) (hσ : σ (t : K) = -t) :
    sv σ (li2dr R a b c t) = b - σ b + σ a * (c + σ c) := by
  rw [li2dr, sv_pdr_dilog R σ a b c t hσ]
  simp

/-- The single-valued period of `(𝕃 log)^𝔡𝔯` is `-(c + σ c)` when `σ t = -t`. For complex
conjugation and `c = log z` this is `-log |z|²`, the product of the single-valued periods `-1` of
`𝕃^𝔡𝔯` and `log |z|²` of the de Rham logarithm of `z`. -/
theorem sv_lefLogdr (a b c : K) (t : Kˣ) (hσ : σ (t : K) = -t) :
    sv σ (lefLogdr R a b c t) = -(c + σ c) := by
  rw [lefLogdr, sv_pdr_dilog R σ a b c t hσ]
  simp

end SingleValued

section Complex

/-! ### The dilogarithm over the complex numbers

Here `R = ℚ`, `K = ℂ`, the endomorphism is complex conjugation, `t = 2πi`, `a = -log (1 - z)` and
`c = log z`, while `b` is arbitrary and stands for `Li₂ z`. -/

/-- Over the complex numbers, with `a = -log (1 - z)` and `t = 2πi`, the single-valued period of
`Li₁^𝔡𝔯` is the real number `-log |1 - z|²`. -/
theorem sv_li1dr_complex (z b : ℂ) :
    sv complexConj (li1dr ℚ (-Complex.log (1 - z)) b (Complex.log z) twoPiI) =
      -(Real.log (‖1 - z‖ ^ 2) : ℝ) := by
  rw [sv_li1dr ℚ complexConj _ _ _ twoPiI complexConj_twoPiI, complexConj_apply, Complex.add_conj,
    Complex.neg_re, Complex.log_re, Real.log_pow]
  push_cast
  ring

/-- **The real part of the single-valued dilogarithm.** Over the complex numbers, with
`a = -log (1 - z)`, `c = log z`, `t = 2πi` and any `b`, the real part of `sv (Li₂^𝔡𝔯)` is
`-2 log |z| log |1 - z|`. It does not depend on `b`. -/
theorem sv_li2dr_complex_re (z b : ℂ) :
    (sv complexConj (li2dr ℚ (-Complex.log (1 - z)) b (Complex.log z) twoPiI)).re =
      -2 * Real.log ‖z‖ * Real.log ‖1 - z‖ := by
  rw [sv_li2dr ℚ complexConj _ _ _ twoPiI complexConj_twoPiI]
  simp [Complex.log_re, Complex.log_im]
  ring

/-- **The single-valued dilogarithm and the Bloch–Wigner function.** Over the complex numbers,
with `a = -log (1 - z)`, `c = log z`, `t = 2πi` and `b` standing for `Li₂ z`, the imaginary part
of `sv (Li₂^𝔡𝔯)` is `2 (Im b + arg (1 - z) log |z|)`. For `b = Li₂ z` this is twice the
Bloch–Wigner function `D(z) = Im Li₂(z) + arg (1 - z) log |z|`. -/
theorem sv_li2dr_complex_im (z b : ℂ) :
    (sv complexConj (li2dr ℚ (-Complex.log (1 - z)) b (Complex.log z) twoPiI)).im =
      2 * (b.im + Complex.arg (1 - z) * Real.log ‖z‖) := by
  rw [sv_li2dr ℚ complexConj _ _ _ twoPiI complexConj_twoPiI]
  simp [Complex.log_re, Complex.log_im]
  ring

end Complex

section Morphisms

/-! ### The Kummer subrealization and the quotient `ℚ(-2)` -/

/-- The inclusion `K_a → M` of the perfect Kummer realization of `a`, with period matrix
`!![1, a; 0, t]`, into the dilogarithm realization. On the Betti and on the de Rham module it
sends `R²` onto the first two coordinates of `R³`. It is a morphism because the upper left block
of the period matrix of `M` is the Kummer matrix and the entries below that block vanish. -/
noncomputable def ofKummer (a b c : K) (t : Kˣ) : kummer R a t ⟶ dilog R a b c t where
  betti := LinearMap.single R (fun _ : Fin 3 => R) 0 ∘ₗ LinearMap.proj 0 +
    LinearMap.single R (fun _ : Fin 3 => R) 1 ∘ₗ LinearMap.proj 1
  deRham := LinearMap.single R (fun _ : Fin 3 => R) 0 ∘ₗ LinearMap.proj 0 +
    LinearMap.single R (fun _ : Fin 3 => R) 1 ∘ₗ LinearMap.proj 1
  period_comp γ ω := by
    simp [Realization.matrixPairing_apply, Fin.sum_univ_two, Fin.sum_univ_three, Pi.single_apply,
      dilogMatrix]

/-- The projection `M → ℚ(-2)` of the dilogarithm realization onto the rank one perfect
realization `PerfectKummer.lefschetz R (t ^ 2)`, whose period is `t²`. On the Betti and on the
de Rham module it is the last coordinate. It is a morphism because the last row of the period
matrix of `M` is `(0, 0, t²)`. -/
noncomputable def toLefschetzSq (a b c : K) (t : Kˣ) : dilog R a b c t ⟶ lefschetz R (t ^ 2) where
  betti := LinearMap.single R (fun _ : Fin 1 => R) 0 ∘ₗ LinearMap.proj 2
  deRham := LinearMap.single R (fun _ : Fin 1 => R) 0 ∘ₗ LinearMap.proj 2
  period_comp γ ω := by
    simp [Realization.matrixPairing_apply, Fin.sum_univ_three, Pi.single_apply, dilogMatrix]

/-- The formal de Rham periods of `M` in the upper left `2 × 2` block are those of the Kummer
realization of `a`. This is the relation attached to the morphism `PerfectDilog.ofKummer`. -/
theorem pdr_dilog_castSucc (a b c : K) (t : Kˣ) (i j : Fin 2) :
    pdr (dilog R a b c t) (LinearMap.proj i.castSucc) (Pi.single j.castSucc 1) =
      pdr (kummer R a t) (LinearMap.proj i) (Pi.single j 1) := by
  have h := pdr_comp (ofKummer R a b c t) (LinearMap.proj i.castSucc) (Pi.single j 1)
  have h₁ : (LinearMap.proj i.castSucc : Dual R (dilog R a b c t).dR) ∘ₗ
      Hom.deRham (ofKummer R a b c t) = LinearMap.proj i := by
    ext k
    fin_cases i <;> fin_cases k <;> simp [ofKummer]
  have h₂ : Hom.deRham (ofKummer R a b c t) (Pi.single j 1) = Pi.single j.castSucc 1 := by
    ext k
    fin_cases j <;> fin_cases k <;> simp [ofKummer]
  rw [h₁, h₂] at h
  exact h.symm

/-- The formal de Rham periods of `M` in the last row and the first two columns vanish. This is
the relation attached to the morphism `PerfectDilog.ofKummer`. -/
theorem pdr_dilog_two_castSucc (a b c : K) (t : Kˣ) (j : Fin 2) :
    pdr (dilog R a b c t) (LinearMap.proj 2) (Pi.single j.castSucc 1) = 0 := by
  have h := pdr_comp (ofKummer R a b c t) (LinearMap.proj 2) (Pi.single j 1)
  have h₁ : (LinearMap.proj 2 : Dual R (dilog R a b c t).dR) ∘ₗ
      Hom.deRham (ofKummer R a b c t) = 0 := by
    ext k
    fin_cases k <;> simp [ofKummer]
  have h₂ : Hom.deRham (ofKummer R a b c t) (Pi.single j 1) = Pi.single j.castSucc 1 := by
    ext k
    fin_cases j <;> fin_cases k <;> simp [ofKummer]
  rw [h₁, h₂, pdr_zero_left] at h
  exact h.symm

/-- `[M, d₀*, d₀]^𝔡𝔯 = 1`. -/
theorem pdr_dilog_zero_zero (a b c : K) (t : Kˣ) :
    pdr (dilog R a b c t) (LinearMap.proj 0) (Pi.single 0 1) = 1 := by
  simpa [pdr_kummer_zero_zero, onedr_eq_one] using pdr_dilog_castSucc R a b c t 0 0

/-- `[M, d₁*, d₀]^𝔡𝔯 = 0`. -/
theorem pdr_dilog_one_zero (a b c : K) (t : Kˣ) :
    pdr (dilog R a b c t) (LinearMap.proj 1) (Pi.single 0 1) = 0 := by
  simpa [pdr_kummer_one_zero] using pdr_dilog_castSucc R a b c t 1 0

/-- `[M, d₁*, d₁]^𝔡𝔯 = 𝕃^𝔡𝔯`, the de Rham Lefschetz period. -/
theorem pdr_dilog_one_one (a b c : K) (t : Kˣ) :
    pdr (dilog R a b c t) (LinearMap.proj 1) (Pi.single 1 1) = lefdr R t := by
  simpa [pdr_kummer_one_one] using pdr_dilog_castSucc R a b c t 1 1

/-- `[M, d₂*, d₀]^𝔡𝔯 = 0`. -/
theorem pdr_dilog_two_zero (a b c : K) (t : Kˣ) :
    pdr (dilog R a b c t) (LinearMap.proj 2) (Pi.single 0 1) = 0 := by
  simpa using pdr_dilog_two_castSucc R a b c t 0

/-- `[M, d₂*, d₁]^𝔡𝔯 = 0`. -/
theorem pdr_dilog_two_one (a b c : K) (t : Kˣ) :
    pdr (dilog R a b c t) (LinearMap.proj 2) (Pi.single 1 1) = 0 := by
  simpa using pdr_dilog_two_castSucc R a b c t 1

/-- `[M, d₂*, d₂]^𝔡𝔯 = 𝕃₂^𝔡𝔯`, the formal de Rham period of the rank one realization `ℚ(-2)` with
period `t²`. This is the relation attached to the morphism `PerfectDilog.toLefschetzSq`. -/
theorem pdr_dilog_two_two (a b c : K) (t : Kˣ) :
    pdr (dilog R a b c t) (LinearMap.proj 2) (Pi.single 2 1) = lefdr R (t ^ 2) := by
  have h := pdr_comp (toLefschetzSq R a b c t) (LinearMap.proj 0) (Pi.single 2 1)
  have h₁ : (LinearMap.proj 0 : Dual R (lefschetz R (t ^ 2)).dR) ∘ₗ
      Hom.deRham (toLefschetzSq R a b c t) = LinearMap.proj 2 := by
    ext k
    fin_cases k <;> simp [toLefschetzSq]
  have h₂ : Hom.deRham (toLefschetzSq R a b c t) (Pi.single 2 1) = Pi.single 0 1 := by
    simp [toLefschetzSq]
  rw [h₁, h₂] at h
  exact h

/-- **`Li₁^𝔡𝔯` is the de Rham logarithm of the Kummer realization of `a`**:
`[M, d₀*, d₁]^𝔡𝔯 = [K_a, d₀*, d₁]^𝔡𝔯`. -/
theorem li1dr_eq_logdr (a b c : K) (t : Kˣ) : li1dr R a b c t = logdr R a t := by
  rw [li1dr, logdr]
  simpa using pdr_dilog_castSucc R a b c t 0 1

end Morphisms

section Coproducts

/-! ### Coproducts and the antipode -/

/-- The coproduct of `Li₁^𝔡𝔯`: `Δ Li₁^𝔡𝔯 = 1 ⊗ Li₁^𝔡𝔯 + Li₁^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`, the coproduct of the
de Rham logarithm. -/
theorem comul_li1dr (a b c : K) (t : Kˣ) :
    Coalgebra.comul (R := R) (li1dr R a b c t) =
      1 ⊗ₜ[R] li1dr R a b c t + li1dr R a b c t ⊗ₜ[R] lefdr R t := by
  rw [li1dr_eq_logdr, comul_logdr_one]

/-- **The coproduct of the de Rham dilogarithm**:
`Δ Li₂^𝔡𝔯 = 1 ⊗ Li₂^𝔡𝔯 + Li₁^𝔡𝔯 ⊗ (𝕃 log)^𝔡𝔯 + Li₂^𝔡𝔯 ⊗ 𝕃₂^𝔡𝔯`. This is the matrix formula
`Δ [M, d₀*, d₂]^𝔡𝔯 = ∑ j, [M, d₀*, dⱼ]^𝔡𝔯 ⊗ [M, dⱼ*, d₂]^𝔡𝔯` with the diagonal entries identified
by the two morphisms. -/
theorem comul_li2dr (a b c : K) (t : Kˣ) :
    Coalgebra.comul (R := R) (li2dr R a b c t) =
      1 ⊗ₜ[R] li2dr R a b c t + li1dr R a b c t ⊗ₜ[R] lefLogdr R a b c t +
        li2dr R a b c t ⊗ₜ[R] lefdr R (t ^ 2) := by
  rw [li2dr, comul_pdr (dilog R a b c t) (Pi.basisFun R (Fin 3)), Fin.sum_univ_three]
  simp only [Pi.basisFun_apply, Realization.basisFun_coord, pdr_dilog_zero_zero,
    pdr_dilog_two_two]
  rfl

/-- The coproduct of `(𝕃 log)^𝔡𝔯`: `Δ (𝕃 log)^𝔡𝔯 = 𝕃^𝔡𝔯 ⊗ (𝕃 log)^𝔡𝔯 + (𝕃 log)^𝔡𝔯 ⊗ 𝕃₂^𝔡𝔯`. -/
theorem comul_lefLogdr (a b c : K) (t : Kˣ) :
    Coalgebra.comul (R := R) (lefLogdr R a b c t) =
      lefdr R t ⊗ₜ[R] lefLogdr R a b c t + lefLogdr R a b c t ⊗ₜ[R] lefdr R (t ^ 2) := by
  rw [lefLogdr, comul_pdr (dilog R a b c t) (Pi.basisFun R (Fin 3)), Fin.sum_univ_three]
  simp only [Pi.basisFun_apply, Realization.basisFun_coord, pdr_dilog_one_zero,
    pdr_dilog_one_one, pdr_dilog_two_two, TensorProduct.zero_tmul, zero_add]

/-- **The antipode of `Li₁^𝔡𝔯`**: `S(Li₁^𝔡𝔯) = -Li₁^𝔡𝔯 * S(𝕃^𝔡𝔯)`. This is the antipode of the
de Rham logarithm, `PerfectKummer.antipode_logdr`. -/
theorem antipode_li1dr (a b c : K) (t : Kˣ) :
    HopfAlgebra.antipode R (li1dr R a b c t) =
      -li1dr R a b c t * HopfAlgebra.antipode R (lefdr R t) := by
  rw [li1dr_eq_logdr, antipode_logdr]

end Coproducts

end PerfectDilog

end MotivicCoaction
