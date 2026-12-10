/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Examples.Dilogarithm
public import MotivicCoaction.Examples.KummerMonodromy

/-!
# The discontinuities of the dilogarithm

Let `M` be the dilogarithm realization of `MotivicCoaction.Examples.Dilogarithm`, with cycles
`γ₀, γ₁, γ₂`, forms `ω₀, ω₁, ω₂` and period matrix

`P = !![1, Li₁ x, Li₂ x; 0, 2πi, 2πi log x; 0, 0, (2πi)²]`,   `P i j = ∫_{γᵢ} ωⱼ`,

with `Li₁ x = -log (1 - x)`. Its entries are multivalued functions of `x ∈ ℂ ∖ {0, 1}`.

**Conventions.** The base point lies in the cut plane `ℂ ∖ ((-∞, 0] ∪ [1, ∞))`, where `Li₁`,
`Li₂` and `log` are the principal branches. `T₀` and `T₁` are analytic continuation along loops
that go once around `0` and once around `1` in the positive direction. Cycles are functionals on
the Betti module, and a monodromy acts on them by `γ ↦ γ ∘ T`. In these terms `T = 1 + N` is
unipotent, and the variations `N = T - 1` are as follows.

* Around `x = 1`, `1 - x` goes once around `0`, so `Li₁ ↦ Li₁ - 2πi` and
  `Li₂ ↦ Li₂ - 2πi log x`, and the other entries do not move. The first row of `P` becomes the
  first row minus the second: `γ₀ ∘ N₁ = -γ₁` and `γ₁ ∘ N₁ = γ₂ ∘ N₁ = 0`.
* Around `x = 0`, `log x ↦ log x + 2πi`, while `Li₁` and `Li₂` are holomorphic at `0`. The second
  row `(0, 2πi, 2πi log x)` becomes `(0, 2πi, 2πi log x + (2πi)²)`, the sum of the second and the
  third rows: `γ₁ ∘ N₀ = γ₂` and `γ₀ ∘ N₀ = γ₂ ∘ N₀ = 0`.

This is the convention of `MotivicCoaction.Examples.KummerMonodromy`, where the variation around
`0` of the Kummer object `K_x`, with rows `(1, log x)` and `(0, 2πi)`, is `γ₀ ∘ N = γ₁`. In both
cases `T P` is again the period matrix of the dilogarithm, with the continued entries in place of
the old ones (`MotivicCoaction.Dilog.period_monodromy₁`, `MotivicCoaction.Dilog.period_monodromy₀`).

**The diagram.** A variation changes periods, so it is not a morphism of realizations, and it is
not an endomorphism of the Betti fibre of all realizations. As in `KummerMonodromy`, the objects
involved are collected in a diagram of their own,

`K_{1/(1-x)} → M → K_x ⊗ ℚ(-1)`,

made of the inclusion `MotivicCoaction.Dilog.ofKummer` of the Kummer subobject `W₂ M` (the upper
left block of `P`) and the projection `MotivicCoaction.Dilog.toLower` onto the quotient
`M / W₀ M` (the lower right block). Both variations are endomorphisms of the Betti fibre of this
diagram, and their naturality with respect to the two arrows is proved. On the Kummer subobject
`N₀ = 0`, and `N₁` is minus the Kummer variation of `KummerMonodromy`, because `1 / (1 - x)` goes
around `0` in the negative direction when `x` goes around `1`. On the quotient `N₁ = 0`, and `N₀`
is the Kummer variation tensored with the identity of `ℚ(-1)`. Through `MatrixCoeff.mapLeft` the
variations act on the formal periods of the diagram; these actions are the discontinuities
`Disc₀` and `Disc₁`.

**The discontinuities.** Write `Li₂^𝔪`, `Li₁^𝔪`, `log^𝔪 𝕃^𝔪` and `(𝕃^𝔪)²` for the generators
`[M, γ₀, ω₂]`, `[M, γ₀, ω₁]`, `[M, γ₁, ω₂]` and `[M, γ₂, ω₂]` of the diagram. The discontinuities
act on the formal period matrix by `Disc P^𝔪 = N P^𝔪`, and in particular

`Disc₁ Li₂^𝔪 = -(log^𝔪 𝕃^𝔪)`,   `Disc₁ Li₁^𝔪 = -𝕃^𝔪`,

`Disc₀ Li₂^𝔪 = 0`,   `Disc₀ Li₁^𝔪 = 0`,   `Disc₀ (log^𝔪 𝕃^𝔪) = (𝕃^𝔪)²`.

The map `MatrixCoeff.map` to the formal periods of realizations sends these generators to
`Dilog.dilogm`, `Kummer.logm R li₁ t`, `Kummer.logm R ℓ t * Kummer.lefm R t` and
`Kummer.lefm R t ^ 2`. The period of `Disc₁ Li₂^𝔪` is `-2πi log x`: for `x > 1` this is the value
of `Li₂` on the lower side of the cut `[1, ∞)` minus its value on the upper side. The two
discontinuities do not commute, `Disc₀ Disc₁ Li₂^𝔪 = -(𝕃^𝔪)²` while `Disc₁ Disc₀ Li₂^𝔪 = 0`.

**The coaction.** By `MatrixCoeff.comul_comp_mapLeft`, `Δ ∘ Disc = (Disc ⊗ id) ∘ Δ` for both
discontinuities. Applied to the three-term coaction

`Δ Li₂^𝔪 = [M, γ₀, ω₀] ⊗ Li₂^𝔡𝔯 + Li₁^𝔪 ⊗ log^𝔡𝔯 𝕃^𝔡𝔯 + Li₂^𝔪 ⊗ (𝕃^𝔡𝔯)²`

this gives

`Δ (Disc₁ Li₂^𝔪) = -𝕃^𝔪 ⊗ log^𝔡𝔯 𝕃^𝔡𝔯 - log^𝔪 𝕃^𝔪 ⊗ (𝕃^𝔡𝔯)²`.

The first term drops out because `Disc₁ [M, γ₀, ω₀] = -[M, γ₁, ω₀]`, and the relation attached to
the projection `M → M / W₀ M` makes `[M, γ₁, ω₀]` vanish. The same identity holds among the
formal periods of realizations.

**What is not formalized.** As in `MotivicCoaction.Examples.Dilogarithm`, the entries of `P` are
parameters `li₁ li₂ ℓ t` in a commutative `R`-algebra `K`, not integrals. The monodromy matrices
are given, not derived from analytic continuation: that continuing `Li₁`, `Li₂` and `log` along
the two loops moves the entries as stated is the classical computation recalled above, and it is
not proved here. What is proved is that the given variations commute with the two arrows of the
diagram, that they move the period matrix as stated, and what follows from these two facts.

## Main definitions

* `MotivicCoaction.Dilog.Vertex`, `MotivicCoaction.Dilog.Arrow`,
  `MotivicCoaction.Dilog.diagram`: the dilogarithm diagram and its prefunctor to realizations.
* `MotivicCoaction.Dilog.bettiD`, `MotivicCoaction.Dilog.deRhamD`: its two fibres.
* `MotivicCoaction.Dilog.variation₀`, `MotivicCoaction.Dilog.variation₁`: the variations around
  `0` and `1`, as endomorphisms of the Betti fibre of the diagram.
* `MotivicCoaction.Dilog.disc₀`, `MotivicCoaction.Dilog.disc₁`: the discontinuities.
* `MotivicCoaction.Dilog.entryD`, `MotivicCoaction.Dilog.entryDR`: the generators
  `[M, γᵢ, ωⱼ]` and `[M, ωₖ*, ωⱼ]` of the diagram, with the named entries
  `MotivicCoaction.Dilog.dilogD`, `MotivicCoaction.Dilog.li₁D`, `MotivicCoaction.Dilog.logLefD`,
  `MotivicCoaction.Dilog.lefSqD` and their companions.
* `MotivicCoaction.Dilog.toPeriods`, `MotivicCoaction.Dilog.toDeRhamPeriods`: the maps to the
  formal periods and formal de Rham periods of realizations.

## Main statements

* `MotivicCoaction.Dilog.period_monodromy₁`, `MotivicCoaction.Dilog.period_monodromy₀`: the
  monodromies move the period matrix as stated.
* `MotivicCoaction.Dilog.variation₁_app_kummer`,
  `MotivicCoaction.Dilog.variation₀_app_quotient_apply`: consistency with
  `MotivicCoaction.Examples.KummerMonodromy`.
* `MotivicCoaction.Dilog.disc₁_dilogD`: `Disc₁ Li₂^𝔪 = -(log^𝔪 𝕃^𝔪)`, with
  `MotivicCoaction.Dilog.disc₁_li₁D`, `MotivicCoaction.Dilog.disc₀_dilogD`,
  `MotivicCoaction.Dilog.disc₀_li₁D`, `MotivicCoaction.Dilog.disc₀_logLefD` and their images
  `MotivicCoaction.Dilog.toPeriods_disc₁_dilogD` and so on.
* `MotivicCoaction.Dilog.per_disc₁_dilogD`: the period of `Disc₁ Li₂^𝔪` is `-t ℓ`.
* `MotivicCoaction.Dilog.comul_comp_disc₀`, `MotivicCoaction.Dilog.comul_comp_disc₁`:
  `Δ ∘ Disc = (Disc ⊗ id) ∘ Δ`.
* `MotivicCoaction.Dilog.comul_disc₁_dilogD`,
  `MotivicCoaction.Dilog.coaction_toPeriods_disc₁_dilogD`: the coaction of `Disc₁ Li₂^𝔪`.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

namespace Dilog

open Realization

universe u v

/-- The vertices of the dilogarithm diagram: the Kummer subobject `W₂ M = K_{1/(1-x)}`, the
dilogarithm `M`, and the quotient `M / W₀ M = K_x ⊗ ℚ(-1)`. -/
inductive Vertex : Type
  /-- The Kummer subobject `W₂ M`, the upper left block of the period matrix. -/
  | kummer
  /-- The dilogarithm `M`. -/
  | dilog
  /-- The quotient `M / W₀ M`, the lower right block of the period matrix. -/
  | quotient

/-- The arrows of the dilogarithm diagram: the inclusion `W₂ M → M` and the projection
`M → M / W₀ M`. -/
inductive Arrow : Vertex → Vertex → Type
  /-- The inclusion `W₂ M → M`. -/
  | incl : Arrow .kummer .dilog
  /-- The projection `M → M / W₀ M`. -/
  | proj : Arrow .dilog .quotient

/-- The dilogarithm diagram is a quiver whose arrows are the two arrows of `Arrow`. -/
instance : Quiver Vertex := ⟨Arrow⟩

variable (R : Type u) {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

/-- The realization attached to a vertex of the dilogarithm diagram. -/
noncomputable abbrev diagramObj (li₁ li₂ ℓ t : K) : Vertex → Realization.{u, v, u} R K
  | .kummer => Kummer.kummer R li₁ t
  | .dilog => dilog R li₁ li₂ ℓ t
  | .quotient => ofMatrix R (lowerMatrix ℓ t)

/-- The morphism of realizations attached to an arrow of the dilogarithm diagram. -/
noncomputable def diagramMap (li₁ li₂ ℓ t : K) :
    ∀ {X Y : Vertex}, Arrow X Y → (diagramObj R li₁ li₂ ℓ t X ⟶ diagramObj R li₁ li₂ ℓ t Y)
  | _, _, .incl => ofKummer R li₁ li₂ ℓ t
  | _, _, .proj => toLower R li₁ li₂ ℓ t

/-- The dilogarithm diagram as a prefunctor to realizations. -/
noncomputable abbrev diagram (li₁ li₂ ℓ t : K) : Vertex ⥤q Realization.{u, v, u} R K where
  obj := diagramObj R li₁ li₂ ℓ t
  map f := diagramMap R li₁ li₂ ℓ t f

/-- The Betti fibre of the dilogarithm diagram. -/
noncomputable abbrev bettiD (li₁ li₂ ℓ t : K) : Fibre R Vertex :=
  (bettiFibre.{u, v, u} R K).comap (diagram R li₁ li₂ ℓ t)

/-- The de Rham fibre of the dilogarithm diagram. -/
noncomputable abbrev deRhamD (li₁ li₂ ℓ t : K) : Fibre R Vertex :=
  (deRhamFibre.{u, v, u} R K).comap (diagram R li₁ li₂ ℓ t)

section Arrows

/-! ### The Betti maps of the two arrows

`simp` does not find lemmas about `Hom.betti (ofKummer R li₁ li₂ ℓ t)` and
`Hom.betti (toLower R li₁ li₂ ℓ t)`, because the types of these linear maps are projections of
structure literals that the discrimination tree does not reduce. The lemmas below are used with
`rw`. -/

variable (li₁ li₂ ℓ t : K)

/-- The inclusion of the Kummer subobject keeps the first two coordinates. -/
theorem ofKummer_betti_apply_castSucc (x : Fin 2 → R) (i : Fin 2) :
    Hom.betti (ofKummer R li₁ li₂ ℓ t) x (Fin.castSuccEmb i) = x i :=
  LinearMap.congr_fun (proj_comp_blockIncl_betti (dilogMatrix li₁ li₂ ℓ t) ![![1, li₁], ![0, t]]
    Fin.castSuccEmb Fin.castSuccEmb (dilogMatrix_castSucc li₁ li₂ ℓ t)
    (dilogMatrix_of_notMem_castSucc li₁ li₂ ℓ t) i) x

/-- The inclusion of the Kummer subobject has last coordinate zero. -/
theorem ofKummer_betti_apply_two (x : Fin 2 → R) :
    Hom.betti (ofKummer R li₁ li₂ ℓ t) x 2 = 0 :=
  LinearMap.congr_fun (proj_comp_blockIncl_betti_of_notMem (dilogMatrix li₁ li₂ ℓ t)
    ![![1, li₁], ![0, t]] Fin.castSuccEmb Fin.castSuccEmb (dilogMatrix_castSucc li₁ li₂ ℓ t)
    (dilogMatrix_of_notMem_castSucc li₁ li₂ ℓ t) 2 two_notMem_range_castSuccEmb) x

/-- On the Betti side, the inclusion of the Kummer subobject is `x ↦ (x₀, x₁, 0)`. -/
theorem ofKummer_betti_apply (x : Fin 2 → R) :
    Hom.betti (ofKummer R li₁ li₂ ℓ t) x = ![x 0, x 1, 0] := by
  funext i
  fin_cases i
  · exact ofKummer_betti_apply_castSucc R li₁ li₂ ℓ t x 0
  · exact ofKummer_betti_apply_castSucc R li₁ li₂ ℓ t x 1
  · exact ofKummer_betti_apply_two R li₁ li₂ ℓ t x

/-- On the Betti side, the projection onto the quotient is `y ↦ (y₁, y₂)`. -/
theorem toLower_betti_apply (y : Fin 3 → R) :
    Hom.betti (toLower R li₁ li₂ ℓ t) y = fun a => y a.1.succ :=
  funext fun a => LinearMap.congr_fun (proj_comp_blockProj_betti (dilogMatrix li₁ li₂ ℓ t)
    (lowerMatrix ℓ t) lowerIndex lowerIndex (dilogMatrix_lowerIndex li₁ li₂ ℓ t)
    (dilogMatrix_lowerIndex_of_notMem li₁ li₂ ℓ t) a) y

/-- Naturality of the variation around `x = 1` with respect to the inclusion. -/
theorem variation₁_naturality_incl (x : Fin 2 → R) :
    (-(LinearMap.single R (fun _ : Fin 3 => R) 0 ∘ₗ LinearMap.proj 1))
        (Hom.betti (ofKummer R li₁ li₂ ℓ t) x) =
      Hom.betti (ofKummer R li₁ li₂ ℓ t)
        ((-(LinearMap.single R (fun _ : Fin 2 => R) 0 ∘ₗ LinearMap.proj 1)) x) := by
  rw [ofKummer_betti_apply, ofKummer_betti_apply]
  funext i
  fin_cases i <;> simp

/-- Naturality of the variation around `x = 1` with respect to the projection. -/
theorem variation₁_naturality_proj (y : Fin 3 → R) :
    (0 : (Fin 2 × Fin 1 → R) →ₗ[R] (Fin 2 × Fin 1 → R)) (Hom.betti (toLower R li₁ li₂ ℓ t) y) =
      Hom.betti (toLower R li₁ li₂ ℓ t)
        ((-(LinearMap.single R (fun _ : Fin 3 => R) 0 ∘ₗ LinearMap.proj 1)) y) := by
  rw [toLower_betti_apply, toLower_betti_apply]
  funext a
  simp [Fin.succ_ne_zero]

/-- Naturality of the variation around `x = 0` with respect to the inclusion. -/
theorem variation₀_naturality_incl (x : Fin 2 → R) :
    (LinearMap.single R (fun _ : Fin 3 => R) 1 ∘ₗ LinearMap.proj 2)
        (Hom.betti (ofKummer R li₁ li₂ ℓ t) x) =
      Hom.betti (ofKummer R li₁ li₂ ℓ t) ((0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) x) := by
  rw [LinearMap.zero_apply, map_zero, ofKummer_betti_apply]
  simp

/-- Naturality of the variation around `x = 0` with respect to the projection. -/
theorem variation₀_naturality_proj (y : Fin 3 → R) :
    (LinearMap.single R (fun _ : Fin 2 × Fin 1 => R) (0, 0) ∘ₗ LinearMap.proj (1, 0))
        (Hom.betti (toLower R li₁ li₂ ℓ t) y) =
      Hom.betti (toLower R li₁ li₂ ℓ t)
        ((LinearMap.single R (fun _ : Fin 3 => R) 1 ∘ₗ LinearMap.proj 2) y) := by
  rw [toLower_betti_apply, toLower_betti_apply]
  funext a
  fin_cases a <;> simp

end Arrows

/-- The variation `N₁ = T₁ - 1` of the monodromy around `x = 1`, as an endomorphism of the
Betti fibre of the dilogarithm diagram. On `M` it sends the basis vector `e₁` to `-e₀` and kills
`e₀` and `e₂`, so that `γ₀ ∘ N₁ = -γ₁` and `γ₁ ∘ N₁ = γ₂ ∘ N₁ = 0`: continuation around `1`
changes `Li₁` by `-2πi` and `Li₂` by `-2πi log x`. On the Kummer subobject it is given by the
same formula, and on the quotient it is zero. -/
noncomputable def variation₁ (li₁ li₂ ℓ t : K) :
    Fibre.Hom (bettiD R li₁ li₂ ℓ t) (bettiD R li₁ li₂ ℓ t) where
  app
    | .kummer => -(LinearMap.single R (fun _ : Fin 2 => R) 0 ∘ₗ LinearMap.proj 1)
    | .dilog => -(LinearMap.single R (fun _ : Fin 3 => R) 0 ∘ₗ LinearMap.proj 1)
    | .quotient => 0
  naturality := by
    rintro _ _ (_ | _) x
    · exact variation₁_naturality_incl R li₁ li₂ ℓ t x
    · exact variation₁_naturality_proj R li₁ li₂ ℓ t x

/-- The variation `N₀ = T₀ - 1` of the monodromy around `x = 0`, as an endomorphism of the
Betti fibre of the dilogarithm diagram. On `M` it sends the basis vector `e₂` to `e₁` and kills
`e₀` and `e₁`, so that `γ₁ ∘ N₀ = γ₂` and `γ₀ ∘ N₀ = γ₂ ∘ N₀ = 0`: continuation around `0` changes
`log x` by `2πi` and does not move `Li₁` and `Li₂`. On the quotient, in its own indexing, it is
`γ₀ ∘ N₀ = γ₁`, the formula of the Kummer variation, and on the Kummer subobject it is zero. -/
noncomputable def variation₀ (li₁ li₂ ℓ t : K) :
    Fibre.Hom (bettiD R li₁ li₂ ℓ t) (bettiD R li₁ li₂ ℓ t) where
  app
    | .kummer => 0
    | .dilog => LinearMap.single R (fun _ : Fin 3 => R) 1 ∘ₗ LinearMap.proj 2
    | .quotient => LinearMap.single R (fun _ : Fin 2 × Fin 1 => R) (0, 0) ∘ₗ LinearMap.proj (1, 0)
  naturality := by
    rintro _ _ (_ | _) x
    · exact variation₀_naturality_incl R li₁ li₂ ℓ t x
    · exact variation₀_naturality_proj R li₁ li₂ ℓ t x

section Variations

variable (li₁ li₂ ℓ t : K)

theorem variation₁_app_dilog :
    (variation₁ R li₁ li₂ ℓ t).app Vertex.dilog =
      -(LinearMap.single R (fun _ : Fin 3 => R) 0 ∘ₗ LinearMap.proj 1) :=
  rfl

theorem variation₀_app_dilog :
    (variation₀ R li₁ li₂ ℓ t).app Vertex.dilog =
      LinearMap.single R (fun _ : Fin 3 => R) 1 ∘ₗ LinearMap.proj 2 :=
  rfl

/-- **Consistency with `Examples/KummerMonodromy.lean` on the Kummer subobject.** The variation
around `x = 1` on `K_{1/(1-x)}` is minus the variation `Kummer.variation` of the Kummer object
with parameter `li₁`. As `x` goes once around `1` in the positive direction, `1 / (1 - x)` goes
once around `0` in the negative direction, and the variation `T⁻¹ - 1` of the inverse of a
unipotent `T = 1 + N` with `N² = 0` is `-N`. -/
theorem variation₁_app_kummer :
    (variation₁ R li₁ li₂ ℓ t).app Vertex.kummer =
      -(Kummer.variation R li₁ t).app Kummer.Vertex.kummer :=
  rfl

/-- **Consistency with `Examples/KummerMonodromy.lean` on the quotient.** On
`M / W₀ M = K_x ⊗ ℚ(-1)`, with Betti module `Fin 2 × Fin 1 → R`, the variation around `x = 0` is
`N ⊗ id`, where `N = Kummer.variation` is the variation of the Kummer object with parameter `ℓ`:
it acts on every slice `i ↦ y (i, b)`. -/
theorem variation₀_app_quotient_apply (y : Fin 2 × Fin 1 → R) (a : Fin 2 × Fin 1) :
    (variation₀ R li₁ li₂ ℓ t).app Vertex.quotient y a =
      (Kummer.variation R ℓ t).app Kummer.Vertex.kummer (fun i => y (i, a.2)) a.1 := by
  obtain ⟨i, b⟩ := a
  change (LinearMap.single R (fun _ : Fin 2 × Fin 1 => R) (0, 0) ∘ₗ LinearMap.proj (1, 0)) y
      (i, b) = (LinearMap.single R (fun _ : Fin 2 => R) 0 ∘ₗ LinearMap.proj 1)
        (fun i => y (i, b)) i
  fin_cases i <;> fin_cases b <;> simp

/-- The variation around `x = 1` on cycles of `M`: `γ₀ ∘ N₁ = -γ₁`. -/
theorem proj_zero_comp_variation₁ :
    (LinearMap.proj 0 : Dual R ((bettiD R li₁ li₂ ℓ t).obj Vertex.dilog)) ∘ₗ
      (variation₁ R li₁ li₂ ℓ t).app Vertex.dilog = -LinearMap.proj 1 := by
  refine LinearMap.ext fun x => ?_
  change (LinearMap.proj 0 : (Fin 3 → R) →ₗ[R] R)
      ((-(LinearMap.single R (fun _ : Fin 3 => R) 0 ∘ₗ LinearMap.proj 1)) x) =
    (-(LinearMap.proj 1 : (Fin 3 → R) →ₗ[R] R)) x
  simp

/-- The variation around `x = 1` on cycles of `M`: `γ₁ ∘ N₁ = 0`. -/
theorem proj_one_comp_variation₁ :
    (LinearMap.proj 1 : Dual R ((bettiD R li₁ li₂ ℓ t).obj Vertex.dilog)) ∘ₗ
      (variation₁ R li₁ li₂ ℓ t).app Vertex.dilog = 0 := by
  refine LinearMap.ext fun x => ?_
  change (LinearMap.proj 1 : (Fin 3 → R) →ₗ[R] R)
      ((-(LinearMap.single R (fun _ : Fin 3 => R) 0 ∘ₗ LinearMap.proj 1)) x) = 0
  simp

/-- The variation around `x = 1` on cycles of `M`: `γ₂ ∘ N₁ = 0`. -/
theorem proj_two_comp_variation₁ :
    (LinearMap.proj 2 : Dual R ((bettiD R li₁ li₂ ℓ t).obj Vertex.dilog)) ∘ₗ
      (variation₁ R li₁ li₂ ℓ t).app Vertex.dilog = 0 := by
  refine LinearMap.ext fun x => ?_
  change (LinearMap.proj 2 : (Fin 3 → R) →ₗ[R] R)
      ((-(LinearMap.single R (fun _ : Fin 3 => R) 0 ∘ₗ LinearMap.proj 1)) x) = 0
  simp

/-- The variation around `x = 0` on cycles of `M`: `γ₀ ∘ N₀ = 0`. -/
theorem proj_zero_comp_variation₀ :
    (LinearMap.proj 0 : Dual R ((bettiD R li₁ li₂ ℓ t).obj Vertex.dilog)) ∘ₗ
      (variation₀ R li₁ li₂ ℓ t).app Vertex.dilog = 0 := by
  refine LinearMap.ext fun x => ?_
  change (LinearMap.proj 0 : (Fin 3 → R) →ₗ[R] R)
      ((LinearMap.single R (fun _ : Fin 3 => R) 1 ∘ₗ LinearMap.proj 2) x) = 0
  simp

/-- The variation around `x = 0` on cycles of `M`: `γ₁ ∘ N₀ = γ₂`. -/
theorem proj_one_comp_variation₀ :
    (LinearMap.proj 1 : Dual R ((bettiD R li₁ li₂ ℓ t).obj Vertex.dilog)) ∘ₗ
      (variation₀ R li₁ li₂ ℓ t).app Vertex.dilog = LinearMap.proj 2 := by
  refine LinearMap.ext fun x => ?_
  change (LinearMap.proj 1 : (Fin 3 → R) →ₗ[R] R)
      ((LinearMap.single R (fun _ : Fin 3 => R) 1 ∘ₗ LinearMap.proj 2) x) = x 2
  simp

/-- The variation around `x = 0` on cycles of `M`: `γ₂ ∘ N₀ = 0`. -/
theorem proj_two_comp_variation₀ :
    (LinearMap.proj 2 : Dual R ((bettiD R li₁ li₂ ℓ t).obj Vertex.dilog)) ∘ₗ
      (variation₀ R li₁ li₂ ℓ t).app Vertex.dilog = 0 := by
  refine LinearMap.ext fun x => ?_
  change (LinearMap.proj 2 : (Fin 3 → R) →ₗ[R] R)
      ((LinearMap.single R (fun _ : Fin 3 => R) 1 ∘ₗ LinearMap.proj 2) x) = 0
  simp

end Variations

/-- The discontinuity around `x = 0`: the action of the variation `N₀` on the formal periods of
the diagram, `[X, γ, ω] ↦ [X, γ ∘ N₀, ω]`. -/
noncomputable def disc₀ (li₁ li₂ ℓ t : K) :
    MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) →ₗ[R]
      MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  MatrixCoeff.mapLeft (variation₀ R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t)

/-- The discontinuity around `x = 1`: the action of the variation `N₁` on the formal periods of
the diagram, `[X, γ, ω] ↦ [X, γ ∘ N₁, ω]`. -/
noncomputable def disc₁ (li₁ li₂ ℓ t : K) :
    MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) →ₗ[R]
      MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  MatrixCoeff.mapLeft (variation₁ R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t)

/-- A generator on the dilogarithm diagram is odd in its functional. -/
theorem mk_neg_left {F G : Fibre R Vertex} (X : Vertex) (γ : Dual R (F.obj X)) (v : G.obj X) :
    MatrixCoeff.mk F G X (-γ) v = -MatrixCoeff.mk F G X γ v := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← MatrixCoeff.mk_add_left, neg_add_cancel, MatrixCoeff.mk_zero_left]

/-- The generator `[M, γᵢ, ωⱼ]` of the formal periods of the diagram, the entry `(i, j)` of the
formal period matrix of the dilogarithm at the vertex `M`. -/
noncomputable def entryD (li₁ li₂ ℓ t : K) (i j : Fin 3) :
    MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  MatrixCoeff.mk (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) Vertex.dilog (LinearMap.proj i)
    (Pi.single j 1)

/-- The generator `[M, ωₖ*, ωⱼ]` of the formal de Rham periods of the diagram, the entry `(k, j)`
of the formal de Rham period matrix of the dilogarithm at the vertex `M`. -/
noncomputable def entryDR (li₁ li₂ ℓ t : K) (k j : Fin 3) :
    MatrixCoeff (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  MatrixCoeff.mk (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) Vertex.dilog (LinearMap.proj k)
    (Pi.single j 1)

section Discontinuities

/-! ### The discontinuities of the formal period matrix

With `P^𝔪 i j = [M, γᵢ, ωⱼ]`, the two discontinuities act on the rows: `Disc₁ P^𝔪 = N₁ P^𝔪`
and `Disc₀ P^𝔪 = N₀ P^𝔪`, where `N₁` sends the first row to minus the second and `N₀` sends the
second row to the third. -/

variable (li₁ li₂ ℓ t : K)

/-- `Disc₁ [M, γ₀, ωⱼ] = -[M, γ₁, ωⱼ]`. -/
theorem disc₁_entryD_zero (j : Fin 3) :
    disc₁ R li₁ li₂ ℓ t (entryD R li₁ li₂ ℓ t 0 j) = -entryD R li₁ li₂ ℓ t 1 j := by
  rw [disc₁, entryD, entryD, MatrixCoeff.mapLeft_mk, proj_zero_comp_variation₁, mk_neg_left]

/-- `Disc₁ [M, γ₁, ωⱼ] = 0`. -/
theorem disc₁_entryD_one (j : Fin 3) :
    disc₁ R li₁ li₂ ℓ t (entryD R li₁ li₂ ℓ t 1 j) = 0 := by
  rw [disc₁, entryD, MatrixCoeff.mapLeft_mk, proj_one_comp_variation₁, MatrixCoeff.mk_zero_left]

/-- `Disc₁ [M, γ₂, ωⱼ] = 0`. -/
theorem disc₁_entryD_two (j : Fin 3) :
    disc₁ R li₁ li₂ ℓ t (entryD R li₁ li₂ ℓ t 2 j) = 0 := by
  rw [disc₁, entryD, MatrixCoeff.mapLeft_mk, proj_two_comp_variation₁, MatrixCoeff.mk_zero_left]

/-- `Disc₀ [M, γ₀, ωⱼ] = 0`. -/
theorem disc₀_entryD_zero (j : Fin 3) :
    disc₀ R li₁ li₂ ℓ t (entryD R li₁ li₂ ℓ t 0 j) = 0 := by
  rw [disc₀, entryD, MatrixCoeff.mapLeft_mk, proj_zero_comp_variation₀, MatrixCoeff.mk_zero_left]

/-- `Disc₀ [M, γ₁, ωⱼ] = [M, γ₂, ωⱼ]`. -/
theorem disc₀_entryD_one (j : Fin 3) :
    disc₀ R li₁ li₂ ℓ t (entryD R li₁ li₂ ℓ t 1 j) = entryD R li₁ li₂ ℓ t 2 j := by
  rw [disc₀, entryD, entryD, MatrixCoeff.mapLeft_mk, proj_one_comp_variation₀]

/-- `Disc₀ [M, γ₂, ωⱼ] = 0`. -/
theorem disc₀_entryD_two (j : Fin 3) :
    disc₀ R li₁ li₂ ℓ t (entryD R li₁ li₂ ℓ t 2 j) = 0 := by
  rw [disc₀, entryD, MatrixCoeff.mapLeft_mk, proj_two_comp_variation₀, MatrixCoeff.mk_zero_left]

/-- The relation attached to the projection `M → M / W₀ M` kills the entry `[M, γ₁, ω₀]`: the
cycle `γ₁` comes from the quotient, and `ω₀` goes to zero there. -/
theorem entryD_one_zero : entryD R li₁ li₂ ℓ t 1 0 = 0 := by
  have h₁ : (LinearMap.proj 1 : Dual R ((bettiD R li₁ li₂ ℓ t).obj Vertex.dilog)) =
      (LinearMap.proj (0, 0) : Dual R ((bettiD R li₁ li₂ ℓ t).obj Vertex.quotient)) ∘ₗ
        (bettiD R li₁ li₂ ℓ t).map Arrow.proj :=
    (proj_comp_blockProj_betti (dilogMatrix li₁ li₂ ℓ t) (lowerMatrix ℓ t) lowerIndex lowerIndex
      (dilogMatrix_lowerIndex li₁ li₂ ℓ t) (dilogMatrix_lowerIndex_of_notMem li₁ li₂ ℓ t)
      (0, 0)).symm
  have h₂ : (deRhamD R li₁ li₂ ℓ t).map Arrow.proj (Pi.single 0 1) = 0 :=
    blockProj_deRham_single_of_notMem (dilogMatrix li₁ li₂ ℓ t) (lowerMatrix ℓ t) lowerIndex
      lowerIndex (dilogMatrix_lowerIndex li₁ li₂ ℓ t)
      (dilogMatrix_lowerIndex_of_notMem li₁ li₂ ℓ t) 0 zero_notMem_range_lowerIndex
  rw [entryD, h₁]
  refine (MatrixCoeff.mk_comp (F := bettiD R li₁ li₂ ℓ t) (G := deRhamD R li₁ li₂ ℓ t)
    (show Vertex.dilog ⟶ Vertex.quotient from Arrow.proj) (LinearMap.proj (0, 0))
    (Pi.single 0 1)).trans ?_
  rw [h₂, MatrixCoeff.mk_zero_right]

end Discontinuities

/-- The formal period `[M, γ₀, ω₀]` of the diagram. The diagram has no unit object, so this is
not the unit of a ring here, but its image among formal periods of realizations is `1`. -/
noncomputable abbrev oneD (li₁ li₂ ℓ t : K) :
    MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  entryD R li₁ li₂ ℓ t 0 0

/-- The formal period `Li₁^𝔪 = [M, γ₀, ω₁]` of the diagram. -/
noncomputable abbrev li₁D (li₁ li₂ ℓ t : K) :
    MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  entryD R li₁ li₂ ℓ t 0 1

/-- The formal dilogarithm `Li₂^𝔪 = [M, γ₀, ω₂]` of the diagram. -/
noncomputable abbrev dilogD (li₁ li₂ ℓ t : K) :
    MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  entryD R li₁ li₂ ℓ t 0 2

/-- The formal Lefschetz period `𝕃^𝔪 = [M, γ₁, ω₁]` of the diagram. -/
noncomputable abbrev lefD (li₁ li₂ ℓ t : K) :
    MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  entryD R li₁ li₂ ℓ t 1 1

/-- The formal period `log^𝔪 𝕃^𝔪 = [M, γ₁, ω₂]` of the diagram. -/
noncomputable abbrev logLefD (li₁ li₂ ℓ t : K) :
    MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  entryD R li₁ li₂ ℓ t 1 2

/-- The formal period `(𝕃^𝔪)² = [M, γ₂, ω₂]` of the diagram. -/
noncomputable abbrev lefSqD (li₁ li₂ ℓ t : K) :
    MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  entryD R li₁ li₂ ℓ t 2 2

/-- The formal de Rham dilogarithm `Li₂^𝔡𝔯 = [M, ω₀*, ω₂]` of the diagram. -/
noncomputable abbrev dilogDR (li₁ li₂ ℓ t : K) :
    MatrixCoeff (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  entryDR R li₁ li₂ ℓ t 0 2

/-- The formal de Rham period `log^𝔡𝔯 𝕃^𝔡𝔯 = [M, ω₁*, ω₂]` of the diagram. -/
noncomputable abbrev logLefDR (li₁ li₂ ℓ t : K) :
    MatrixCoeff (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  entryDR R li₁ li₂ ℓ t 1 2

/-- The formal de Rham period `(𝕃^𝔡𝔯)² = [M, ω₂*, ω₂]` of the diagram. -/
noncomputable abbrev lefSqDR (li₁ li₂ ℓ t : K) :
    MatrixCoeff (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  entryDR R li₁ li₂ ℓ t 2 2

section NamedDiscontinuities

variable (li₁ li₂ ℓ t : K)

/-- **The discontinuity of the dilogarithm around `x = 1`**: `Disc₁ Li₂^𝔪 = -(log^𝔪 𝕃^𝔪)`. -/
theorem disc₁_dilogD : disc₁ R li₁ li₂ ℓ t (dilogD R li₁ li₂ ℓ t) = -logLefD R li₁ li₂ ℓ t :=
  disc₁_entryD_zero R li₁ li₂ ℓ t 2

/-- **The discontinuity of `Li₁` around `x = 1`**: `Disc₁ Li₁^𝔪 = -𝕃^𝔪`. -/
theorem disc₁_li₁D : disc₁ R li₁ li₂ ℓ t (li₁D R li₁ li₂ ℓ t) = -lefD R li₁ li₂ ℓ t :=
  disc₁_entryD_zero R li₁ li₂ ℓ t 1

/-- The discontinuity around `x = 1` of the entry `[M, γ₀, ω₀]` vanishes. -/
theorem disc₁_oneD : disc₁ R li₁ li₂ ℓ t (oneD R li₁ li₂ ℓ t) = 0 := by
  rw [disc₁_entryD_zero, entryD_one_zero, neg_zero]

/-- **The dilogarithm has no discontinuity around `x = 0`**: `Disc₀ Li₂^𝔪 = 0`. -/
theorem disc₀_dilogD : disc₀ R li₁ li₂ ℓ t (dilogD R li₁ li₂ ℓ t) = 0 :=
  disc₀_entryD_zero R li₁ li₂ ℓ t 2

/-- `Li₁` has no discontinuity around `x = 0`: `Disc₀ Li₁^𝔪 = 0`. -/
theorem disc₀_li₁D : disc₀ R li₁ li₂ ℓ t (li₁D R li₁ li₂ ℓ t) = 0 :=
  disc₀_entryD_zero R li₁ li₂ ℓ t 1

/-- **The discontinuity of `log^𝔪 𝕃^𝔪` around `x = 0`**: `Disc₀ (log^𝔪 𝕃^𝔪) = (𝕃^𝔪)²`. -/
theorem disc₀_logLefD : disc₀ R li₁ li₂ ℓ t (logLefD R li₁ li₂ ℓ t) = lefSqD R li₁ li₂ ℓ t :=
  disc₀_entryD_one R li₁ li₂ ℓ t 2

/-- **The two discontinuities do not commute**: `Disc₀ Disc₁ Li₂^𝔪 = -(𝕃^𝔪)²`, whereas
`Disc₁ Disc₀ Li₂^𝔪 = 0`. This reflects the fact that the fundamental group of
`ℙ¹ ∖ {0, 1, ∞}` is free on the two loops. -/
theorem disc₀_disc₁_dilogD :
    disc₀ R li₁ li₂ ℓ t (disc₁ R li₁ li₂ ℓ t (dilogD R li₁ li₂ ℓ t)) = -lefSqD R li₁ li₂ ℓ t := by
  rw [disc₁_dilogD, map_neg, disc₀_logLefD]

/-- The discontinuity around `x = 1` of the discontinuity around `x = 0` of `Li₂^𝔪` vanishes. -/
theorem disc₁_disc₀_dilogD :
    disc₁ R li₁ li₂ ℓ t (disc₀ R li₁ li₂ ℓ t (dilogD R li₁ li₂ ℓ t)) = 0 := by
  rw [disc₀_dilogD, map_zero]

end NamedDiscontinuities

/-- The formal periods of the dilogarithm diagram map to the formal periods of realizations. -/
noncomputable def toPeriods (li₁ li₂ ℓ t : K) :
    MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) →ₗ[R] Periods.{u, v, u} R K :=
  MatrixCoeff.map (diagram R li₁ li₂ ℓ t) (bettiFibre R K) (deRhamFibre R K)

/-- The formal de Rham periods of the dilogarithm diagram map to the formal de Rham periods of
realizations. -/
noncomputable def toDeRhamPeriods (li₁ li₂ ℓ t : K) :
    MatrixCoeff (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) →ₗ[R]
      DeRhamPeriods.{u, v, u} R K :=
  MatrixCoeff.map (diagram R li₁ li₂ ℓ t) (deRhamFibre R K) (deRhamFibre R K)

section Transport

variable (li₁ li₂ ℓ t : K)

theorem toPeriods_entryD (i j : Fin 3) :
    toPeriods R li₁ li₂ ℓ t (entryD R li₁ li₂ ℓ t i j) =
      pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj i) (Pi.single j 1) :=
  MatrixCoeff.map_mk (diagram R li₁ li₂ ℓ t) (bettiFibre R K) (deRhamFibre R K) Vertex.dilog _ _

theorem toDeRhamPeriods_entryDR (k j : Fin 3) :
    toDeRhamPeriods R li₁ li₂ ℓ t (entryDR R li₁ li₂ ℓ t k j) =
      pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj k) (Pi.single j 1) :=
  MatrixCoeff.map_mk (diagram R li₁ li₂ ℓ t) (deRhamFibre R K) (deRhamFibre R K) Vertex.dilog _ _

/-- The formal period matrix of the diagram maps to the formal period matrix
`!![1, Li₁^𝔪, Li₂^𝔪; 0, 𝕃^𝔪, log^𝔪 * 𝕃^𝔪; 0, 0, (𝕃^𝔪)²]` of the dilogarithm realization. -/
theorem toPeriods_entryD_eq (i j : Fin 3) :
    toPeriods R li₁ li₂ ℓ t (entryD R li₁ li₂ ℓ t i j) =
      ![![1, Kummer.logm R li₁ t, dilogm R li₁ li₂ ℓ t],
        ![0, Kummer.lefm R t, Kummer.logm R ℓ t * Kummer.lefm R t],
        ![0, 0, Kummer.lefm R t ^ 2]] i j :=
  (toPeriods_entryD R li₁ li₂ ℓ t i j).trans (pm_dilog R li₁ li₂ ℓ t i j)

theorem toPeriods_oneD : toPeriods R li₁ li₂ ℓ t (oneD R li₁ li₂ ℓ t) = 1 :=
  (toPeriods_entryD R li₁ li₂ ℓ t 0 0).trans (pm_dilog_zero_zero R li₁ li₂ ℓ t)

theorem toPeriods_li₁D : toPeriods R li₁ li₂ ℓ t (li₁D R li₁ li₂ ℓ t) = Kummer.logm R li₁ t :=
  (toPeriods_entryD R li₁ li₂ ℓ t 0 1).trans (pm_dilog_zero_one R li₁ li₂ ℓ t)

theorem toPeriods_dilogD :
    toPeriods R li₁ li₂ ℓ t (dilogD R li₁ li₂ ℓ t) = dilogm R li₁ li₂ ℓ t :=
  (toPeriods_entryD R li₁ li₂ ℓ t 0 2).trans (pm_dilog_zero_two R li₁ li₂ ℓ t)

theorem toPeriods_lefD : toPeriods R li₁ li₂ ℓ t (lefD R li₁ li₂ ℓ t) = Kummer.lefm R t :=
  (toPeriods_entryD R li₁ li₂ ℓ t 1 1).trans (pm_dilog_one_one R li₁ li₂ ℓ t)

theorem toPeriods_logLefD :
    toPeriods R li₁ li₂ ℓ t (logLefD R li₁ li₂ ℓ t) = Kummer.logm R ℓ t * Kummer.lefm R t :=
  (toPeriods_entryD R li₁ li₂ ℓ t 1 2).trans (pm_dilog_one_two R li₁ li₂ ℓ t)

theorem toPeriods_lefSqD : toPeriods R li₁ li₂ ℓ t (lefSqD R li₁ li₂ ℓ t) = Kummer.lefm R t ^ 2 :=
  (toPeriods_entryD R li₁ li₂ ℓ t 2 2).trans (pm_dilog_two_two R li₁ li₂ ℓ t)

theorem toDeRhamPeriods_dilogDR :
    toDeRhamPeriods R li₁ li₂ ℓ t (dilogDR R li₁ li₂ ℓ t) = dilogdr R li₁ li₂ ℓ t :=
  (toDeRhamPeriods_entryDR R li₁ li₂ ℓ t 0 2).trans (pdr_dilog_zero_two R li₁ li₂ ℓ t)

theorem toDeRhamPeriods_logLefDR :
    toDeRhamPeriods R li₁ li₂ ℓ t (logLefDR R li₁ li₂ ℓ t) =
      Kummer.logdr R ℓ t * Kummer.lefdr R t :=
  (toDeRhamPeriods_entryDR R li₁ li₂ ℓ t 1 2).trans (pdr_dilog_one_two R li₁ li₂ ℓ t)

theorem toDeRhamPeriods_lefSqDR :
    toDeRhamPeriods R li₁ li₂ ℓ t (lefSqDR R li₁ li₂ ℓ t) = Kummer.lefdr R t ^ 2 :=
  (toDeRhamPeriods_entryDR R li₁ li₂ ℓ t 2 2).trans (pdr_dilog_two_two R li₁ li₂ ℓ t)

/-- The discontinuity `Disc₁ Li₂^𝔪 = -(log^𝔪 𝕃^𝔪)` among formal periods of realizations. -/
theorem toPeriods_disc₁_dilogD :
    toPeriods R li₁ li₂ ℓ t (disc₁ R li₁ li₂ ℓ t (dilogD R li₁ li₂ ℓ t)) =
      -(Kummer.logm R ℓ t * Kummer.lefm R t) := by
  rw [disc₁_dilogD, map_neg, toPeriods_logLefD]

/-- The discontinuity `Disc₁ Li₁^𝔪 = -𝕃^𝔪` among formal periods of realizations. -/
theorem toPeriods_disc₁_li₁D :
    toPeriods R li₁ li₂ ℓ t (disc₁ R li₁ li₂ ℓ t (li₁D R li₁ li₂ ℓ t)) = -Kummer.lefm R t := by
  rw [disc₁_li₁D, map_neg, toPeriods_lefD]

/-- The discontinuity `Disc₀ Li₂^𝔪 = 0` among formal periods of realizations. -/
theorem toPeriods_disc₀_dilogD :
    toPeriods R li₁ li₂ ℓ t (disc₀ R li₁ li₂ ℓ t (dilogD R li₁ li₂ ℓ t)) = 0 := by
  rw [disc₀_dilogD, map_zero]

/-- The discontinuity `Disc₀ Li₁^𝔪 = 0` among formal periods of realizations. -/
theorem toPeriods_disc₀_li₁D :
    toPeriods R li₁ li₂ ℓ t (disc₀ R li₁ li₂ ℓ t (li₁D R li₁ li₂ ℓ t)) = 0 := by
  rw [disc₀_li₁D, map_zero]

/-- The discontinuity `Disc₀ (log^𝔪 𝕃^𝔪) = (𝕃^𝔪)²` among formal periods of realizations. -/
theorem toPeriods_disc₀_logLefD :
    toPeriods R li₁ li₂ ℓ t (disc₀ R li₁ li₂ ℓ t (logLefD R li₁ li₂ ℓ t)) =
      Kummer.lefm R t ^ 2 := by
  rw [disc₀_logLefD, toPeriods_lefSqD]

/-- **The period of the discontinuity of the dilogarithm around `x = 1` is `-t ℓ`**, that is the
jump `-2πi log x` of `Li₂` across the cut from `1` to `∞`. -/
theorem per_disc₁_dilogD :
    per R K (toPeriods R li₁ li₂ ℓ t (disc₁ R li₁ li₂ ℓ t (dilogD R li₁ li₂ ℓ t))) = -(t * ℓ) := by
  rw [toPeriods_disc₁_dilogD, map_neg, per_logm_mul_lefm, mul_comm]

/-- The period of the discontinuity of `Li₁` around `x = 1` is `-t`, the jump `-2πi` of
`-log (1 - x)`. -/
theorem per_disc₁_li₁D :
    per R K (toPeriods R li₁ li₂ ℓ t (disc₁ R li₁ li₂ ℓ t (li₁D R li₁ li₂ ℓ t))) = -t := by
  rw [toPeriods_disc₁_li₁D, map_neg, Kummer.per_lefm]

/-- The period of the discontinuity of `log^𝔪 𝕃^𝔪` around `x = 0` is `t²`, the jump of
`2πi log x`. -/
theorem per_disc₀_logLefD :
    per R K (toPeriods R li₁ li₂ ℓ t (disc₀ R li₁ li₂ ℓ t (logLefD R li₁ li₂ ℓ t))) = t ^ 2 := by
  rw [toPeriods_disc₀_logLefD, per_lefm_sq]

end Transport

section PeriodMatrix

/-! ### The variations on the period matrix

The monodromies `T = 1 + N` act on cycles by `γ ↦ γ ∘ T`. Pairing the transformed cycles with
the forms gives the matrix `T P`, which is again the period matrix of the dilogarithm, with the
entries moved by analytic continuation. -/

variable (li₁ li₂ ℓ t : K)

/-- **The monodromy around `x = 1` on the period matrix**: `∫_{γᵢ ∘ T₁} ωⱼ` is the period matrix
with `li₁ - t` and `li₂ - t ℓ` in place of `li₁` and `li₂`, that is `Li₁ ↦ Li₁ - 2πi` and
`Li₂ ↦ Li₂ - 2πi log x`. -/
theorem period_monodromy₁ (i j : Fin 3) :
    (dilog R li₁ li₂ ℓ t).period
        (LinearMap.proj i ∘ₗ (LinearMap.id + (variation₁ R li₁ li₂ ℓ t).app Vertex.dilog))
        (Pi.single j 1) =
      dilogMatrix (li₁ - t) (li₂ - t * ℓ) ℓ t i j := by
  rw [variation₁_app_dilog]
  fin_cases i <;> fin_cases j <;>
    simp [matrixPairing_apply, Fin.sum_univ_three, Pi.single_apply, ← sub_eq_add_neg]

/-- **The monodromy around `x = 0` on the period matrix**: `∫_{γᵢ ∘ T₀} ωⱼ` is the period matrix
with `ℓ + t` in place of `ℓ`, that is `log x ↦ log x + 2πi`. -/
theorem period_monodromy₀ (i j : Fin 3) :
    (dilog R li₁ li₂ ℓ t).period
        (LinearMap.proj i ∘ₗ (LinearMap.id + (variation₀ R li₁ li₂ ℓ t).app Vertex.dilog))
        (Pi.single j 1) =
      dilogMatrix li₁ li₂ (ℓ + t) t i j := by
  rw [variation₀_app_dilog]
  fin_cases i <;> fin_cases j <;>
    simp [matrixPairing_apply, Fin.sum_univ_three, Pi.single_apply, mul_add, sq]

end PeriodMatrix

section Coaction

/-! ### Discontinuities and the coaction -/

variable (li₁ li₂ ℓ t : K)

/-- **The discontinuity around `x = 0` acts on the first entry of the coaction**: on the formal
periods of the dilogarithm diagram, `Δ ∘ Disc₀ = (Disc₀ ⊗ id) ∘ Δ`. -/
theorem comul_comp_disc₀ :
    MatrixCoeff.comul (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) ∘ₗ
        disc₀ R li₁ li₂ ℓ t =
      (disc₀ R li₁ li₂ ℓ t).rTensor
          (MatrixCoeff (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t)) ∘ₗ
        MatrixCoeff.comul (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  MatrixCoeff.comul_comp_mapLeft (variation₀ R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t)
    (deRhamD R li₁ li₂ ℓ t)

/-- **The discontinuity around `x = 1` acts on the first entry of the coaction**: on the formal
periods of the dilogarithm diagram, `Δ ∘ Disc₁ = (Disc₁ ⊗ id) ∘ Δ`. -/
theorem comul_comp_disc₁ :
    MatrixCoeff.comul (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) ∘ₗ
        disc₁ R li₁ li₂ ℓ t =
      (disc₁ R li₁ li₂ ℓ t).rTensor
          (MatrixCoeff (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t)) ∘ₗ
        MatrixCoeff.comul (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) :=
  MatrixCoeff.comul_comp_mapLeft (variation₁ R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t)
    (deRhamD R li₁ li₂ ℓ t)

/-- The coaction on the generators of the diagram at `M` is matrix multiplication:
`Δ [M, γᵢ, ωⱼ] = ∑ k, [M, γᵢ, ωₖ] ⊗ [M, ωₖ*, ωⱼ]`. -/
theorem comul_entryD (i j : Fin 3) :
    MatrixCoeff.comul (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t)
        (entryD R li₁ li₂ ℓ t i j) =
      ∑ k, entryD R li₁ li₂ ℓ t i k ⊗ₜ[R] entryDR R li₁ li₂ ℓ t k j := by
  rw [entryD, MatrixCoeff.comul_mk (F := bettiD R li₁ li₂ ℓ t) (G := deRhamD R li₁ li₂ ℓ t)
    (H := deRhamD R li₁ li₂ ℓ t) (X := Vertex.dilog) (Pi.basisFun R (Fin 3))]
  simp only [Pi.basisFun_apply, basisFun_coord]
  rfl

/-- **The coaction on the formal dilogarithm of the diagram**:
`Δ Li₂^𝔪 = [M, γ₀, ω₀] ⊗ Li₂^𝔡𝔯 + Li₁^𝔪 ⊗ log^𝔡𝔯 𝕃^𝔡𝔯 + Li₂^𝔪 ⊗ (𝕃^𝔡𝔯)²`. -/
theorem comul_dilogD :
    MatrixCoeff.comul (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t)
        (dilogD R li₁ li₂ ℓ t) =
      oneD R li₁ li₂ ℓ t ⊗ₜ[R] dilogDR R li₁ li₂ ℓ t +
        li₁D R li₁ li₂ ℓ t ⊗ₜ[R] logLefDR R li₁ li₂ ℓ t +
          dilogD R li₁ li₂ ℓ t ⊗ₜ[R] lefSqDR R li₁ li₂ ℓ t := by
  rw [comul_entryD, Fin.sum_univ_three]

/-- **`Disc₁ ⊗ id` applied to the three-term coaction of the dilogarithm**:
`(Disc₁ ⊗ id) Δ Li₂^𝔪 = -𝕃^𝔪 ⊗ log^𝔡𝔯 𝕃^𝔡𝔯 - log^𝔪 𝕃^𝔪 ⊗ (𝕃^𝔡𝔯)²`. The first term of the
coaction drops out because `Disc₁ [M, γ₀, ω₀] = 0`. -/
theorem rTensor_disc₁_comul_dilogD :
    (disc₁ R li₁ li₂ ℓ t).rTensor (MatrixCoeff (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t))
        (MatrixCoeff.comul (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t)
          (dilogD R li₁ li₂ ℓ t)) =
      -(lefD R li₁ li₂ ℓ t ⊗ₜ[R] logLefDR R li₁ li₂ ℓ t) -
        logLefD R li₁ li₂ ℓ t ⊗ₜ[R] lefSqDR R li₁ li₂ ℓ t := by
  rw [comul_dilogD, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, disc₁_oneD, disc₁_li₁D, disc₁_dilogD, TensorProduct.zero_tmul,
    zero_add, TensorProduct.neg_tmul, TensorProduct.neg_tmul, ← sub_eq_add_neg]

/-- **The coaction of the discontinuity of the dilogarithm**: by `Δ ∘ Disc₁ = (Disc₁ ⊗ id) ∘ Δ`,
the coaction of `Disc₁ Li₂^𝔪` is `Disc₁ ⊗ id` applied to the three-term coaction of `Li₂^𝔪`,
`Δ (Disc₁ Li₂^𝔪) = -𝕃^𝔪 ⊗ log^𝔡𝔯 𝕃^𝔡𝔯 - log^𝔪 𝕃^𝔪 ⊗ (𝕃^𝔡𝔯)²`. -/
theorem comul_disc₁_dilogD :
    MatrixCoeff.comul (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t)
        (disc₁ R li₁ li₂ ℓ t (dilogD R li₁ li₂ ℓ t)) =
      -(lefD R li₁ li₂ ℓ t ⊗ₜ[R] logLefDR R li₁ li₂ ℓ t) -
        logLefD R li₁ li₂ ℓ t ⊗ₜ[R] lefSqDR R li₁ li₂ ℓ t := by
  have h := LinearMap.congr_fun (comul_comp_disc₁ R li₁ li₂ ℓ t) (dilogD R li₁ li₂ ℓ t)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rTensor_disc₁_comul_dilogD] at h
  exact h

/-- The map from the formal periods of the diagram to the formal periods of realizations is
compatible with the coaction. -/
theorem coaction_toPeriods (x : MatrixCoeff (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t)) :
    coaction R K (toPeriods R li₁ li₂ ℓ t x) =
      TensorProduct.map (toPeriods R li₁ li₂ ℓ t) (toDeRhamPeriods R li₁ li₂ ℓ t)
        (MatrixCoeff.comul (bettiD R li₁ li₂ ℓ t) (deRhamD R li₁ li₂ ℓ t)
          (deRhamD R li₁ li₂ ℓ t) x) := by
  have h := LinearMap.congr_fun (MatrixCoeff.comul_comp_map (diagram R li₁ li₂ ℓ t)
    (bettiFibre R K) (deRhamFibre R K) (deRhamFibre R K)) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  exact h

/-- **The coaction of the discontinuity of the dilogarithm, among formal periods of
realizations**: `Δ (Disc₁ Li₂^𝔪) = -𝕃^𝔪 ⊗ log^𝔡𝔯 𝕃^𝔡𝔯 - log^𝔪 𝕃^𝔪 ⊗ (𝕃^𝔡𝔯)²`, with
`log^𝔪 = Kummer.logm R ℓ t` and `𝕃^𝔪 = Kummer.lefm R t`. -/
theorem coaction_toPeriods_disc₁_dilogD :
    coaction R K (toPeriods R li₁ li₂ ℓ t (disc₁ R li₁ li₂ ℓ t (dilogD R li₁ li₂ ℓ t))) =
      -(Kummer.lefm R t ⊗ₜ[R] (Kummer.logdr R ℓ t * Kummer.lefdr R t)) -
        (Kummer.logm R ℓ t * Kummer.lefm R t) ⊗ₜ[R] (Kummer.lefdr R t ^ 2) := by
  rw [coaction_toPeriods, comul_disc₁_dilogD, map_sub, map_neg, TensorProduct.map_tmul,
    TensorProduct.map_tmul, toPeriods_lefD, toDeRhamPeriods_logLefDR, toPeriods_logLefD,
    toDeRhamPeriods_lefSqDR]

end Coaction

end Dilog

end MotivicCoaction
