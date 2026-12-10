/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Examples.Kummer
public import MotivicCoaction.FibreHom
public import MotivicCoaction.Functoriality

/-!
# The discontinuity of the logarithm

Going once around `x = 0` changes the path `γ₀` from `1` to `x` by the loop `γ₁`, and leaves the
loop unchanged. On the Kummer diagram

`ℚ(0) → K_x → ℚ(-1)`

this is an endomorphism of the Betti fibre: the variation `N = T - 1`, with `γ₀ ∘ N = γ₁` and
`γ₁ ∘ N = 0` on `K_x`, and `N = 0` on the two rank one objects. By `MatrixCoeff.mapLeft` it acts
on the formal periods of the diagram, and this action is the discontinuity:

`Disc log^𝔪 = 𝕃^𝔪`,   `Disc 𝕃^𝔪 = 0`,   `Disc 1^𝔪 = 0`.

The first identity is the motivic form of the statement that the logarithm jumps by `2πi`. The
general theorem `MatrixCoeff.comul_comp_mapLeft` gives `Δ ∘ Disc = (Disc ⊗ id) ∘ Δ`, so the
discontinuity acts on the first entry of the coaction only. On `log^𝔪` both sides are
`𝕃^𝔪 ⊗ 𝕃^𝔡𝔯`.

The variation is an endomorphism of the Betti fibre of this diagram, not of the Betti fibre of
all realizations, which is why the diagram is introduced as a quiver of its own. Its formal
periods map to those of `Realization R K` by `MatrixCoeff.map`.

## Main definitions

* `MotivicCoaction.Kummer.Vertex`, `MotivicCoaction.Kummer.Arrow`: the Kummer diagram.
* `MotivicCoaction.Kummer.diagram`: its prefunctor to realizations.
* `MotivicCoaction.Kummer.variation`: the endomorphism `N = T - 1` of the Betti fibre.
* `MotivicCoaction.Kummer.disc`: the induced operator on formal periods of the diagram.

## Main statements

* `MotivicCoaction.Kummer.disc_logD`: `Disc log^𝔪 = 𝕃^𝔪`.
* `MotivicCoaction.Kummer.comul_comp_disc`: `Δ ∘ Disc = (Disc ⊗ id) ∘ Δ`.
* `MotivicCoaction.Kummer.per_disc_logD`: the period of `Disc log^𝔪` is `t`.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

namespace Kummer

open Realization

universe u v

/-- The vertices of the Kummer diagram: the unit `ℚ(0)`, the Kummer object `K_x` and the
Lefschetz object `ℚ(-1)`. -/
inductive Vertex : Type
  /-- The unit `ℚ(0)`. -/
  | unit
  /-- The Kummer object `K_x`. -/
  | kummer
  /-- The Lefschetz object `ℚ(-1)`. -/
  | lefschetz

/-- The arrows of the Kummer diagram: the inclusion `ℚ(0) → K_x` and the projection
`K_x → ℚ(-1)`. -/
inductive Arrow : Vertex → Vertex → Type
  /-- The inclusion `ℚ(0) → K_x`. -/
  | incl : Arrow .unit .kummer
  /-- The projection `K_x → ℚ(-1)`. -/
  | proj : Arrow .kummer .lefschetz

instance : Quiver Vertex := ⟨Arrow⟩

variable (R : Type u) {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

/-- The realization attached to a vertex of the Kummer diagram. -/
noncomputable abbrev diagramObj (ℓ t : K) : Vertex → Realization.{u, v, u} R K
  | .unit => unit R K
  | .kummer => kummer R ℓ t
  | .lefschetz => lefschetz R t

/-- The morphism of realizations attached to an arrow of the Kummer diagram. -/
noncomputable def diagramMap (ℓ t : K) :
    ∀ {X Y : Vertex}, Arrow X Y → (diagramObj R ℓ t X ⟶ diagramObj R ℓ t Y)
  | _, _, .incl => ofUnit R ℓ t
  | _, _, .proj => toLefschetz R ℓ t

/-- The Kummer diagram as a prefunctor to realizations. -/
noncomputable abbrev diagram (ℓ t : K) : Vertex ⥤q Realization.{u, v, u} R K where
  obj := diagramObj R ℓ t
  map f := diagramMap R ℓ t f

/-- The Betti fibre of the Kummer diagram. -/
noncomputable abbrev bettiD (ℓ t : K) : Fibre R Vertex :=
  (bettiFibre.{u, v, u} R K).comap (diagram R ℓ t)

/-- The de Rham fibre of the Kummer diagram. -/
noncomputable abbrev deRhamD (ℓ t : K) : Fibre R Vertex :=
  (deRhamFibre.{u, v, u} R K).comap (diagram R ℓ t)

/-- The variation `N = T - 1` of the monodromy around `x = 0`, as an endomorphism of the Betti
fibre of the Kummer diagram. On `K_x` it sends the class dual to the loop to the class dual to
the path, so that `γ₀ ∘ N = γ₁` and `γ₁ ∘ N = 0`. On the rank one objects it is zero. -/
noncomputable def variation (ℓ t : K) : Fibre.Hom (bettiD R ℓ t) (bettiD R ℓ t) where
  app
    | .unit => 0
    | .kummer => LinearMap.single R (fun _ : Fin 2 => R) 0 ∘ₗ LinearMap.proj 1
    | .lefschetz => 0
  naturality := by
    rintro _ _ (_ | _) x
    · change (LinearMap.single R (fun _ : Fin 2 => R) 0 ∘ₗ LinearMap.proj 1)
          (Hom.betti (ofUnit R ℓ t) x) = Hom.betti (ofUnit R ℓ t) 0
      rw [map_zero]
      simp [ofUnit]
    · change (0 : (Fin 1 → R)) = Hom.betti (toLefschetz R ℓ t)
          ((LinearMap.single R (fun _ : Fin 2 => R) 0 ∘ₗ LinearMap.proj 1) x)
      simp [toLefschetz]

/-- The formal period `1^𝔪` of the Kummer diagram. -/
noncomputable def oneD (ℓ t : K) : MatrixCoeff (bettiD R ℓ t) (deRhamD R ℓ t) :=
  MatrixCoeff.mk (bettiD R ℓ t) (deRhamD R ℓ t) Vertex.unit (LinearMap.proj 0) (Pi.single 0 1)

/-- The formal Lefschetz period `𝕃^𝔪` of the Kummer diagram. -/
noncomputable def lefD (ℓ t : K) : MatrixCoeff (bettiD R ℓ t) (deRhamD R ℓ t) :=
  MatrixCoeff.mk (bettiD R ℓ t) (deRhamD R ℓ t) Vertex.lefschetz (LinearMap.proj 0)
    (Pi.single 0 1)

/-- The formal logarithm `log^𝔪` of the Kummer diagram. -/
noncomputable def logD (ℓ t : K) : MatrixCoeff (bettiD R ℓ t) (deRhamD R ℓ t) :=
  MatrixCoeff.mk (bettiD R ℓ t) (deRhamD R ℓ t) Vertex.kummer (LinearMap.proj 0) (Pi.single 1 1)

/-- The discontinuity operator on the formal periods of the Kummer diagram: the action of the
variation of the Betti fibre. -/
noncomputable def disc (ℓ t : K) :
    MatrixCoeff (bettiD R ℓ t) (deRhamD R ℓ t) →ₗ[R] MatrixCoeff (bettiD R ℓ t) (deRhamD R ℓ t) :=
  MatrixCoeff.mapLeft (variation R ℓ t) (deRhamD R ℓ t)

/-- **The discontinuity of the logarithm is the Lefschetz period**: `Disc log^𝔪 = 𝕃^𝔪`. -/
theorem disc_logD (ℓ t : K) : disc R ℓ t (logD R ℓ t) = lefD R ℓ t := by
  rw [disc, logD, MatrixCoeff.mapLeft_mk]
  have h₁ : (LinearMap.proj 0 : Dual R ((bettiD R ℓ t).obj Vertex.kummer)) ∘ₗ
      (variation R ℓ t).app Vertex.kummer =
      (LinearMap.proj 0 : Dual R ((bettiD R ℓ t).obj Vertex.lefschetz)) ∘ₗ
        (bettiD R ℓ t).map Arrow.proj := by
    refine LinearMap.ext fun x => ?_
    change (LinearMap.proj 0 : (Fin 2 → R) →ₗ[R] R)
        ((LinearMap.single R (fun _ : Fin 2 => R) 0 ∘ₗ LinearMap.proj 1) x) =
      (LinearMap.proj 0 : (Fin 1 → R) →ₗ[R] R) (Hom.betti (toLefschetz R ℓ t) x)
    simp [toLefschetz]
  have h₂ : (deRhamD R ℓ t).map Arrow.proj (Pi.single 1 1) = (Pi.single 0 1 : Fin 1 → R) := by
    change Hom.deRham (toLefschetz R ℓ t) (Pi.single 1 1) = _
    simp [toLefschetz]
  rw [h₁]
  refine (MatrixCoeff.mk_comp (F := bettiD R ℓ t) (G := deRhamD R ℓ t)
    (show Vertex.kummer ⟶ Vertex.lefschetz from Arrow.proj) (LinearMap.proj 0)
    (Pi.single 1 1)).trans ?_
  rw [h₂]
  rfl

/-- The discontinuity of the Lefschetz period vanishes. -/
theorem disc_lefD (ℓ t : K) : disc R ℓ t (lefD R ℓ t) = 0 := by
  rw [disc, lefD, MatrixCoeff.mapLeft_mk]
  have h : (LinearMap.proj 0 : Dual R ((bettiD R ℓ t).obj Vertex.lefschetz)) ∘ₗ
      (variation R ℓ t).app Vertex.lefschetz = 0 :=
    LinearMap.comp_zero _
  rw [h, MatrixCoeff.mk_zero_left]

/-- The discontinuity of `1^𝔪` vanishes. -/
theorem disc_oneD (ℓ t : K) : disc R ℓ t (oneD R ℓ t) = 0 := by
  rw [disc, oneD, MatrixCoeff.mapLeft_mk]
  have h : (LinearMap.proj 0 : Dual R ((bettiD R ℓ t).obj Vertex.unit)) ∘ₗ
      (variation R ℓ t).app Vertex.unit = 0 :=
    LinearMap.comp_zero _
  rw [h, MatrixCoeff.mk_zero_left]

/-- **Discontinuities act on the first entry of the coaction**: on the formal periods of the
Kummer diagram, `Δ ∘ Disc = (Disc ⊗ id) ∘ Δ`. -/
theorem comul_comp_disc (ℓ t : K) :
    MatrixCoeff.comul (bettiD R ℓ t) (deRhamD R ℓ t) (deRhamD R ℓ t) ∘ₗ disc R ℓ t =
      (disc R ℓ t).rTensor (MatrixCoeff (deRhamD R ℓ t) (deRhamD R ℓ t)) ∘ₗ
        MatrixCoeff.comul (bettiD R ℓ t) (deRhamD R ℓ t) (deRhamD R ℓ t) :=
  MatrixCoeff.comul_comp_mapLeft (variation R ℓ t) (deRhamD R ℓ t) (deRhamD R ℓ t)

/-- The formal periods of the Kummer diagram map to the formal periods of realizations. -/
noncomputable def toPeriods (ℓ t : K) :
    MatrixCoeff (bettiD R ℓ t) (deRhamD R ℓ t) →ₗ[R] Periods.{u, v, u} R K :=
  MatrixCoeff.map (diagram R ℓ t) (bettiFibre R K) (deRhamFibre R K)

@[simp]
theorem toPeriods_logD (ℓ t : K) : toPeriods R ℓ t (logD R ℓ t) = logm R ℓ t :=
  MatrixCoeff.map_mk (diagram R ℓ t) (bettiFibre R K) (deRhamFibre R K) Vertex.kummer _ _

@[simp]
theorem toPeriods_lefD (ℓ t : K) : toPeriods R ℓ t (lefD R ℓ t) = lefm R t :=
  MatrixCoeff.map_mk (diagram R ℓ t) (bettiFibre R K) (deRhamFibre R K) Vertex.lefschetz _ _

@[simp]
theorem toPeriods_oneD (ℓ t : K) : toPeriods R ℓ t (oneD R ℓ t) = onem R K :=
  MatrixCoeff.map_mk (diagram R ℓ t) (bettiFibre R K) (deRhamFibre R K) Vertex.unit _ _

/-- The period of the discontinuity of the logarithm is `t`, that is `2πi`. -/
theorem per_disc_logD (ℓ t : K) :
    per R K (toPeriods R ℓ t (disc R ℓ t (logD R ℓ t))) = t := by
  rw [disc_logD, toPeriods_lefD, per_lefm]

end Kummer

end MotivicCoaction
