# Developing

Notes for anyone extending this repository. They record the conventions the files follow and the
traps that cost time while writing them.

## Commands

```
lake build                              # everything
lake build MotivicCoaction.MatrixCoeff  # one module and what it imports
lake lint                               # the Batteries linter on the whole library
```

Always check a file through `lake build <Module>`. A bare `lake env lean File.lean` does not apply
the options of `lakefile.toml`, and several files need `maxSynthPendingDepth = 3` to find
instances. If a quick check without writing build products is wanted, pass the options by hand:

```
lake env lean -DmaxSynthPendingDepth=3 -DautoImplicit=false -DrelaxedAutoImplicit=false File.lean
```

## File template

```lean
/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.MatrixCoeff
public import Mathlib.Some.Module

/-!
# Title of the file

What the file is about, with the mathematics stated plainly.

## Main definitions

* `MotivicCoaction.foo`: one line.

## Main statements

* `MotivicCoaction.foo_bar`: one line.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

end MotivicCoaction
```

## Conventions

* Mathlib naming and style, lines of at most 100 characters.
* Spelling follows the identifiers and the notes this project accompanies: `fibre`, with `-ize`
  endings (`realization`). The pure elements `[X, γ, v]` are called generators or formal matrix
  coefficients, never symbols, because in the physics literature the symbol of a polylogarithm
  is a different object.
* Every definition, structure, class and instance has a docstring, and so does every main
  theorem. The linter checks the first group.
* No `sorry`, no new axioms, no `native_decide`. Avoid `erw`. Raise `maxHeartbeats` only as a
  last resort and say why in a comment.
* Definitions are basis free. Formulas that mention a basis are stated for an arbitrary finite
  basis, so that examples can use whichever basis is convenient.
* The de Rham factor of the coaction is on the right. A generator `[X, γ, v]` has the functional on
  the first fibre first.
* Prose in docstrings is written in full sentences, without em dashes.

## The core API in one screen

* `Fibre R C`: finite free modules `F.obj X` on the vertices of a quiver `C` and linear maps
  `F.map f` on its arrows.
* `MatrixCoeff F G`: the module of generators. `MatrixCoeff.mk F G X γ v` is `[X, γ, v]`,
  `MatrixCoeff.of F G X` is the linear map from `(F X)* ⊗ G X`, and
  `MatrixCoeff.mk_comp f γ v : mk F G X (γ ∘ₗ F.map f) v = mk F G Y γ (G.map f v)` is the relation.
* Maps out: `MatrixCoeff.lift φ hφ` with `lift_mk`, the linear equivalence
  `MatrixCoeff.liftEquiv F G P` from the submodule `MatrixCoeff.compatible F G P` of compatible
  families, and `MatrixCoeff.hom_ext` (two linear maps that agree on generators are equal).
  `MatrixCoeff.induction_on` proves a property of all elements from zero, generators and sums.
* `MatrixCoeff.comul F G H : MatrixCoeff F H →ₗ[R] MatrixCoeff F G ⊗[R] MatrixCoeff G H` with
  `comul_mk b γ v` for any finite basis `b` of `G.obj X`, `MatrixCoeff.counit F` with `counit_mk`,
  `comul_coassoc F G H K`, and the instance `Coalgebra R (MatrixCoeff F F)`.
* `RightComodule R A M`, `LeftComodule R A M` and the instances on `MatrixCoeff F G`.
* `Comparison F G K` with `pairing` and `pairing_comp`, `Comparison.per`, `per_mk`,
  `Comparison.ofLinear`, `Comparison.perEquiv`, `Comparison.comp`, `per_comp`, `comp_pairing`.
* `Fibre.comap Φ F`, `MatrixCoeff.map Φ F G`, `Comparison.comap Φ c`.
* `Realization R K` with `B`, `dR`, `period`, morphisms `Realization.Hom` with `betti`, `deRham`,
  `period_comp`, the fibres `bettiFibre R K` and `deRhamFibre R K`, the generators `pm X γ ω` and
  `pdr X η ω`, `per R K`, `coaction R K`, and `ofMatrix R P`.

## Traps

1. **Lakefile options.** See "Commands". The symptom of forgetting them is a failure to
   synthesize `AddCommGroup` on a direct sum of tensor products.
2. **Implicit binders in a hypothesis.** A hypothesis of the form `∀ {X Y : C} (f : X ⟶ Y), ...`
   passed to a definition gets eta-expanded by the elaborator, and `simp` lemmas about that
   definition then fail to fire because the proof argument is never unified. Use explicit binders
   `∀ (X Y : C) (f : X ⟶ Y), ...`, as `MatrixCoeff.lift` does. Structure fields may keep implicit
   binders.
3. **`mk` name clashes.** Inside `namespace Comparison` or `namespace Fibre`, a bare `mk` is the
   structure constructor. Write `MatrixCoeff.mk` there.
4. **`simp` with a partly applied lemma.** `simp only [Coeff.comul_tmul (Free.chooseBasis R _)]`
   can silently fail to rewrite when implicit module arguments are left open. Give all arguments
   and use `rw [Coeff.comul_tmul b γ v]`.
5. **Equality of linear maps.** Out of `MatrixCoeff F G` use `refine hom_ext fun X γ v => ?_`; out
   of a tensor product use `TensorProduct.ext'`.
6. **Unification with holes can time out.** `Comparison.per_mk _ X γ ω` made the elaborator search
   for the comparison and time out. Write the comparison explicitly.
7. **Reducibility.** Structure-valued definitions that appear inside types, such as `ofMatrix`,
   `bettiFibre` and `Fibre.comap`, are `abbrev`s, so that `(ofMatrix R P).B` reduces to `m → R`
   where `simp` needs it. Generators such as `pm` and `Kummer.logm` are ordinary definitions; unfold
   them with `rw [logm]` or `simp [logm]`.
8. **`rw` closes goals by `rfl`.** A trailing `rfl` after `rw [...]` may then fail with "no goals".
9. **Universes.** `Realization.{u, v, w} R K` uses one universe `w` for both modules. Two separate
   universes that only occur together trigger the universe linter and make elaboration ambiguous.
10. **The quotient is opaque on purpose.** `MatrixCoeff F G` is a `def`. Do not unfold it; go
    through `mk`, `of`, `lift`, `hom_ext` and `induction_on`.
11. **`simp` inside the body of a definition.** In a proof that is part of a definition, for
    example the `naturality` field of a structure instance or the compatibility argument of
    `MatrixCoeff.lift`, `simp only [τ.naturality f x]` with a field of a structure variable
    sometimes does not rewrite although the same call works in a theorem. Use `rw` there, or
    state the fact as a lemma first (`Fibre.Hom.comp_map_comp_app` is an example).

12. **Precedence of `⊗ₜ`.** The notation `⊗ₜ[R]` binds more tightly than `^`, `*` and `•`, so
    `a ^ k ⊗ₜ[R] b` is `a ^ (k ⊗ₜ[R] b)` and fails with a missing `Module R ℕ` instance. Write
    `(a ^ k) ⊗ₜ[R] (b * c)`.
13. **Opening `Realization`.** The namespace is `MotivicCoaction.Realization`, so
    `open Realization` has to come after `namespace MotivicCoaction`.
14. **Reindexing a sum over `Finset.range`.** The lemma is `Finset.sum_flip`
    (`∑ r ∈ range (n + 1), f (n - r) = ∑ k ∈ range (n + 1), f k`).
15. **Rewriting a realization.** In `pm X γ ω` the type of `γ` depends on `X`, so `rw [h]` with
    `h : X = Y` fails with "motive is not type correct". For matrix realizations rewrite the
    matrix instead: `change pm (ofMatrix R P) _ _ = _; rw [hP]`, which works because the Betti
    and de Rham modules of `ofMatrix R P` do not depend on `P`.
16. **Analysis imports.** `Examples/KummerIntegrals.lean` imports
    `Mathlib.Analysis.SpecialFunctions.Integrals.Basic` and
    `Mathlib.MeasureTheory.Integral.CircleIntegral`. Built from source they cost about 120 more
    Mathlib files; with `lake exe cache get` this does not matter.
17. **Deprecated names in this Mathlib.** `TensorProduct.induction_on` (use `inductionOn`, no
    zero case), `if_true` (use `ite_true`), `if_neg`; `LinearMap.coeFn_sum` does not exist (use
    `LinearMap.sum_apply`). `MatrixCoeff.lift_mk _ _ X η ω` with holes can time out (trap 6);
    `rw [decomposeWeight, pdr, MatrixCoeff.lift_mk]` works.
18. **`simp` and generic linearity lemmas.** `simp` does not fire `Realization.pm_smul_left` and
    its siblings on matrix realizations (a discrimination-tree indexing problem); use `rw` or
    term mode.
19. **`simp` and morphisms built as structure literals.** `simp` does not find lemmas whose left
    side mentions `Hom.betti (ofKummer ..)` or `Hom.betti (toLower ..)` (the stored keys keep an
    unreduced projection of a structure literal). Use `rw`, and do not tag such lemmas `@[simp]`.
20. **`change` between fibre instances and Pi instances** can time out; rewrite first with an
    `rfl` lemma that states the component in the Pi form (`Dilog.variation₀_app_dilog`).
