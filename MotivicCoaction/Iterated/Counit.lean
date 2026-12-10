/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Iterated.Basic

/-!
# The counit identities for Goncharov's coproduct

The counit `ε` of the algebra of formal iterated integrals sends every generator to zero, and
Goncharov's coproduct is

`Δ 𝕀(a; w; b) = ∑ 𝕀(a; U; b) ⊗ₜ ∏ 𝕀(gap)`,

the sum being over the subwords `U` of `w`. This file proves the two counit identities

`(ε ⊗ id) ∘ Δ = (x ↦ 1 ⊗ₜ x)`,  `(id ⊗ ε) ∘ Δ = (x ↦ x ⊗ₜ 1)`.

Both sides are homomorphisms of algebras, so it is enough to compare them on a generator
`𝕀(a; w; b)`. For the first identity `ε` kills `𝕀(a; U; b)` unless `U` is empty, and the term of
the empty subword is `1 ⊗ₜ 𝕀(a; w; b)`. For the second identity `ε` kills the product over the
gaps unless every gap is empty, that is unless `U = w`, and the term of the full subword is
`𝕀(a; w; b) ⊗ₜ 1`.

## Main statements

* `MotivicCoaction.IteratedIntegral.map_counitAlgHom_comp_comulAlgHom`: the identity
  `(ε ⊗ id) ∘ Δ = (x ↦ 1 ⊗ₜ x)`.
* `MotivicCoaction.IteratedIntegral.map_id_counitAlgHom_comp_comulAlgHom`: the identity
  `(id ⊗ ε) ∘ Δ = (x ↦ x ⊗ₜ 1)`.
-/

@[expose] public section

open scoped TensorProduct

namespace MotivicCoaction

namespace IteratedIntegral

variable {R : Type*} [CommSemiring R] {S : Type*}

/-- The counit applied to the left factor of the coproduct of a formal iterated integral leaves
the term of the empty subword. -/
theorem map_counitAlgHom_comulAlgHom_I (a : S) (w : List S) (b : S) :
    Algebra.TensorProduct.map (counitAlgHom R S) (AlgHom.id R (IteratedIntegral R S))
      (comulAlgHom R S (I R a w b)) = 1 ⊗ₜ[R] I R a w b := by
  rw [comulAlgHom_I, map_gapSum,
    gapSum_eq_tmul_of_cons_eq_zero R _ b _ _ (fun x U => counitAlgHom_I_cons a x U b)]
  simp

/-- The counit applied to the right factor of the coproduct of a formal iterated integral leaves
the term of the full subword. -/
theorem map_id_counitAlgHom_comulAlgHom_I (a : S) (w : List S) (b : S) :
    Algebra.TensorProduct.map (AlgHom.id R (IteratedIntegral R S)) (counitAlgHom R S)
      (comulAlgHom R S (I R a w b)) = I R a w b ⊗ₜ[R] 1 := by
  rw [comulAlgHom_I, map_gapSum, gapSum_eq_tmul_one R _ b _ _
    (fun l r => counitAlgHom_I_nil l r) (fun l x g r => counitAlgHom_I_cons l x g r)
    (fun r => counitAlgHom_I_nil a r) (fun x g r => counitAlgHom_I_cons a x g r)]
  simp

/-- The left counit identity `(ε ⊗ id) ∘ Δ = (x ↦ 1 ⊗ₜ x)` for Goncharov's coproduct. -/
theorem map_counitAlgHom_comp_comulAlgHom :
    (Algebra.TensorProduct.map (counitAlgHom R S) (AlgHom.id R (IteratedIntegral R S))).comp
      (comulAlgHom R S) = (Algebra.TensorProduct.lid R (IteratedIntegral R S)).symm := by
  refine algHom_ext_I fun a x w b => ?_
  simpa using map_counitAlgHom_comulAlgHom_I a (x :: w) b

/-- The right counit identity `(id ⊗ ε) ∘ Δ = (x ↦ x ⊗ₜ 1)` for Goncharov's coproduct. -/
theorem map_id_counitAlgHom_comp_comulAlgHom :
    (Algebra.TensorProduct.map (AlgHom.id R (IteratedIntegral R S)) (counitAlgHom R S)).comp
      (comulAlgHom R S) = (Algebra.TensorProduct.rid R R (IteratedIntegral R S)).symm := by
  refine algHom_ext_I fun a x w b => ?_
  simpa using map_id_counitAlgHom_comulAlgHom_I a (x :: w) b

end IteratedIntegral

end MotivicCoaction
