import TwoCategory.Monad.Basic
import TwoCategory.Monad.PseudoAlgebra
import TwoCategory.Monad.ColaxIdempotent
import TwoCategory.Monad.DistributiveLaw

/-!
# 2-monads

* `Basic`: strict 2-monads and 2-comonads on a 2-category, whose (co)unit and (co)multiplication
  are 2-natural; their 1-dimensional naturality is a rule, so the 2-dimensional one needs no
  transport. Their strict (co)algebras form 2-categories `Alg M` and `Coalg M`, whose laws hold by
  `rfl`. The unit laws of 2-monads are rules from the end of the file on.
* `DistributiveLaw`: distributive laws of a 2-comonad over a 2-monad, 2-natural transformations
  `L R ⟶ R L` compatible with the (co)units and (co)multiplications, as in AWFSs.
* `PseudoAlgebra`: pseudo-algebras of a 2-monad, whose unit and associativity laws hold up to
  coherent invertible 2-cells, and normal pseudo-algebras, whose unit law holds on the nose. The
  associativity law of the 2-monad is a rule there, so the coherence laws need no transport.
* `ColaxIdempotent`: colax idempotent 2-comonads, the dual of lax idempotent (Kock–Zöberlein)
  2-monads, reversing the 1-cells. A colax idempotent 2-comonad has a modification `θ : Tε ⟶ εT`,
  so that `δ_x ⊣ T ε_x`, and the coaction of a strict coalgebra is a split right adjoint right
  inverse (RARI) `ε_x ⊣ c` of the counit, with identity counit (`Coalg.adjunction`). The counit and
  coassociativity laws of 2-comonads are rules from there on.
-/

universe w v u

open CategoryTheory TwoCategory

/-! ## Main results -/

/-- The strict algebras of a 2-monad form a 2-category. -/
example {C : Type u} [TwoCategory.{w, v} C] (M : TwoMonad C) : TwoCategory M.Alg :=
  inferInstance

/-- The coaction of a strict coalgebra of a colax idempotent 2-comonad is right adjoint to the
counit. -/
example {C : Type u} [TwoCategory.{w, v} C] (M : TwoComonad C) (K : M.ColaxIdempotent)
    (A : M.Coalg) : Bicategory.Adjunction (M.ε A.obj) A.coact :=
  A.adjunction K
