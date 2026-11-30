import TwoCategory.Monad.Basic
import TwoCategory.Monad.ComonadLaws
import TwoCategory.Monad.DistributiveLaw

/-!
# 2-monads

* `Basic`: strict 2-monads and 2-comonads on a 2-category, whose (co)unit and (co)multiplication
  are 2-natural; their 1-dimensional naturality is a rule, so the 2-dimensional one needs no
  transport. Their strict (co)algebras form 2-categories `Alg M` and `Coalg M`, whose laws hold by
  `rfl`. The unit laws of 2-monads are rules from the end of the file on.
* `DistributiveLaw`: distributive laws of a 2-comonad over a 2-monad, 2-natural transformations
  `L R ⟶ R L` compatible with the (co)units and (co)multiplications, as in AWFSs.
* `ComonadLaws`: the counit and coassociativity laws of 2-comonads, with their whiskered forms and
  their images by `T`, as rules, in a file of their own so that only the files using them see
  them.
-/

universe w v u

open CategoryTheory TwoCategory

/-! ## Main results -/

/-- The strict algebras of a 2-monad form a 2-category. -/
example {C : Type u} [TwoCategory.{w, v} C] (M : TwoMonad C) : TwoCategory M.Alg :=
  inferInstance
