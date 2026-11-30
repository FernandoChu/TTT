import Mathlib.Basic.IsEmpty.Defs

/-!
# Uniqueness of empty types

`EmptyUnique.{u}` states that any two empty types of `Type u` are equal. It is the analogue for
types of what `propext` gives for propositions, where any two false propositions are equal.

It holds in the set-theoretic model of Lean, where types are sets and every empty type is the
empty set, so it is consistent with Lean's axioms, but it is independent of them: two empty types,
such as `PEmpty` and `Fin 0`, are not provably equal. The library assumes it, as the paper does, as
the axiom `emptyUnique`, the one axiom of the library besides Lean's.

It makes a discrete category its own opposite (`CategoryTheory/Opposite/Discrete`): the morphisms
`x ⟶ y` and `y ⟶ x` of a discrete category are equal when `x = y`, and empty types otherwise. As an
axiom rather than a hypothesis, it also lets op-Disc be a rewrite rule
(`ComprehensionCategory/Model/OverCat/Shared/OpDisc`): a rule cannot have a hypothesis that its
left-hand side does not bind.

Terms do not record the rules that the kernel used to check them, so `#print axioms` counts the
axioms of every rule reachable from the constants of a declaration, in the environment where it is
run. In a file that imports `Shared/OpDisc`, it lists `emptyUnique` for every declaration that
mentions an opposite type, even one checked before the rules existed (as `homDisc_eq`); in a file
that does not, only for the declarations that use the axiom.
-/

universe u

/-- **Uniqueness of empty types**: any two empty types of `Type u` are equal. It holds in the
set-theoretic model of Lean, but is independent of its axioms. -/
def EmptyUnique : Prop :=
  ∀ α β : Type u, IsEmpty α → IsEmpty β → α = β

/-- **Uniqueness of empty types, as an axiom**: any two empty types of `Type u` are equal. -/
axiom emptyUnique : EmptyUnique.{u}

/-- An empty type is `PEmpty`. -/
theorem EmptyUnique.eq_pempty (α : Type u) [IsEmpty α] : α = PEmpty :=
  emptyUnique α PEmpty inferInstance inferInstance
