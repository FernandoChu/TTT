import Logic.EmptyUnique

/-!
# Logic

Principles about Lean's types that are independent of its axioms.

* `EmptyUnique`: uniqueness of empty types, `EmptyUnique.{u}`, which holds in the set-theoretic
  model of Lean, assumed as the axiom `emptyUnique`, the one axiom of the library besides Lean's.
  It makes discrete categories their own opposites (`CategoryTheory/Opposite/Discrete`), and so
  the discrete types of the discrete model (op-Disc,
  `ComprehensionCategory/Model/OverCat/Discrete`), and lets op-Disc be a rewrite rule
  (`ComprehensionCategory/Model/OverCat/Shared/OpDisc`).
-/

universe u

/-! ## Main results -/

/-- An empty type is `PEmpty`. -/
recall EmptyUnique.eq_pempty (α : Type u) [IsEmpty α] : α = PEmpty
