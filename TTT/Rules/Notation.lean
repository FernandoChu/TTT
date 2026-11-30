import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Mathlib's category notation, displayed everywhere

Mathlib's notations for categories and functors, `f ≫ g`, `𝟙 X`, `C ⥤ D`, `F ⋙ G` and `𝟭 C`, are
scoped in `CategoryTheory`, and those of whiskering in a bicategory, `f ◁ η` and `η ▷ h`, in
`CategoryTheory.Bicategory`, together with their unexpanders: terms are displayed with them only
where these namespaces are open. The documentation is generated with no namespace open, and would
show `CategoryTheory.CategoryStruct.comp f g` for `f ≫ g`. The unexpanders here are global, so that
the notation is displayed everywhere, while it is still parsed only where it is open. The notation
of the library is displayed in the same way, by global unexpanders next to its scoped notation.

This file is imported by `Rules.Category`, so that every file that sees a rule sees it.
-/

namespace CategoryTheory.Notation

open Lean PrettyPrinter

open scoped CategoryTheory Bicategory

/-- Displays `CategoryStruct.comp f g` as `f ≫ g`. -/
@[app_unexpander CategoryStruct.comp]
def unexpandComp : Unexpander
  | `($_ $f $g) => `($f ≫ $g)
  | _ => throw ()

/-- Displays `CategoryStruct.id X` as `𝟙 X`. -/
@[app_unexpander CategoryStruct.id]
def unexpandId : Unexpander
  | `($_ $X) => `(𝟙 $X)
  | _ => throw ()

/-- Displays `Functor C D` as `C ⥤ D`. -/
@[app_unexpander Functor]
def unexpandFunctor : Unexpander
  | `($_ $C $D) => `($C ⥤ $D)
  | _ => throw ()

/-- Displays `Functor.comp F G` as `F ⋙ G`. -/
@[app_unexpander Functor.comp]
def unexpandFunctorComp : Unexpander
  | `($_ $F $G) => `($F ⋙ $G)
  | _ => throw ()

/-- Displays `Functor.id C` as `𝟭 C`. -/
@[app_unexpander Functor.id]
def unexpandFunctorId : Unexpander
  | `($_ $C) => `(𝟭 $C)
  | _ => throw ()

/-- Displays `Bicategory.whiskerLeft f η` as `f ◁ η`. -/
@[app_unexpander Bicategory.whiskerLeft]
def unexpandWhiskerLeft : Unexpander
  | `($_ $f $η) => `($f ◁ $η)
  | _ => throw ()

/-- Displays `Bicategory.whiskerRight η h` as `η ▷ h`. -/
@[app_unexpander Bicategory.whiskerRight]
def unexpandWhiskerRight : Unexpander
  | `($_ $η $h) => `($η ▷ $h)
  | _ => throw ()

end CategoryTheory.Notation
