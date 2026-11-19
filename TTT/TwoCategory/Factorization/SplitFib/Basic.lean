import TwoCategory.Constructions.Arrow
import TwoCategory.Limits.Comma
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# The dual comma factorization in a 2-category

The dual of `TwoCategory.Factorization.SplitOpfib.Basic`, through the comma objects `B/f` rather
than `f/B`. In a 2-category `B` with comma objects, every 1-cell `f : A ⟶ B` factors as
`f = L'f ≫ R'f : A ⟶ B/f ⟶ B`, through the comma object `B/f` of `𝟙 B` and `f`, with legs
`R'f : B/f ⟶ B` and `q'_f : B/f ⟶ A` and universal 2-cell `ν'_f : R'f ⟶ q'_f ≫ f`:
```
   A ──────𝟙──────╮
   │ ╲            ▼
   │  L'f  B/f ─q'_f─▶ A
   f    ╲  │   ⇗ν'_f   │
   │     ▶ R'f         f
   ▼       ▼           ▼
   B ═════ B ═════════ B
```
`L'f : A ⟶ B/f` is induced by the identity 2-cell of `f`, so `L'f ≫ q'_f = 𝟙 A` and `L'f ≫ R'f = f`,
by `rfl` since the universal property of comma objects is a rule. In `Cat`, `B/f` is the comma
category of the triples `(b, a, β : b ⟶ f a)`, and the algebras of `R'` are the split fibrations
(`Displayed/Fibration/RAlgebra`), as those of the comma factorization through `f/B` are the split
opfibrations. The two factorizations are exchanged by reversing the 2-cells of `B`.

This is a 2-functorial factorization. A square `m : f ⟶ g` of `Arr B` induces
`commaMap m : B/f ⟶ D/g` by the 1-dimensional universal property, and a 2-cell of squares
`α : m ⟶ n` induces `commaMap₂ α : commaMap m ⟶ commaMap n` by the 2-dimensional one. They are
strictly functorial and preserve whiskerings, which are rules. So `L'` and `R'` are strict
2-functors `Arr B ⥤ Arr B` (Mathlib's `StrictPseudofunctor`):

* `L'` sends `f` to `L'f`, `m` to the square `(m.left, commaMap m)` and `α` to
  `(α.left, commaMap₂ α)`;
* `R'` sends `f` to `R'f`, `m` to the square `(commaMap m, m.right)` and `α` to
  `(commaMap₂ α, α.right)`.

The names are those of `SplitOpfib.Basic`, in the namespace `SplitFib`, except for the AWFS
(`splitFibAWFS`).
-/

open CategoryTheory Bicategory

universe w v u

namespace CategoryTheory.TwoCategory.SplitFib

variable {B : Type u} [TwoCategory.{w, v} B] [HasCommas B]

open HasCommas

variable (f : Arr B)

/-- The comma object `B/f` of the identity of the codomain of `f` and `f`. -/
abbrev commaObj : B :=
  comma (𝟙 f.cod) f.hom

/-- The comma cone of `B/f`: legs `R'f : B/f ⟶ B` (`left`) and `q'_f : B/f ⟶ A` (`right`), and the
universal 2-cell `ν'_f : R'f ⟶ q'_f ≫ f` (`hom`). -/
abbrev cone : CommaCone (𝟙 f.cod) f.hom (commaObj f) :=
  commaCone (𝟙 f.cod) f.hom

/-- The first map of the factorization, `L'f : A ⟶ B/f`, induced by the identity 2-cell of `f`. -/
def lMap : f.dom ⟶ commaObj f :=
  (isComma (𝟙 f.cod) f.hom).lift ⟨f.hom, 𝟙 f.dom, 𝟙 f.hom⟩

/-- `L'f` is a section of the projection `q'_f : B/f ⟶ A`. -/
theorem lMap_comp_right : lMap f ≫ (cone f).right = 𝟙 f.dom :=
  rfl

/-- The factorization `f = L'f ≫ R'f`. -/
theorem lMap_comp_left : lMap f ≫ (cone f).left = f.hom :=
  rfl

variable {f} {g h : Arr B}

/-- The 1-cell between comma objects induced by a square, by the 1-dimensional universal property
of `D/g`: the universal 2-cell of `B/f` whiskered with `m.right`. -/
def commaMap (m : f ⟶ g) : commaObj f ⟶ commaObj g :=
  (isComma (𝟙 g.cod) g.hom).lift
    ⟨(cone f).left ≫ m.right, (cone f).right ≫ m.left, (cone f).hom ▷ m.right⟩

/-- The 2-cell between induced 1-cells induced by a 2-cell of squares, by the 2-dimensional
universal property of `D/g`. -/
def commaMap₂ {m n : f ⟶ g} (α : m ⟶ n) : commaMap m ⟶ commaMap n :=
  (isComma (𝟙 g.cod) g.hom).lift₂
    (CommaCone.homMk ((cone f).left ◁ α.right) ((cone f).right ◁ α.left)
      (whisker_exchange (cone f).hom α.right))

/-! ## Functoriality

The induced 1- and 2-cells are functorial, by the universal property of comma objects. These
equations are rules, so that the functors `L'` and `R'` below are strictly functorial by `rfl`. -/

@[rewrite_rule]
theorem commaMap_id : commaMap (𝟙 f) = 𝟙 (commaObj f) :=
  (isComma _ _).ext (by kernel_rfl)

@[rewrite_rule]
theorem commaMap_comp (m : f ⟶ g) (n : g ⟶ h) : commaMap (m ≫ n) = commaMap m ≫ commaMap n :=
  (isComma _ _).ext (by kernel_rfl)

@[rewrite_rule]
theorem commaMap₂_id (m : f ⟶ g) : commaMap₂ (𝟙 m) = 𝟙 (commaMap m) :=
  (isComma _ _).hom_ext (by kernel_rfl) (by kernel_rfl)

@[rewrite_rule]
theorem commaMap₂_comp {m n o : f ⟶ g} (α : m ⟶ n) (β : n ⟶ o) :
    commaMap₂ (α ≫ β) = commaMap₂ α ≫ commaMap₂ β :=
  (isComma _ _).hom_ext (by kernel_rfl) (by kernel_rfl)

@[rewrite_rule]
theorem commaMap₂_whiskerLeft (m : f ⟶ g) {n n' : g ⟶ h} (α : n ⟶ n') :
    commaMap₂ (m ◁ α) = commaMap m ◁ commaMap₂ α :=
  (isComma _ _).hom_ext (by kernel_rfl) (by kernel_rfl)

@[rewrite_rule]
theorem commaMap₂_whiskerRight {m m' : f ⟶ g} (α : m ⟶ m') (n : g ⟶ h) :
    commaMap₂ (α ▷ n) = commaMap₂ α ▷ commaMap n :=
  (isComma _ _).hom_ext (by kernel_rfl) (by kernel_rfl)

/-- Whiskering with `commaMap m` and the legs of comma objects, from the universal property. -/
@[rewrite_rule]
theorem whiskerRight_commaMap_left {f g : Arr B} (m : f ⟶ g) {x : B} {u v : x ⟶ commaObj f}
    (θ : u ⟶ v) : θ ▷ commaMap m ▷ (cone g).left = θ ▷ (cone f).left ▷ m.right := by
  kernel_rfl

@[rewrite_rule]
theorem whiskerRight_commaMap_right {f g : Arr B} (m : f ⟶ g) {x : B} {u v : x ⟶ commaObj f}
    (θ : u ⟶ v) : θ ▷ commaMap m ▷ (cone g).right = θ ▷ (cone f).right ▷ m.left := by
  kernel_rfl

/-! ## The factorization 2-functors -/

/-- The left factor `L' : Arr B ⥤ Arr B`, sending `f` to `L'f : A ⟶ B/f`. -/
def L : StrictPseudofunctor (Arr B) (Arr B) :=
  StrictPseudofunctor.mk''
    { obj f := ⟨f.dom, commaObj f, lMap f⟩
      map m := ⟨m.left, commaMap m, (isComma _ _).ext (by kernel_rfl)⟩
      map₂ α := ⟨α.left, commaMap₂ α, (isComma _ _).hom_ext (by kernel_rfl) (by kernel_rfl)⟩
      map₂_id := by intros; kernel_rfl
      map₂_comp := by intros; kernel_rfl
      map_id := by intros; kernel_rfl
      map_comp := by intros; kernel_rfl
      map₂_whisker_left := by intros; kernel_rfl
      map₂_whisker_right := by intros; kernel_rfl }

/-- The right factor `R' : Arr B ⥤ Arr B`, sending `f` to `R'f : B/f ⟶ B`. -/
def R : StrictPseudofunctor (Arr B) (Arr B) :=
  StrictPseudofunctor.mk''
    { obj f := ⟨commaObj f, f.cod, (cone f).left⟩
      map m := ⟨commaMap m, m.right, by kernel_rfl⟩
      map₂ α := ⟨commaMap₂ α, α.right, by kernel_rfl⟩
      map₂_id := by intros; kernel_rfl
      map₂_comp := by intros; kernel_rfl
      map_id := by intros; kernel_rfl
      map_comp := by intros; kernel_rfl
      map₂_whisker_left := by intros; kernel_rfl
      map₂_whisker_right := by intros; kernel_rfl }

/-! ## The factorization

The components of `L'` and `R'` are rules, as the matcher of rules does not unfold their
definitions to find them. -/

section

variable {f g : Arr B} {m n : f ⟶ g}

@[rewrite_rule] theorem L_obj_hom' (f : Arr B) : (L.obj f).hom = lMap f := rfl
@[rewrite_rule] theorem R_obj_hom' (f : Arr B) : (R.obj f).hom = (cone f).left := rfl
@[rewrite_rule] theorem L_map_left' (m : f ⟶ g) : (L.map m).left = m.left := rfl
@[rewrite_rule] theorem L_map_right' (m : f ⟶ g) : (L.map m).right = commaMap m := rfl
@[rewrite_rule] theorem R_map_left' (m : f ⟶ g) : (R.map m).left = commaMap m := rfl
@[rewrite_rule] theorem R_map_right' (m : f ⟶ g) : (R.map m).right = m.right := rfl
@[rewrite_rule] theorem L_map₂_left' (α : m ⟶ n) : (L.map₂ α).left = α.left := rfl
@[rewrite_rule] theorem L_map₂_right' (α : m ⟶ n) : (L.map₂ α).right = commaMap₂ α := rfl
@[rewrite_rule] theorem R_map₂_left' (α : m ⟶ n) : (R.map₂ α).left = commaMap₂ α := rfl
@[rewrite_rule] theorem R_map₂_right' (α : m ⟶ n) : (R.map₂ α).right = α.right := rfl

end

/-- `L'` and `R'` factor every arrow. -/
theorem L_obj_hom_comp_R_obj_hom (f : Arr B) : (L.obj f).hom ≫ (R.obj f).hom = f.hom :=
  rfl

end CategoryTheory.TwoCategory.SplitFib
