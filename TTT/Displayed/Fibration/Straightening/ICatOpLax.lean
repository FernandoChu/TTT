import Displayed.Fibration.Basic
import Rules.OpFunctor
import Tactic.KernelTactic
import Mathlib.CategoryTheory.Category.Cat

/-!
# Contravariant indexed categories and oplax natural transformations

For a category `A`, strict functors `F G : Aᵒᵖ ⥤ Cat` and *oplax natural transformations* between
them (`OplaxTrans F G`): functors `app a : F a ⥤ G a` and 2-cells `F f ⋙ app a ⟶ app a' ⋙ G f` for
`f : a ⟶ a'`, given by their components `naturality f y : app a (F f y) ⟶ G f (app a' y)`,
natural in `y` and compatible with identities and composites. This is the dual of
`Opfibration/Straightening/ICatLax.lean`.

Here `Aᵒᵖ` is the strictly involutive opposite `Op' A = opFunctor'.obj A`, whose objects are those
of `A` and whose morphisms `a' ⟶ a` are the morphisms `a ⟶ a'` of `A`, rather than Mathlib's `Aᵒᵖ`,
whose objects are wrapped in `Opposite`. So `F a` needs no `op`, and over a category that is its
own opposite, such as the empty context `discrete' PUnit`, the contravariant indexed categories are
the covariant ones. `F f` is `F.mapOp f`, `F` applied to the morphism `f` of `A`.

With the functor laws as rules, including those of `Functor.mapOp` (`Rules.OpFunctor`), `G (𝟙 a) y`
is `y` and `G (f ≫ g) y` is `G f (G g y)`, so the unit and composition laws of the 2-cells, which
are rules too, are plain equations.

The category of contravariant indexed categories and oplax transformations is displayed over `Cat`
(`ICatOpLax`): an object over `A` is a functor `Op' A ⥤ Cat`, and a morphism over `u : A ⟶ B` from
`F` to `G` is an oplax transformation `OplaxTrans F (ICatOpLax.reindex u G)`, where
`ICatOpLax.reindex u G` is `opFunctor'.map u ⋙ G` written out, through `Functor.mkOp`. Its laws hold
by `rfl`. Reindexing `ICatOpLax.pull u G = ICatOpLax.reindex u G` and the identity transformations
make it a split fibration over `Cat`, whose splitting laws hold by `rfl`.

`Op` in `ICatOp` means contravariant (functors `Op' A ⥤ Cat`), not the pointwise opposite
`F ⋙ opFunctor'` of an indexed category. `Lax` matches `SplitFibLax` (any displayed functor), to
which these transformations unstraighten. Relative to the morphisms of `Op' A`, they are the oplax
transformations of `[Aᵒᵖ, Cat]`, in the direction of Mathlib's `Oplax.OplaxTrans`, hence the name
`OplaxTrans`: the category is named after the fibred side, and its morphisms after what they are.

Some of these definitional equalities are checked in the kernel (`kernel_exact`, `kernel_rfl'`):
the elaborator is slow on them, as it tries the rules of `Rules.OpFunctor` at every `Functor.map`.
-/

universe v u v₁ u₁ v₂ u₂

namespace Displayed

open CategoryTheory Displayed

open scoped Displayed

section OplaxTrans

variable {A : Type u₁} [Category.{v₁} A]

/-- The reindexing `ICatOpLax.reindex u G` of `G : Op' B ⥤ Cat` along `u : A ⥤ B`, sending `a` to
`G (u a)` and `f` to `G.mapOp (u.map f)`. It is `opFunctor'.map u ⋙ G`, written out. -/
def ICatOpLax.reindex {B : Type u₂} [Category.{v₂} B] (u : A ⥤ B) (G : Op' B ⥤ Cat.{v, u}) :
    Op' A ⥤ Cat.{v, u} :=
  Functor.mkOp (fun a => G.obj (u.obj a)) (fun f => G.mapOp (u.map f)) (fun _ => rfl)
    (fun _ _ => rfl)

/-- An oplax natural transformation between strict functors `F G : Op' A ⥤ Cat`: functors
`app a : F a ⥤ G a`, and natural 2-cells `F f ⋙ app a ⟶ app a' ⋙ G f` with components
`naturality f y`, which are the identity at `𝟙 a` and compose at `f ≫ g`. -/
structure OplaxTrans (F G : Op' A ⥤ Cat.{v, u}) where
  /-- The component functors. -/
  app : ∀ a : A, F.obj a ⥤ G.obj a
  /-- The components of the 2-cell `F f ⋙ app a ⟶ app a' ⋙ G f`. -/
  naturality : ∀ {a a' : A} (f : a ⟶ a') (y : F.obj a'),
    (app a).obj ((F.mapOp f).toFunctor.obj y) ⟶ (G.mapOp f).toFunctor.obj ((app a').obj y)
  naturality_naturality : ∀ {a a' : A} (f : a ⟶ a') {x y : F.obj a'} (φ : x ⟶ y),
    (app a).map ((F.mapOp f).toFunctor.map φ) ≫ naturality f y =
      naturality f x ≫ (G.mapOp f).toFunctor.map ((app a').map φ)
  naturality_id : ∀ {a : A} (y : F.obj a), naturality (𝟙 a) y = 𝟙 ((app a).obj y)
    := by intros; rfl
  naturality_comp : ∀ {a a' a'' : A} (f : a ⟶ a') (g : a' ⟶ a'') (y : F.obj a''),
    naturality (f ≫ g) y =
      naturality f ((F.mapOp g).toFunctor.obj y) ≫ (G.mapOp f).toFunctor.map (naturality g y)
    := by intros; rfl

attribute [rewrite_rule] OplaxTrans.naturality_id OplaxTrans.naturality_comp

namespace OplaxTrans

variable {F G H : Op' A ⥤ Cat.{v, u}}

/-- Oplax transformations are determined by their components and 2-cells. -/
theorem ext' {α β : OplaxTrans F G}
    (happ_obj : ∀ (a : A) (x : F.obj a), (α.app a).obj x = (β.app a).obj x)
    (happ_map : ∀ (a : A) {x y : F.obj a} (φ : x ⟶ y), (α.app a).map φ ≍ (β.app a).map φ)
    (hnat : ∀ {a a' : A} (f : a ⟶ a') (y : F.obj a'), α.naturality f y ≍ β.naturality f y) :
    α = β := by
  obtain ⟨app, nat, _, _, _⟩ := α
  obtain ⟨app', nat', _, _, _⟩ := β
  obtain rfl : app = app' :=
    funext fun a => Functor.hext (happ_obj a) fun _ _ φ => happ_map a φ
  obtain rfl : @nat = @nat' := by
    funext a a' f y
    exact eq_of_heq (hnat f y)
  rfl

/-- The identity oplax transformation. -/
protected def id (F : Op' A ⥤ Cat.{v, u}) : OplaxTrans F F where
  app _ := 𝟭 _
  naturality _ _ := 𝟙 _
  naturality_naturality {_ _} _ {_ _} _ := rfl

/-- Vertical composition of oplax transformations. -/
def vcomp (α : OplaxTrans F G) (β : OplaxTrans G H) : OplaxTrans F H where
  app a := α.app a ⋙ β.app a
  naturality f y := (β.app _).map (α.naturality f y) ≫ β.naturality f ((α.app _).obj y)
  naturality_naturality {a a'} f {x y} φ := by
    kernel_exact (congrArg (fun t => (β.app a).map t ≫ β.naturality f ((α.app a').obj y))
      (α.naturality_naturality f φ)).trans
      (congrArg ((β.app a).map (α.naturality f x) ≫ ·)
        (β.naturality_naturality f ((α.app a').map φ)))
  naturality_comp {a _ _} f g y := by
    kernel_exact congrArg (fun t => (β.app a).map (α.naturality f ((F.mapOp g).toFunctor.obj y)) ≫
        t ≫ (H.mapOp f).toFunctor.map (β.naturality g ((α.app _).obj y)))
      (β.naturality_naturality f (α.naturality g y))

/-- Restriction of an oplax transformation along a functor `u : B ⥤ A`. -/
def whiskerLeft {B : Type u₂} [Category.{v₂} B] (u : B ⥤ A) (α : OplaxTrans F G) :
    OplaxTrans (ICatOpLax.reindex u F) (ICatOpLax.reindex u G) where
  app b := α.app (u.obj b)
  naturality f y := α.naturality (u.map f) y
  naturality_naturality {_ _} f {_ _} φ := α.naturality_naturality (u.map f) φ

end OplaxTrans

end OplaxTrans

/-! ## The displayed category of contravariant indexed categories -/

-- The universes of the fibers `Cat.{v, u}` only occur in the levels of `ICatOpLax` through the
-- `max` of the levels of its objects and morphisms.
set_option linter.checkUnivs false in
/-- The contravariant indexed categories and oplax transformations, displayed over `Cat`: an object
over `A` is a functor `Op' A ⥤ Cat`, and a morphism over `u : A ⟶ B` from `F` to `G` is an oplax
transformation `OplaxTrans F (ICatOpLax.reindex u G)`. Composition restricts the second
transformation along the first base functor. -/
def ICatOpLax : Displayed Cat.{v₁, u₁} where
  Ob A := Op' A ⥤ Cat.{v, u}
  Hom u F G := OplaxTrans F (ICatOpLax.reindex u.toFunctor G)
  id F := OplaxTrans.id F
  comp {_ _ _ u _ _ _ _} α β := OplaxTrans.vcomp α (OplaxTrans.whiskerLeft u.toFunctor β)
  -- The two sides agree componentwise by `rfl`, but the kernel does not see it on the whole
  -- structure, so we go through `ext'`, with the components compared in the kernel.
  assoc _ _ _ := OplaxTrans.ext' (fun _ _ => rfl) (fun _ _ _ _ => HEq.rfl)
    (fun _ _ => by kernel_rfl')

namespace ICatOpLax

/-- Reindexing `pull u G = ICatOpLax.reindex u G` of `G : Op' B ⥤ Cat` along `u : A ⟶ B`. -/
def pull {A B : Cat.{v₁, u₁}} (u : A ⟶ B) (G : Op' B ⥤ Cat.{v, u}) : Op' A ⥤ Cat.{v, u} :=
  ICatOpLax.reindex u.toFunctor G

/-- The cartesian lift `pull u G ⟶[u] G`: the identity transformation. -/
def clift {A B : Cat.{v₁, u₁}} (u : A ⟶ B) (G : Op' B ⥤ Cat.{v, u}) :
    ICatOpLax.{v, u}.Hom u (pull u G) G :=
  OplaxTrans.id (ICatOpLax.reindex u.toFunctor G)

/-- The chosen lift is cartesian: a transformation over `g ≫ u` is its own factorization. -/
def isCartesianClift {A B : Cat.{v₁, u₁}} (u : A ⟶ B) (G : Op' B ⥤ Cat.{v, u}) :
    IsCartesian (clift u G) where
  lift _ _ χ := χ
  lift_fac _ _ _ := rfl
  lift_uniq _ hψ := hψ

end ICatOpLax

/-- **`ICatOpLax` is a split fibration over `Cat`**, cloven by reindexing
`ICatOpLax.pull u G = ICatOpLax.reindex u G`, with the identity transformations as chosen lifts. -/
instance ICatOpLax.preSplitFib : PreSplitFib ICatOpLax.{v, u, v₁, u₁} where
  pull u G := ICatOpLax.pull u G
  clift u G := ICatOpLax.clift u G
  isCartesianClift u G := ICatOpLax.isCartesianClift u G

/-- `ICatOpLax` is a split fibration: its chosen lifts, identity transformations, are strictly
functorial, by `rfl`. -/
instance ICatOpLax.splitFib : SplitFib ICatOpLax.{v, u, v₁, u₁} := {}

end Displayed
