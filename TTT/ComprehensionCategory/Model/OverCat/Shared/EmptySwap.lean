import ComprehensionCategory.Model.OverCat.Cat.Basic
import ComprehensionCategory.Model.OverCat.CatOp.Basic
import ComprehensionCategory.Term
import CategoryTheory.Discrete
import Tactic.KernelTactic

/-!
# ◇-Swap: the types in the empty context

The empty context `ctx₀` is the category `discrete' PUnit` with one object, terminal in `Cat`
(`isTerminalDiscrete'PUnit`). Its opposite has one object too, so a covariant type in the empty
context, a functor `ctx₀ ⥤ Cat`, is a contravariant one, `ctx₀ᵒᵖ ⥤ Cat`, by composing with `unop`
(`swapTy`, inverse to `unswapTy`, `swapTyEquiv`): this is ◇-Swap-Ty.

The fibres of the category model and of the contravariant one over `ctx₀` are isomorphic, and the
comprehensions agree on them:

* `swapFiber : ICatLax.Fiber ctx₀ ⥤ ICatOpLax.Fiber ctx₀` is `swapTy` on objects, and sends a lax
  transformation to the one with the same components: its 2-cells are at the morphisms of `ctx₀`,
  which are identities, where they are identities. It is bijective on objects and fully faithful
  (`swapFiberFullyFaithful`), so it is an isomorphism of categories.
* The context extensions are isomorphic over `ctx₀` (`swapExtIso`, `swapExtIso_hom_proj`): both
  have the pairs `(⟨⟩, x)` of an object of `A ⟨⟩` as objects, and the morphisms of `A ⟨⟩` as
  morphisms, which the covariant model writes `A f x ⟶ y` and the contravariant one `x ⟶ A f y`.
  The isomorphism is natural in the morphisms of the fibre (`swapExtIso_naturality`).
* So the terms are the same (`swapTmEquiv`): this is ◇-Swap-Tm.

The paper has the fibres equal. Here they are not equal by `rfl`: `A.map f` is the identity for
every morphism `f` of `ctx₀`, which is `𝟙 ⟨⟩` by eta, but the rule `Functor.map_id` only rewrites
`A.map (𝟙 ⟨⟩)`, and the rules rewrite `A.map (𝟙 ⟨⟩)` before the elaborator can compare it with
`A.map f`. So the definitions take the objects of `ctx₀` apart and rewrite `f` to `𝟙 ⟨⟩`
(`discrete'_hom_ext`), after which the rules apply: in the data, through `eqToHom` and the
transports `flipHom` and `unflipHom` between `A f x ⟶ y` and `x ⟶ A f y`. For the same reason,
`unswapTy (swapTy A)` and `A` agree componentwise by `rfl`, but the kernel does not compare them as
structures, so they are equal by extensionality, and `swapFiber` is an isomorphism as a fully
faithful functor bijective on objects rather than with an inverse functor.
-/

universe u

namespace ComprehensionCategory.OverCat

open CategoryTheory Opposite Displayed Opfibration.Straightening Fibration.Straightening

open scoped Displayed

/-- **The empty context** `⋄`: the category `discrete' PUnit` with one object, terminal in `Cat`
(`isTerminalDiscrete'PUnit`). -/
abbrev ctx₀ : Cat.{u, u} :=
  discrete' PUnit.{u + 1}

/-- The object of the empty context. -/
abbrev pt₀ : ctx₀.{u} :=
  PUnit.unit

/-! ## Types -/

/-- **◇-Swap on types**: a type of the category model in the empty context, `A : ctx₀ ⥤ Cat`, as
a type of the contravariant one, `unop ⋙ A : ctx₀ᵒᵖ ⥤ Cat`. -/
def swapTy (A : ICatLax.{u, u}.Ty ctx₀) : ICatOpLax.{u, u}.Ty ctx₀ where
  obj x := A.obj x.unop
  map f := A.map f.unop
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    obtain ⟨⟨⟩⟩ := X
    obtain ⟨⟨⟩⟩ := Y
    obtain ⟨⟨⟩⟩ := Z
    obtain rfl : f = 𝟙 _ := Quiver.Hom.unop_inj (discrete'_hom_ext _ _)
    obtain rfl : g = 𝟙 _ := Quiver.Hom.unop_inj (discrete'_hom_ext _ _)
    rfl

/-- A type of the contravariant model in the empty context, `B : ctx₀ᵒᵖ ⥤ Cat`, as a type of the
category model, `op ⋙ B : ctx₀ ⥤ Cat`. -/
def unswapTy (B : ICatOpLax.{u, u}.Ty ctx₀) : ICatLax.{u, u}.Ty ctx₀ where
  obj x := B.obj (op x)
  map f := B.map f.op
  map_id _ := rfl
  map_comp f g := by
    obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
    obtain rfl : g = 𝟙 _ := discrete'_hom_ext _ _
    rfl

/-- `unswapTy` is a left inverse of `swapTy`. -/
theorem unswapTy_swapTy (A : ICatLax.{u, u}.Ty ctx₀) : unswapTy (swapTy A) = A := by
  refine CategoryTheory.Functor.ext (F := unswapTy (swapTy A)) (G := A) (fun _ => rfl) ?_
  rintro ⟨⟩ ⟨⟩ f
  obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
  rfl

/-- `unswapTy` is a right inverse of `swapTy`. -/
theorem swapTy_unswapTy (B : ICatOpLax.{u, u}.Ty ctx₀) : swapTy (unswapTy B) = B := by
  refine CategoryTheory.Functor.ext (F := swapTy (unswapTy B)) (G := B) (fun _ => rfl) ?_
  rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ f
  obtain rfl : f = 𝟙 _ := Quiver.Hom.unop_inj (discrete'_hom_ext _ _)
  rfl

/-- **◇-Swap-Ty**: the covariant and the contravariant types in the empty context are the same. -/
def swapTyEquiv : ICatLax.{u, u}.Ty ctx₀ ≃ ICatOpLax.{u, u}.Ty ctx₀ where
  toFun := swapTy
  invFun := unswapTy
  left_inv := unswapTy_swapTy
  right_inv := swapTy_unswapTy

/-! ## Context extensions -/

section Ext

variable (A : ICatLax.{u, u}.Ty ctx₀)

/-- A morphism `A f x ⟶ y` of the context extension of the category model, as a morphism
`x ⟶ A f y` of that of the contravariant model: `A f` is the identity. -/
def flipHom {x y : ctx₀.{u}} (f : x ⟶ y) {a : A.obj x} {b : A.obj y}
    (φ : (A.map f).toFunctor.obj a ⟶ b) : a ⟶ (A.map f).toFunctor.obj b := by
  cases x; cases y
  obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
  exact φ

/-- A morphism `x ⟶ A f y`, as a morphism `A f x ⟶ y`: the inverse of `flipHom`. -/
def unflipHom {x y : ctx₀.{u}} (f : x ⟶ y) {a : A.obj x} {b : A.obj y}
    (φ : a ⟶ (A.map f).toFunctor.obj b) : (A.map f).toFunctor.obj a ⟶ b := by
  cases x; cases y
  obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
  exact φ

/-- An object `(⟨⟩, x)` of `ctx₀ ▹ A`. -/
abbrev extMk (x : A.obj pt₀) : (ctx₀ ▹ A : Cat.{u, u}) :=
  ⟨pt₀, x⟩

/-- An object `(⟨⟩, x)` of `ctx₀ ▹ swapTy A`. -/
abbrev swapExtMk (x : A.obj pt₀) : (ctx₀ ▹ swapTy A : Cat.{u, u}) :=
  ⟨pt₀, x⟩

/-- An object of `ctx₀ ▹ A` as one of `ctx₀ ▹ swapTy A`. -/
abbrev swapExtObj (X : (ctx₀ ▹ A : Cat.{u, u})) : (ctx₀ ▹ swapTy A : Cat.{u, u}) :=
  ⟨X.1, X.2⟩

/-- An object of `ctx₀ ▹ swapTy A` as one of `ctx₀ ▹ A`. -/
abbrev unswapExtObj (X : (ctx₀ ▹ swapTy A : Cat.{u, u})) : (ctx₀ ▹ A : Cat.{u, u}) :=
  ⟨X.1, X.2⟩

/-- A morphism of `ctx₀ ▹ A` as one of `ctx₀ ▹ swapTy A`, by `flipHom`. -/
def swapExtMap {X Y : (ctx₀ ▹ A : Cat.{u, u})} (F : X ⟶ Y) :
    swapExtObj A X ⟶ swapExtObj A Y :=
  ⟨F.base, flipHom A F.base F.fiber⟩

/-- A morphism of `ctx₀ ▹ swapTy A` as one of `ctx₀ ▹ A`, by `unflipHom`. -/
def unswapExtMap {X Y : (ctx₀ ▹ swapTy A : Cat.{u, u})} (F : X ⟶ Y) :
    unswapExtObj A X ⟶ unswapExtObj A Y :=
  ⟨F.base, unflipHom A F.base F.fiber⟩

/-- `swapExtMap` preserves composites. -/
theorem swapExtMap_comp {x y z : A.obj pt₀} (f g : pt₀.{u} ⟶ pt₀)
    (φ : (A.map f).toFunctor.obj x ⟶ y) (ψ : (A.map g).toFunctor.obj y ⟶ z) :
    swapExtMap A ((⟨f, φ⟩ : extMk A x ⟶ extMk A y) ≫ (⟨g, ψ⟩ : extMk A y ⟶ extMk A z)) =
      swapExtMap A (⟨f, φ⟩ : extMk A x ⟶ extMk A y) ≫
        swapExtMap A (⟨g, ψ⟩ : extMk A y ⟶ extMk A z) := by
  obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
  obtain rfl : g = 𝟙 _ := discrete'_hom_ext _ _
  rfl

/-- `unswapExtMap` preserves composites. -/
theorem unswapExtMap_comp {x y z : A.obj pt₀} (f g : pt₀.{u} ⟶ pt₀)
    (φ : x ⟶ (A.map f).toFunctor.obj y) (ψ : y ⟶ (A.map g).toFunctor.obj z) :
    unswapExtMap A ((⟨f, φ⟩ : swapExtMk A x ⟶ swapExtMk A y) ≫
        (⟨g, ψ⟩ : swapExtMk A y ⟶ swapExtMk A z)) =
      unswapExtMap A (⟨f, φ⟩ : swapExtMk A x ⟶ swapExtMk A y) ≫
        unswapExtMap A (⟨g, ψ⟩ : swapExtMk A y ⟶ swapExtMk A z) := by
  obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
  obtain rfl : g = 𝟙 _ := discrete'_hom_ext _ _
  rfl

/-- The functor `ctx₀ ▹ A ⥤ ctx₀ ▹ swapTy A`, the identity on objects. -/
def swapExtFunctor : (ctx₀ ▹ A : Cat.{u, u}) ⥤ (ctx₀ ▹ swapTy A : Cat.{u, u}) where
  obj X := swapExtObj A X
  map F := swapExtMap A F
  map_id X := by
    obtain ⟨⟨⟩, x⟩ := X
    rfl
  map_comp := by
    rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ ⟨⟨⟩, z⟩ ⟨f, φ⟩ ⟨g, ψ⟩
    exact swapExtMap_comp A f g φ ψ

/-- The functor `ctx₀ ▹ swapTy A ⥤ ctx₀ ▹ A`, the identity on objects. -/
def unswapExtFunctor : (ctx₀ ▹ swapTy A : Cat.{u, u}) ⥤ (ctx₀ ▹ A : Cat.{u, u}) where
  obj X := unswapExtObj A X
  map F := unswapExtMap A F
  map_id X := by
    obtain ⟨⟨⟩, x⟩ := X
    rfl
  map_comp := by
    rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ ⟨⟨⟩, z⟩ ⟨f, φ⟩ ⟨g, ψ⟩
    exact unswapExtMap_comp A f g φ ψ

/-- **The context extensions by `A` and by `swapTy A` are isomorphic**, the identity on objects;
the inverse laws hold in the kernel, which reduces the transports `flipHom` and `unflipHom`. -/
def swapExtIso : (ctx₀ ▹ A : Cat.{u, u}) ≅ ctx₀ ▹ swapTy A where
  hom := (swapExtFunctor A).toCatHom
  inv := (unswapExtFunctor A).toCatHom
  hom_inv_id := by kernel_rfl'
  inv_hom_id := by kernel_rfl'

/-- The isomorphism of context extensions lies over `ctx₀`: the comprehensions agree. -/
theorem swapExtIso_hom_proj : (swapExtIso A).hom ≫ 𝐩 (swapTy A) = 𝐩 A := by
  kernel_rfl'

/-- **◇-Swap-Tm**: the terms of `A` in the empty context are those of `swapTy A`. -/
def swapTmEquiv : Tm(ctx₀, A) ≃ Tm(ctx₀, swapTy A) :=
  (Tm.secEquiv A).trans (Tm.equivOfIso (swapExtIso A) (swapExtIso_hom_proj A))

end Ext

/-! ## The fibres -/

section Fiber

variable {A B : ICatLax.{u, u}.Fiber ctx₀}

/-- The square of `α : A ⟶ B` at a morphism of `ctx₀` commutes on the nose, `A f` and `B f` being
identities. -/
theorem swapFiberMap_obj_eq (α : A ⟶ B) {a a' : ctx₀.{u}} (f : a ⟶ a')
    (y : (swapTy A).obj (op a')) :
    (α.app a).obj (((swapTy A).map f.op).toFunctor.obj y) =
      ((reindex (𝟭 _) (swapTy B)).map f.op).toFunctor.obj ((α.app a').obj y) := by
  cases a; cases a'
  obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
  rfl

/-- The square of `β : swapTy A ⟶ swapTy B` at a morphism of `ctx₀` commutes on the nose. -/
theorem unswapFiberMap_obj_eq (β : swapTy A ⟶ swapTy B) {a a' : ctx₀.{u}} (f : a ⟶ a')
    (x : A.obj a) :
    ((𝟭 _ ⋙ B).map f).toFunctor.obj ((β.app a).obj x) =
      (β.app a').obj ((A.map f).toFunctor.obj x) := by
  cases a; cases a'
  obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
  rfl

/-- A lax transformation `α : A ⟶ B` over `ctx₀` as one `swapTy A ⟶ swapTy B`: the same
components, and the identity 2-cells. -/
def swapFiberMap (α : A ⟶ B) : swapTy A ⟶ swapTy B where
  app a := α.app a
  naturality f y := eqToHom (swapFiberMap_obj_eq α f y)
  naturality_naturality {a a'} f x y φ := by
    cases a; cases a'
    obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
    rfl
  naturality_id _ := eqToHom_refl _ _
  naturality_comp {a a' a''} f g y := by
    cases a; cases a'; cases a''
    obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
    obtain rfl : g = 𝟙 _ := discrete'_hom_ext _ _
    rfl

/-- A lax transformation `β : swapTy A ⟶ swapTy B` as one `A ⟶ B`: the same components, and the
identity 2-cells. -/
def unswapFiberMap (β : swapTy A ⟶ swapTy B) : A ⟶ B where
  app a := β.app a
  naturality f x := eqToHom (unswapFiberMap_obj_eq β f x)
  naturality_naturality {a a'} f x y φ := by
    cases a; cases a'
    obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
    rfl
  naturality_id _ := eqToHom_refl _ _
  naturality_comp {a a' a''} f g y := by
    cases a; cases a'; cases a''
    obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
    obtain rfl : g = 𝟙 _ := discrete'_hom_ext _ _
    rfl

end Fiber

/-- **◇-Swap on the fibres**: the fibre of the category model over the empty context to that of
the contravariant model, `swapTy` on objects, keeping the components of lax transformations. -/
def swapFiber : ICatLax.{u, u}.Fiber ctx₀ ⥤ ICatOpLax.{u, u}.Fiber ctx₀ where
  obj A := swapTy A
  map α := swapFiberMap α
  map_id _ := Fibration.Straightening.LaxTrans.ext' (fun _ _ => rfl) (fun _ _ _ _ => HEq.rfl) (by
    intro a a' f y
    cases a; cases a'
    obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
    rfl)
  map_comp _ _ := Fibration.Straightening.LaxTrans.ext' (fun _ _ => rfl)
    (fun _ _ _ _ => HEq.rfl) (by
      intro a a' f y
      cases a; cases a'
      obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
      rfl)

/-- `swapFiber` is `swapTyEquiv` on objects, so it is bijective on objects. -/
theorem swapFiber_obj (A : ICatLax.{u, u}.Fiber ctx₀) : swapFiber.obj A = swapTyEquiv A :=
  rfl

/-- **`swapFiber` is fully faithful**, with `unswapFiberMap` as inverse on morphisms: with
`swapTyEquiv`, it is an isomorphism of categories. -/
def swapFiberFullyFaithful : swapFiber.{u}.FullyFaithful where
  preimage β := unswapFiberMap β
  map_preimage _ := Fibration.Straightening.LaxTrans.ext' (fun _ _ => rfl)
    (fun _ _ _ _ => HEq.rfl) (by
      intro a a' f y
      cases a; cases a'
      obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
      rfl)
  preimage_map _ := Opfibration.Straightening.LaxTrans.ext' (fun _ _ => rfl)
    (fun _ _ _ _ => HEq.rfl) (by
      intro a a' f y
      cases a; cases a'
      obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
      rfl)

/-- The naturality square of `swapExtIso` at a morphism `(f, φ)` of `ctx₀ ▹ A`. -/
theorem swapExtIso_naturality_map {A B : ICatLax.{u, u}.Fiber ctx₀} (α : A ⟶ B)
    {x y : A.obj pt₀} (f : pt₀.{u} ⟶ pt₀) (φ : (A.map f).toFunctor.obj x ⟶ y) :
    (ICatLax.extMap α ≫ (swapExtIso B).hom).toFunctor.map (⟨f, φ⟩ : extMk A x ⟶ extMk A y) =
      ((swapExtIso A).hom ≫ ICatOpLax.extMap (swapFiber.map α)).toFunctor.map
        (⟨f, φ⟩ : extMk A x ⟶ extMk A y) := by
  obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
  rfl

/-- **The comprehensions agree on the fibres over the empty context**: `swapExtIso` is natural in
the morphisms of the fibre. -/
theorem swapExtIso_naturality {A B : ICatLax.{u, u}.Fiber ctx₀} (α : A ⟶ B) :
    ICatLax.extMap α ≫ (swapExtIso B).hom =
      (swapExtIso A).hom ≫ ICatOpLax.extMap (swapFiber.map α) := by
  refine Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) ?_)
  rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ ⟨f, φ⟩
  kernel_exact swapExtIso_naturality_map α f φ

end ComprehensionCategory.OverCat
