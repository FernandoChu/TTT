import ComprehensionCategory.Model.OverCat.Cat.Basic
import ComprehensionCategory.Model.OverCat.CatOp.Basic
import ComprehensionCategory.Term
import CategoryTheory.Discrete
import ComprehensionCategory.Model.OverCat.Discrete.OpFunctor
import Tactic.KernelTactic

/-!
# ◇-Swap: the types in the empty context

The empty context `ctx₀` is the category `discrete' PUnit` with one object, terminal in `Cat`
(`isTerminalDiscrete'PUnit`). It is its own opposite, `Op' ctx₀ = ctx₀`, by `propext`, as every
`discrete' S` is (`op'_ctx₀`): its morphisms `x ⟶ y` and `y ⟶ x` are the proofs of `x = y` and of
`y = x`. The contravariant types of the empty context, the functors `Op' ctx₀ ⥤ Cat`, are therefore
the covariant ones, the functors `ctx₀ ⥤ Cat`: the two types are equal (`ty_ctx₀_eq`). This is
◇-Swap-Ty. The equality does not compute, so it is also given by functions with the same values
(`swapTy`, inverse to `unswapTy`, `swapTyEquiv`), and `swapTy` is the identity across it
(`swapTy_heq`).

The comprehensions agree on these types, and so do the terms:

* The unstraightenings `∫⁻ (swapTy A)` and `∫ A` are equal (`unstraighten_swapTy`): both have the
  objects of `A ⟨⟩` over `⟨⟩`, and the morphisms of `A ⟨⟩` over the only morphism of `ctx₀`, which
  the covariant model writes `A f x ⟶ y` and the contravariant one `x ⟶ A f y`, `A f` being the
  identity. So the comprehensions are equal, `CatOpModel.compr.obj (swapTy A) =
  CatModel.compr.obj A` (`compr_swapTy`).
* The context extensions are also isomorphic over `ctx₀` by a computing isomorphism, the identity
  on objects (`swapExtIso`, `swapExtIso_hom_proj`), so the terms are the same (`swapTmEquiv`): this
  is ◇-Swap-Tm.
* The fibres are isomorphic: `swapFiber : ICatLax.Fiber ctx₀ ⥤ ICatOpLax.Fiber ctx₀` is `swapTy` on
  objects, and sends a lax transformation to the oplax one with the same components, its 2-cells, at
  the identity of `ctx₀`, being identities. It is bijective on objects and fully faithful
  (`swapFiberFullyFaithful`), and `swapExtIso` is natural in its morphisms
  (`swapExtIso_naturality`). The fibres are not equal: the morphisms of the category model are lax
  transformations (`LaxTrans`), and those of the contravariant model
  oplax ones (`OplaxTrans`), different structures.

None of these equalities hold by `rfl`: `A.map f` is the identity for every morphism `f` of `ctx₀`,
which is `𝟙 ⟨⟩` by eta, but the rule `Functor.map_id` only rewrites `A.map (𝟙 ⟨⟩)`, and the rules
rewrite `A.map (𝟙 ⟨⟩)` before the elaborator can compare it with `A.map f`. So the proofs and
definitions take the objects of `ctx₀` apart and rewrite `f` to `𝟙 ⟨⟩`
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

/-- **The empty context is its own opposite**, by `propext`: its morphisms `x ⟶ y` and `y ⟶ x` are
the proofs of `x = y` and of `y = x`. -/
theorem op'_ctx₀ : Op' ctx₀.{u} = ctx₀ :=
  congrArg (@Cat.of PUnit) (DiscreteModel.opCategory'_discreteCategory' PUnit)

/-- **The contravariant types in the empty context are the covariant ones**: an equality of types,
from `op'_ctx₀`. -/
theorem ty_ctx₀_eq : ICatOpLax.{u, u, u, u}.Ty ctx₀ = ICatLax.{u, u, u, u}.Ty ctx₀ :=
  congrArg (fun C : Cat.{u, u} => C ⥤ Cat.{u, u}) op'_ctx₀

/-- **◇-Swap on types**: a type of the category model in the empty context, `A : ctx₀ ⥤ Cat`, as
a type of the contravariant one, with the same values, and the transport along the unique morphism
of `ctx₀`. -/
def swapTy (A : ICatLax.{u, u}.Ty ctx₀) : ICatOpLax.{u, u}.Ty ctx₀ :=
  Functor.mkOp A.obj (fun {a a'} _ => A.map (⟨⟨Subsingleton.elim (α := PUnit) a' a⟩⟩ : a' ⟶ a))
    (fun a => (congrArg A.map (discrete'_hom_ext _ _)).trans (A.map_id a))
    (fun _ _ => (congrArg A.map (discrete'_hom_ext _ _)).trans (A.map_comp _ _))

/-- A type of the contravariant model in the empty context as a type of the category model, with
the same values, and the transport along the unique morphism of `ctx₀`. -/
def unswapTy (B : ICatOpLax.{u, u}.Ty ctx₀) : ICatLax.{u, u}.Ty ctx₀ where
  obj x := B.obj x
  map {a a'} _ := B.mapOp (⟨⟨Subsingleton.elim (α := PUnit) a' a⟩⟩ : a' ⟶ a)
  map_id a := (congrArg B.mapOp (discrete'_hom_ext _ _)).trans (B.mapOp_id a)
  map_comp _ _ := (congrArg B.mapOp (discrete'_hom_ext _ _)).trans (B.mapOp_comp _ _)

/-- Two functors into `Cat`, out of `ctx₀` and out of a category equal to it, are heterogeneously
equal if they are constant at the same category with identity transports. -/
theorem heq_of_const {C : Cat.{u, u}} (h : C = ctx₀.{u}) {K : Cat.{u, u}} (F : C ⥤ Cat.{u, u})
    (G : ctx₀.{u} ⥤ Cat.{u, u}) (hF : ∀ x, F.obj x = K) (hG : ∀ x, G.obj x = K)
    (hFm : ∀ {x y : C} (f : x ⟶ y), F.map f ≍ 𝟙 K)
    (hGm : ∀ {x y : ctx₀.{u}} (f : x ⟶ y), G.map f ≍ 𝟙 K) :
    F ≍ G := by
  subst h
  exact heq_of_eq (CategoryTheory.Functor.hext (fun x => (hF x).trans (hG x).symm)
    fun _ _ f => (hFm f).trans (hGm f).symm)

/-- The transports of a type in the empty context are identities. -/
theorem map_ctx₀_heq (A : ICatLax.{u, u}.Ty ctx₀.{u}) {x y : ctx₀.{u}} (f : x ⟶ y) :
    A.map f ≍ 𝟙 (A.obj pt₀) := by
  cases x; cases y
  exact heq_of_eq ((congrArg A.map (discrete'_hom_ext _ _)).trans (A.map_id _))

/-- **◇-Swap on types is the identity**: across the equality of types `ty_ctx₀_eq`, `swapTy A` is
`A`. -/
theorem swapTy_heq (A : ICatLax.{u, u}.Ty ctx₀.{u}) : swapTy A ≍ A :=
  heq_of_const op'_ctx₀ (swapTy A) A (K := A.obj pt₀) (fun _ => rfl) (fun _ => rfl)
    (fun {x y} _ => by cases x; cases y; exact map_ctx₀_heq A _) (map_ctx₀_heq A)

/-- `unswapTy` is a left inverse of `swapTy`. -/
theorem unswapTy_swapTy (A : ICatLax.{u, u}.Ty ctx₀) : unswapTy (swapTy A) = A := by
  refine CategoryTheory.Functor.ext (F := unswapTy (swapTy A)) (G := A) (fun _ => rfl) ?_
  rintro ⟨⟩ ⟨⟩ f
  obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
  rfl

/-- `unswapTy` is a right inverse of `swapTy`. -/
theorem swapTy_unswapTy (B : ICatOpLax.{u, u}.Ty ctx₀) : swapTy (unswapTy B) = B := by
  refine CategoryTheory.Functor.ext (F := swapTy (unswapTy B)) (G := B) (fun _ => rfl) ?_
  rintro ⟨⟩ ⟨⟩ f
  obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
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

/-! ## The comprehensions -/

section Compr

variable (A : ICatLax.{u, u}.Ty ctx₀)

/-- The morphisms of the unstraightenings of `swapTy A` and of `A` are the same: over the identity,
the only morphism of `ctx₀`, both are the morphisms of `A ⟨⟩`. -/
theorem unstraighten_swapTy_hom : @(∫⁻ (swapTy A)).Hom = @(∫ A).Hom := by
  funext a a' f x y
  cases a; cases a'
  obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
  rfl

/-- **The unstraightenings of `swapTy A` and of `A` are equal**: they have the same objects and
morphisms (`unstraighten_swapTy_hom`), and the same identities and composites, which over the
identity of `ctx₀` are those of `A ⟨⟩`. -/
theorem unstraighten_swapTy : ∫⁻ (swapTy A) = ∫ A := by
  refine Displayed.ext_heq rfl (heq_of_eq (unstraighten_swapTy_hom A)) ?_ ?_
  · refine Function.hfunext rfl fun a a' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun x x' h => ?_
    obtain rfl := eq_of_heq h
    cases a
    exact HEq.rfl
  · refine Function.hfunext rfl fun a a' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun b b' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun c c' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun f f' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun g g' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun x x' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun y y' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun z z' h => ?_
    obtain rfl := eq_of_heq h
    cases a; cases b; cases c
    obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
    obtain rfl : g = 𝟙 _ := discrete'_hom_ext _ _
    refine Function.hfunext rfl fun φ φ' h => ?_
    obtain rfl := eq_of_heq h
    refine Function.hfunext rfl fun ψ ψ' h => ?_
    obtain rfl := eq_of_heq h
    exact HEq.rfl

/-- **The comprehensions agree on the types in the empty context**: the comprehension of the
contravariant model at `swapTy A` is that of the category model at `A`, both the projection of the
total category of the same displayed category (`unstraighten_swapTy`). -/
theorem compr_swapTy : CatOpModel.compr.obj (swapTy A) = CatModel.compr.obj A :=
  congrArg DisplayedCat.total.obj (unstraighten_swapTy A)

/-- **`χ_+` and `χ_-` agree on the types in the empty context**: across the equality of types
`ty_ctx₀_eq`, the comprehension of the contravariant model at `A` is that of the category model,
since `A` is `swapTy A` there (`swapTy_heq`). -/
theorem compr_cast_ty_ctx₀ :
    CatOpModel.compr.obj (cast ty_ctx₀_eq.symm A) = CatModel.compr.obj A :=
  (congrArg CatOpModel.compr.obj
    (eq_of_heq ((cast_heq _ A).trans (swapTy_heq A).symm))).trans (compr_swapTy A)

end Compr

/-! ## The fibres -/

section Fiber

variable {A B : ICatLax.{u, u}.Fiber ctx₀}

/-- The square of `α : A ⟶ B` at a morphism of `ctx₀` commutes on the nose, `A f` and `B f` being
identities. -/
theorem swapFiberMap_obj_eq (α : A ⟶ B) {a a' : ctx₀.{u}} (f : a ⟶ a')
    (y : (swapTy A).obj a') :
    (α.app a).obj (((swapTy A).map f).toFunctor.obj y) =
      ((ICatOpLax.reindex (𝟭 _) (swapTy B)).map f).toFunctor.obj ((α.app a').obj y) := by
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

/-- A lax transformation `α : A ⟶ B` over `ctx₀` as an oplax one `swapTy A ⟶ swapTy B`: the same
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

/-- An oplax transformation `β : swapTy A ⟶ swapTy B` as a lax one `A ⟶ B`: the same components, and
the identity 2-cells. -/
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
  map_id _ := OplaxTrans.ext' (fun _ _ => rfl) (fun _ _ _ _ => HEq.rfl) (by
    intro a a' f y
    cases a; cases a'
    obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
    rfl)
  map_comp _ _ := OplaxTrans.ext' (fun _ _ => rfl)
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
  map_preimage _ := OplaxTrans.ext' (fun _ _ => rfl)
    (fun _ _ _ _ => HEq.rfl) (by
      intro a a' f y
      cases a; cases a'
      obtain rfl : f = 𝟙 _ := discrete'_hom_ext _ _
      rfl)
  preimage_map _ := LaxTrans.ext' (fun _ _ => rfl)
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
