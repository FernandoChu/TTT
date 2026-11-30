import ComprehensionCategory.Model.OverCat.Applications.Yoneda
import ComprehensionCategory.Model.OverCat.Applications.NatPi

/-!
# The Yoneda corollary

The paper's Yoneda corollary: for a category `A`, a copresheaf `F : A → Set` and an object
`a₀ ∈ A`, the natural transformations `hom_A(a₀, -) ⟶ F` are the elements of `F a₀`
(`yonedaCorollary`). Here `A : Cat.{v, v}` is small, so that its Hom-functor
`coyoneda.obj (op a₀) : A ⥤ Type v` and the copresheaf `F : A ⥤ Type v` have the level `v` of the
types of the universes, as the natural transformations as terms in an extended context require
(`natPiEquiv`, `Applications/NatPi`). As a type in the empty context, `A` is the constant type at
the category `AsSmall A` of level `v + 1` (`smallTy A`).

As in the paper, the bijection is the chain, in the empty context `⋄` (`emptyCtx`, the category
with one object), which `yonedaCorollary` follows step by step as a `calc`:

```
  Nat(hom_A(a₀, -), F) ≅ Nat(⟦λb. Hom_A(a₀, b)⟧, ⟦F⟧)       (natTransEquiv)
                       ≅ Tm(b : A ▹ f : Hom_A(a₀, b), F b)   (natPiEquiv, homFromTmEquiv)
                       ≅ Tm(b : A ▹ᵈ f : Homₐ(ā₀, b), F b)   (homElimCtxIsoCosliceCtx)
                       ≅ Tm(⋄, F a₀)                         (yonedaEquiv)
                       ≅ F a₀                                (emptyCtxTmEquiv, appAtValueEquiv)
```

* As in the paper, the copresheaves `hom(a₀, -)` and `F` are also terms `λb. Hom_A(a₀, b)` and
  `F` of `A → U_s` in the empty context (`copresheafTm`), the abstractions of their codes, and
  `a₀ : A` the constant term at `a₀` (`ptTm a₀`). Decoding the application of such a term gives
  back the copresheaf, as a functor into discrete categories over `⋄ ▹ b : A`
  (`appDisc_copresheafTm`), only propositionally, through `piApp_piLam`. For `hom(a₀, -)`, this
  is `Hom_A(a₀, b)` (`homFrom a₀`), the discrete categories on the morphisms `a₀ ⟶ b`, which
  interpret the Hom-type. It is defined from `hom(a₀, -)` rather than as the Hom-type `homAt` of
  the library: `A` is small, but as a type of the category model it is its lift to level `v + 1`
  (`smallTy A`, the `AsSmall` category), whose hom-sets are lifted too, so its Hom-type is a
  discrete type of level `v + 1`, outside `U_s`. These equalities are used at both ends of the
  chain.
* The natural transformations `hom(a₀, -) ⟶ F` of `Type`-valued functors are those of the functors
  into discrete categories (`typeToCat`, which is fully faithful) on `⋄ ▹ b : A`, which is
  equivalent to `A` (`ctxEquiv`), decoded from the two terms. These are the natural
  transformations of `natPiEquiv`, for the terms `λb. Hom_A(a₀, b)` and `F`, whose context
  `b : A ▹ f : (λb. Hom_A(a₀, b)) b` is `b : A ▹ f : Hom_A(a₀, b)` across the first equality
  (`homFromTmEquiv`).
* The third bijection is along an isomorphism of the two contexts (`homElimCtxIsoCosliceCtx`),
  over `⋄ ▹ b : A`, so that the terms of `F b` correspond (`Tm.pullIsoEquiv`). As the paper notes,
  the context `b : A ▹ f : Hom_A(a₀, b)` of `natPiEquiv`, an extension of the category model, is
  the coslice category `a₀/A`, and so is the context `b : A ▹ᵈ f : Homₐ(ā₀, b)` of
  Hom-elimination, an extension of the displayed model, by the proof of Hom-Elim. The isomorphism
  is the composite of these two, through the category `a₀/A` of `Shared/HomElim` (`Coslice`),
  whose objects are the morphisms `f : a₀ ⟶ b`, and whose morphisms over `β` are proofs of
  `f ≫ β = f'`: `cosliceCtxIso`, with `f` an object of the discrete category `Hom_A(a₀, b)`, and
  `homElimCtxIso`, with `f` an object of the twisted Hom-type. The functors only change the forms
  of `f` and of the equations.
* The terms of a type in the empty context are the objects of its value (`emptyCtxTmEquiv`), since
  the only morphism of `⋄` is the identity. The value of the term `F a₀` is the `AsSmall` category
  of the discrete category on the set `F a₀` (`appAtValueEquiv`).

`Hom_A(a₀, b)` uses `a₀` as a term of `Aᵒᵖ`, which a term of `A` is only in the empty context, where
it is constant: in a context `Γ`, `b ↦ Hom(a₀ γ, b)` is contravariant in `γ`. So the corollary is
in the empty context, as in the paper.

The lemma before the corollary (`yonedaEquiv`), and so the corollary, use the axiom
`emptyUnique` of uniqueness of empty types. Through `Applications/Yoneda`, this file sees the
op-Disc rules of `Shared/OpDisc`, which do not apply to its types.
-/

universe u v

namespace ComprehensionCategory.OverCat

open CategoryTheory Opposite Displayed Displayed.Opfibration.Straightening Displayed.Discrete
  Displayed.Discrete.Straightening CatModel DiscreteModel

open scoped Displayed

/-! ## Terms along an isomorphism of contexts -/

/-- **Substitution along an isomorphism of contexts is a bijection of terms.** The type `T'` is
the substitution of `T`, by `h`, which can be checked separately. -/
def Tm.pullIsoEquiv {X Y : Cat.{u, u}} (e : Y ≅ X) (T : ICatLax.{u, u}.Ty X)
    (T' : ICatLax.{u, u}.Ty Y) (h : T⦃e.hom⦄ = T') : Tm(X, T) ≃ Tm(Y, T') where
  toFun t := (t⦃e.hom⦄).castTy h
  invFun s := (s⦃e.inv⦄).castTy ((congrArg (fun T'' => T''⦃e.inv⦄) h.symm).trans
    (congrArg (fun σ => T⦃σ⦄) e.inv_hom_id))
  left_inv t := by
    refine eq_of_heq ((Tm.castTy_heq _ _).trans ((Tm.pull_hcongr e.inv h.symm
      (Tm.castTy_heq h _)).trans ?_))
    rw [← Tm.pull_comp]
    exact (congr_arg_heq (fun σ => t⦃σ⦄) e.inv_hom_id).trans (heq_of_eq (Tm.pull_id t))
  right_inv s := by
    subst h
    have h' : T⦃e.hom⦄⦃e.inv⦄ = T := congrArg (fun σ => T⦃σ⦄) e.inv_hom_id
    refine eq_of_heq ((Tm.castTy_heq _ _).trans
      ((Tm.pull_hcongr e.hom h'.symm (Tm.castTy_heq _ s⦃e.inv⦄)).trans ?_))
    rw [← Tm.pull_comp]
    exact (congr_arg_heq (fun σ => s⦃σ⦄) e.hom_inv_id).trans (heq_of_eq (Tm.pull_id s))

/-! ## The empty context -/

/-- The transports of a type in the empty context are identities: the only morphism of `⋄` is the
identity, and the rule `Functor.map_id` applies to it. -/
theorem emptyCtx_map_obj (X : ICatLax.{v + 1, v + 1}.Ty emptyCtx) {γ γ' : emptyCtx.{v}}
    (f : γ ⟶ γ') (x : X.obj star) : (X.map f).toFunctor.obj x = x := by
  obtain rfl : f = 𝟙 star := discrete'_hom_ext _ _
  rfl

/-- The term of a type in the empty context with value `x`. -/
def emptyCtxTm {X : ICatLax.{v + 1, v + 1}.Ty emptyCtx} (x : X.obj star) : Tm(emptyCtx, X) :=
  tmMk (fun _ => x) (fun f => eqToHom (emptyCtx_map_obj X f x)) (fun _ => eqToHom_refl _ _)
    fun f g => by
      obtain rfl : f = 𝟙 star := discrete'_hom_ext _ _
      obtain rfl : g = 𝟙 star := discrete'_hom_ext _ _
      kernel_rfl'

/-- **The terms of a type in the empty context are the objects of its value**: a term is the term
of its value, since its morphism over the identity of `⋄` is an identity, by the rule
`Functor.map_id`. -/
def emptyCtxTmEquiv (X : ICatLax.{v + 1, v + 1}.Ty emptyCtx) : Tm(emptyCtx, X) ≃ X.obj star where
  toFun t := (t.sec.toFunctor.obj star).2
  invFun := emptyCtxTm
  left_inv t := Tm.ext (Cat.Hom.ext (Functor.hext (fun _ => by kernel_rfl') fun _ _ f => by
    obtain rfl : f = 𝟙 star := discrete'_hom_ext _ _
    kernel_rfl'))
  right_inv _ := rfl

/-! ## The coslice category, twice

The small category `A` is a type in the empty context, the constant type at `AsSmall A`
(`smallTy A`), and its object `a₀` a term of it, the constant term (`ptTm a₀`).
The context `⋄ ▹ b : A ▹ f : Hom_A(a₀, b)` of the category model (`cosliceCtx a₀`), the extension by
the discrete categories `Hom_A(a₀, b)` (`homFrom a₀`), is the coslice `a₀/A` (`cosliceCat A a₀`,
the category `Coslice` of `Shared/HomElim`), by inverse functors that are identities up to the
`ULift`s and `Discrete`s of the objects, and the forms of the equations `f ≫ β = f'`. So is the
context of Hom-elimination `homElimCtx (ptTm a₀)` (`homElimCtxIso`), and the two contexts are
isomorphic through it (`homElimCtxIsoCosliceCtx`). -/

variable {A : Cat.{v, v}}

variable (A) in
/-- A small category `A`, as a category of level `v + 1`. -/
abbrev smallTy : Cat.{v + 1, v + 1} :=
  Cat.asSmallFunctor.{v + 1}.obj A

/-- An object of `A`, as an object of `AsSmall A`. -/
abbrev upObj (k : A) : smallTy A :=
  ⟨k⟩

variable (A) in
/-- The context `⋄ ▹ b : A`. -/
abbrev ctxA : Cat.{v + 1, v + 1} :=
  emptyCtx ▹ CatModel.constTy emptyCtx (smallTy A)

/-- **The object `a₀`, as a term of `A` in the empty context**: the constant term. -/
abbrev ptTm (a₀ : A) : Tm(emptyCtx, CatModel.constTy emptyCtx (smallTy A)) :=
  Tm.ofConst ((Functor.const emptyCtx).obj (upObj a₀))

variable (A) in
/-- The projection `(⋆, b) ↦ b` of `⋄ ▹ b : A`. -/
def ctxProj : ctxA A ⥤ smallTy A where
  obj p := p.2
  map F := F.fiber
  map_id _ := rfl
  map_comp _ _ := rfl

variable (a₀ : A)

/-- **`Hom_A(a₀, b)`**, in context `⋄ ▹ b : A`: the discrete categories of the morphisms
`a₀ ⟶ b` of `A`. -/
abbrev homFrom : ctxA A ⥤ Cat.{v, v} :=
  ctxProj A ⋙ AsSmall.down ⋙ coyoneda.obj (op a₀) ⋙ typeToCat

/-- **The context `⋄ ▹ b : A ▹ f : Hom_A(a₀, b)`** of the category model. -/
abbrev cosliceCtx : Cat.{v + 1, v + 1} :=
  ctxA A ▹ CatModel.lift (homFrom a₀)

variable (A) in
/-- **The coslice `a₀/A`** of the paper, for `A` the constant type at `AsSmall A` and the constant
term `a₀` (`Shared/HomElim`): its objects are the tuples `(⋆, b, f : a₀ ⟶ b)`, and its morphisms
the tuples `(𝟙, β)` with `f ≫ β = f'`. -/
abbrev cosliceCat : Type (v + 1) :=
  Coslice (CatModel.constTy emptyCtx (smallTy A)) (ptTm a₀)

/-- The functor from `⋄ ▹ b : A ▹ f : Hom_A(a₀, b)` to the coslice `a₀/A`: `f`, an object of the
discrete category `Hom_A(a₀, b)`, as an arrow of `AsSmall A`, and the equation `f ≫ β = f'` of a
morphism over `β` as the square of `a₀/A`. -/
def cosliceCtxTo : cosliceCtx a₀ ⥤ cosliceCat A a₀ where
  obj p := ⟨p.1.1, p.1.2, (⟨(ULift.down p.2).as⟩ : upObj a₀ ⟶ p.1.2)⟩
  map F := ⟨F.base.base, F.base.fiber, by
    kernel_exact congrArg ULift.up.{v + 1} F.fiber.down.eq⟩
  map_id _ := by kernel_rfl'
  map_comp _ _ := by kernel_rfl'

/-- The functor from the coslice `a₀/A` to `⋄ ▹ b : A ▹ f : Hom_A(a₀, b)`. -/
def cosliceCtxFrom : cosliceCat A a₀ ⥤ cosliceCtx a₀ where
  obj q := ⟨⟨q.γ, q.b⟩, ⟨⟨(q.f : upObj a₀ ⟶ q.b).down⟩⟩⟩
  map k := ⟨⟨k.base, k.fiber⟩, ⟨⟨by kernel_exact congrArg ULift.down k.w⟩⟩⟩
  map_id _ := by kernel_rfl'
  map_comp _ _ := by kernel_rfl'

/-- **The context `⋄ ▹ b : A ▹ f : Hom_A(a₀, b)` is the coslice `a₀/A`**, "readily checked" in the
paper: the functors only change the forms of `f` and of the equations `f ≫ β = f'`, and are
inverse to each other in the kernel. -/
def cosliceCtxIso : cosliceCtx a₀ ≅ Cat.of (cosliceCat A a₀) where
  hom := (cosliceCtxTo a₀).toCatHom
  inv := (cosliceCtxFrom a₀).toCatHom
  hom_inv_id := by kernel_rfl'
  inv_hom_id := by kernel_rfl'

/-- The isomorphism is over `⋄ ▹ b : A`. -/
theorem cosliceCtxIso_hom_cosliceCod :
    (cosliceCtxIso a₀).hom ≫ cosliceCod (ptTm a₀) = 𝐩 (CatModel.lift (homFrom a₀)) := by
  kernel_rfl'

/-- **The context `b : A ▹ᵈ f : Homₐ(ā₀, b)` of Hom-elimination is `b : A ▹ f : Hom_A(a₀, b)`**:
both are the coslice `a₀/A`, the first by the proof of Hom-Elim (`homElimCtxIso`), the second by
`cosliceCtxIso`. -/
def homElimCtxIsoCosliceCtx : homElimCtx (ptTm a₀) ≅ cosliceCtx a₀ :=
  homElimCtxIso (ptTm a₀) ≪≫ (cosliceCtxIso a₀).symm

/-! ## The corollary for a copresheaf `F : A ⥤ Type v` -/

variable (F : A ⥤ Type v)

/-- The copresheaf `F` on `⋄ ▹ b : A`, as a functor into discrete categories. -/
def copresheafDisc : IDiscOb.{v, v} (ctxA A) where
  toFunctor := ctxProj A ⋙ AsSmall.down ⋙ F ⋙ typeToCat
  isDiscrete _ := Discrete.isDiscrete _

/-- **The copresheaf `F` as a term `F : A → U_s` in the empty context**: the abstraction of its
code. -/
def copresheafTm : Tm(emptyCtx, copresheafTy emptyCtx (smallTy A)) :=
  piLam (codeDisc (copresheafDisc F))

/-- Decoding the application of the term `F` gives back the copresheaf `F`, by `piApp_piLam`. -/
theorem appDisc_copresheafTm : appDisc (copresheafTm F) = copresheafDisc F :=
  (congrArg ElDisc (piApp_piLam _)).trans (ElDisc_codeDisc _)

variable (A) in
/-- The functor `a ↦ (⋆, a)` from `A` to `⋄ ▹ b : A`. -/
def ctxIncl : A ⥤ ctxA A where
  obj k := ⟨star, upObj k⟩
  map g := ⟨𝟙 star, ⟨g⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (A) in
/-- **`⋄ ▹ b : A` is equivalent to `A`**, by `a ↦ (⋆, a)` and the projection, whose composites are
the identities by `rfl`. -/
def ctxEquiv : A ≌ ctxA A :=
  CategoryTheory.Equivalence.mk (ctxIncl A) (ctxProj A ⋙ AsSmall.down)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl)

/-- `typeToCat` is fully faithful: a functor between discrete categories is its function on
objects. Given as data, rather than through Mathlib's `Full` instance, so that it computes. -/
def typeToCatFullyFaithful : typeToCat.{v}.FullyFaithful where
  preimage G := ↾fun x => (G.toFunctor.obj ⟨x⟩).as
  map_preimage _ :=
    Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Discrete.hom_eq)
  preimage_map _ := rfl

/-- **The natural transformations `hom(a₀, -) ⟶ F` are those of `⟦λb. Hom_A(a₀, b)⟧ ⟶ ⟦F⟧`**,
of the functors into discrete categories on `⋄ ▹ b : A` decoded from the terms
`λb. Hom_A(a₀, b)` and `F` of `A → U_s`: `typeToCat` is fully faithful, `⋄ ▹ b : A` is equivalent
to `A`, and decoding gives back the copresheaves (`appDisc_copresheafTm`). -/
def natTransEquiv :
    (coyoneda.obj (op a₀) ⟶ F) ≃ ((appDisc (copresheafTm (coyoneda.obj (op a₀)))).toFunctor ⟶
      (appDisc (copresheafTm F)).toFunctor) :=
  ((typeToCatFullyFaithful.whiskeringRight A).homEquiv.trans
    (ctxEquiv A).congrLeft.fullyFaithfulFunctor.homEquiv).trans
    (Equiv.cast (congrArg₂ (fun G H : IDiscOb.{v, v} (ctxA A) => G.toFunctor ⟶ H.toFunctor)
      (appDisc_copresheafTm (coyoneda.obj (op a₀))).symm (appDisc_copresheafTm F).symm))

/-- **The context `b : A ▹ f : Hom_A(a₀, b)`**, extended by the application of the term
`λb. Hom_A(a₀, b)`, is extended by `Hom_A(a₀, b)` (`homFrom a₀`), across the equality of the
decoded application with the copresheaf (`appDisc_copresheafTm`): the terms of `F b` correspond.
The equality of the types of terms is checked in the kernel, where the application `app` is the
lift of its decoding by `rfl`. -/
def homFromTmEquiv :
    Tm(ctxA A ▹ app (copresheafTm (coyoneda.obj (op a₀))),
        (app (copresheafTm F))⦃𝐩 (app (copresheafTm (coyoneda.obj (op a₀))))⦄) ≃
      Tm(cosliceCtx a₀,
        (CatModel.lift (appDisc (copresheafTm F)).toFunctor)⦃𝐩 (CatModel.lift (homFrom a₀))⦄) :=
  Equiv.cast (by
    kernel_exact congrArg (fun H : IDiscOb.{v, v} (ctxA A) =>
      Tm(ctxA A ▹ CatModel.lift H.toFunctor,
        (CatModel.lift (appDisc (copresheafTm F)).toFunctor)⦃𝐩 (CatModel.lift H.toFunctor)⦄))
      (appDisc_copresheafTm (coyoneda.obj (op a₀))))

/-- **The value of the term `F a₀` is the set `F a₀`**: the objects of `AsSmall (F a₀)`,
discrete. -/
def appAtValueEquiv : ((appAt (copresheafTm F) (ptTm a₀)).obj star : Type (v + 1)) ≃ F.obj a₀ :=
  Equiv.ulift.trans ((Equiv.cast (congrArg
    (fun G : IDiscOb.{v, v} (ctxA A) => (G.toFunctor.obj ⟨star, upObj a₀⟩ : Type v))
    (appDisc_copresheafTm F))).trans discreteEquiv)

/-- **Weak Yoneda**: for a category `A`, a copresheaf `F : A → Set` and an object `a₀ ∈ A`, a
bijection between the natural transformations `hom_A(a₀, -) → F` and the elements of `F a₀`; here
for a small category `A` and `F : A ⥤ Type v`. As in the paper, for the copresheaves as terms `λb.
Hom_A(a₀, b)` and `F` of `A → U_s` and the term `a₀ : A`, by `natPiEquiv` for these terms, and the
lemma before the corollary, in the empty context. -/
def yonedaCorollary : (coyoneda.obj (op a₀) ⟶ F) ≃ F.obj a₀ :=
  calc (coyoneda.obj (op a₀) ⟶ F)
      -- `≅ Nat(⟦λb. Hom_A(a₀, b)⟧, ⟦F⟧)`
      ≃ ((appDisc (copresheafTm (coyoneda.obj (op a₀)))).toFunctor ⟶
          (appDisc (copresheafTm F)).toFunctor) := natTransEquiv a₀ F
    -- `≅ Tm(b : A ▹ f : Hom_A(a₀, b), F b)`, by `natPiEquiv`
    _ ≃ Tm(cosliceCtx a₀,
          (CatModel.lift (appDisc (copresheafTm F)).toFunctor)⦃𝐩 (CatModel.lift (homFrom a₀))⦄) :=
        (natPiEquiv (copresheafTm (coyoneda.obj (op a₀))) (copresheafTm F)).symm.trans
          (homFromTmEquiv a₀ F)
    -- `≅ Tm(b : A ▹ᵈ f : Homₐ(ā₀, b), F b)`: both contexts are `a₀/A`
    _ ≃ Tm(homElimCtx (ptTm a₀), (app (copresheafTm F))⦃homElimCod (ptTm a₀)⦄) :=
        Tm.pullIsoEquiv (homElimCtxIsoCosliceCtx a₀) _ _ (by kernel_rfl')
    -- `≅ Tm(⋄, F a₀)`, by the lemma before the corollary
    _ ≃ Tm(emptyCtx, appAt (copresheafTm F) (ptTm a₀)) := yonedaEquiv _ _
    -- `≅ F a₀`
    _ ≃ F.obj a₀ := (emptyCtxTmEquiv _).trans (appAtValueEquiv a₀ F)

end ComprehensionCategory.OverCat
