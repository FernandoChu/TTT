import ComprehensionCategory.Model.OverCat.Applications.TwistedDirectedUnivalence
import ComprehensionCategory.Model.OverCat.Shared.Pi
import ComprehensionCategory.Model.OverCat.Shared.Universe
import ComprehensionCategory.Model.OverCat.Maps.DiscreteToCat

/-!
# Natural transformations as terms in an extended context

The paper's proposition: for a type `A` in the empty context `⋄` and copresheaves `F, G : A → U_s`
on `A`, the terms

```
  a : A ▹ x : F a ⊢ θ : G a
```

are the natural transformations `⟦F⟧ ⟶ ⟦G⟧` (`natPiEquiv`).

## Copresheaves

A type in the empty context is a category `A` of level `v + 1`, seen in a context `Γ` as the
constant type at `A`, of the category model (`CatModel.constTy Γ A`) and of the contravariant one,
and the two extensions of `Γ` by it are the same category, by `rfl`. `A → U_s` is the Π-type of the
universe of discrete types of level `v` over the contravariant one (`copresheafTy`, `Shared/Pi`,
`Shared/Universe`). The application of a term `F` of `A → U_s`, a term of the universe in the
contravariant extension, decodes to a discrete type `F a` in context `Γ ▹ a : A` (`appDisc F`),
whose functor is `⟦F⟧`, and whose lift is the type `F a` of the category model (`app F`). Its
substitution along a term `a₀` is `F a₀` (`appAt F a₀`). The empty context is `emptyCtx`, the
category with one object, of level `v + 1`.

## The bijection

As in the paper, the bijection is the chain

```
  Tm(a : A ▹ x : F a, G a) ≅ Tm_d(a : A, F̄a → G a)        (funTwistEquiv, Shared/FunTwist)
                           ≅ Tm_d(a : A, Hom_U(F̄a, G a))  (twistedDunivEquiv)
                           ≅ (code ⟦F⟧ ⟶ code ⟦G⟧)        (natEquiv, Applications/NatHom)
                           ≅ (⟦F⟧ ⟶ ⟦G⟧)                  (codeNatEquiv)
```

of the twisted function types, twisted directed univalence
(`Applications/TwistedDirectedUnivalence`) and natural transformations as terms of twisted
Hom-types, at `⟦F⟧` and `⟦G⟧`. The last step is
that the vertical natural transformations between the sections of the codes, terms of the universe
`U`, are the natural transformations between the functors, through `AsSmall` (`codeNatEquiv`). The
composite sends `θ` to the natural transformation whose component at `a` sends `x` to the value of
`θ` at `(a, x)` (`natPiEquiv_app_obj`).

As in `Shared/FunTwist`, the type `F̄ → G` is only propositionally the straightening of
`funDisp F G` (`funTwist_eq`), and checking the transport along this equality in the kernel
unfolds the twist. So the composite is computed by rewriting with `Equiv.trans_apply` and with
`funLam_heq` (`twistedDunivEquiv_funLam`, `natPiEquiv_eq`), never by `rfl`.
-/

universe v

namespace ComprehensionCategory.OverCat

open CategoryTheory Displayed Displayed.Opfibration.Straightening Displayed.Discrete
  Displayed.Discrete.Straightening CatModel DiscreteModel

open scoped Displayed

/-! ## Copresheaves -/

/-- **The empty context** `⋄`, at level `v + 1`: the category with one object. -/
abbrev emptyCtx : Cat.{v + 1, v + 1} :=
  discrete' PUnit.{v + 2}

/-- The object of the empty context. -/
abbrev star : emptyCtx.{v} :=
  PUnit.unit

section Copresheaf

variable {Γ : Cat.{v + 1, v + 1}} {A : Cat.{v + 1, v + 1}}

variable (Γ A) in
/-- The type `A → U_s` in context `Γ`, for a category `A`, a type in the empty context: the Π-type
of the universe of discrete types over the constant type at `A`, contravariant. -/
abbrev copresheafTy : ICatLax.{v + 1, v + 1}.Ty Γ :=
  piTy (CatOpModel.constTy Γ A) (UDisc _)

/-- `F a`, a discrete type in context `Γ ▹ a : A`: the application of `F` decoded. Its functor is
the interpretation `⟦F⟧` of `F`. -/
abbrev appDisc (F : Tm(Γ, copresheafTy Γ A)) : IDiscOb.{v, v} (Γ ▹ CatModel.constTy Γ A) :=
  ElDisc (piApp F)

/-- `F a`, in the category model. -/
abbrev app (F : Tm(Γ, copresheafTy Γ A)) :
    ICatLax.{v + 1, v + 1}.Ty (Γ ▹ CatModel.constTy Γ A) :=
  forgetComprehensionMap.toPre.obj <| liftDisc (appDisc F)

/-- `F a₀`: the type `F a`, substituted by `a₀`. -/
abbrev appAt (F : Tm(Γ, copresheafTy Γ A)) (a₀ : Tm(Γ, CatModel.constTy Γ A)) :
    ICatLax.{v + 1, v + 1}.Ty Γ :=
  (app F)⦃a₀.sec⦄

end Copresheaf

/-! ## The steps of the chain -/

section Steps

variable {Γ : Cat.{v + 1, v + 1}} (F : Γ ⥤ Cat.{v, v}) (G : IDiscOb.{v, v} Γ)

/-- The vertical natural transformations between the sections of the codes of `F` and `G` are the
natural transformations `F ⟶ G`: their components are the `ULift`ed functors. -/
def codeNatEquiv :
    (Tm.toSection (code F) ⟶ Tm.toSection (code G.toFunctor)) ≃ (F ⟶ G.toFunctor) where
  toFun α :=
    { app γ := ULift.down (α.app γ)
      naturality _ _ k := congrArg ULift.down (α.naturality k) }
  invFun θ :=
    { app γ := ULift.up.{v + 1} (θ.app γ)
      naturality k := congrArg ULift.up.{v + 1} (θ.naturality k) }
  left_inv _ := rfl
  right_inv _ := rfl

variable {F G} in
/-- Twisted directed univalence sends the abstraction of `θ` to the term of the image of its
section. -/
theorem twistedDunivEquiv_funLam
    (θ : Tm(Γ ▹ CatModel.lift F, (CatModel.lift G.toFunctor)⦃𝐩 (CatModel.lift F)⦄)) :
    twistedDunivEquiv F G ((funTwistEquiv F G.toFunctor).symm θ) = DisplayedModel.Tm.ofSection
      ((toTwistedHomU F G).mapSection (funSection (CatModel.Tm.toSection θ))) := by
  have h : (Equiv.cast (congrArg (fun X => Tm(Γ, X)) (funTwist_eq F G.toFunctor)))
      ((funTwistEquiv F G.toFunctor).symm θ) =
        DisplayedModel.Tm.ofSection (funSection (CatModel.Tm.toSection θ)) := by
    kernel_exact eq_of_heq ((cast_heq (congrArg (fun X => Tm(Γ, X)) (funTwist_eq F G.toFunctor))
      ((funTwistEquiv F G.toFunctor).symm θ)).trans (funLam_heq θ))
  rw [twistedDunivEquiv, Equiv.trans_apply, h, Equiv.trans_apply]
  exact congrArg (fun T => DisplayedModel.Tm.sectionEquiv.symm ((twistedDunivSectionEquiv F G) T))
    (DisplayedModel.Tm.toSection_ofSection _)

end Steps

/-! ## The bijection -/

variable {A : Cat.{v + 1, v + 1}} (F G : Tm(emptyCtx, copresheafTy emptyCtx A))

/-- **Natural transformations as terms in an extended context**: for a type `A` in the empty
context and copresheaves `F, G : A → U_s`, the terms of `G a` in context `a : A ▹ x : F a` are the
natural transformations `⟦F⟧ ⟶ ⟦G⟧`, through `F̄a → G a`, `Hom_U(F̄a, G a)` and the natural
transformations between the codes. -/
def natPiEquiv :
    Tm(emptyCtx ▹ CatModel.constTy emptyCtx A ▹ app F, (app G)⦃𝐩 (app F)⦄) ≃
      ((appDisc F).toFunctor ⟶ (appDisc G).toFunctor) :=
  (funTwistEquiv (appDisc F).toFunctor (appDisc G).toFunctor).symm.trans
    ((twistedDunivEquiv (appDisc F).toFunctor (appDisc G)).trans
      ((natEquiv (code (appDisc F).toFunctor) (code (appDisc G).toFunctor)).trans
        (codeNatEquiv (appDisc F).toFunctor (appDisc G))))

variable {F G}

/-- The bijection `natPiEquiv`, computed up to the last steps. The composite is unfolded one
`Equiv.trans_apply` at a time: compared with its value at once, the kernel first compares the
equivalences, and times out. -/
theorem natPiEquiv_eq (θ : Tm(emptyCtx ▹ CatModel.constTy emptyCtx A ▹ app F, (app G)⦃𝐩 (app F)⦄)) :
    natPiEquiv F G θ = codeNatEquiv (appDisc F).toFunctor (appDisc G)
      (natEquiv (code (appDisc F).toFunctor) (code (appDisc G).toFunctor)
        (DisplayedModel.Tm.ofSection ((toTwistedHomU (appDisc F).toFunctor (appDisc G)).mapSection
          (funSection (CatModel.Tm.toSection θ))))) :=
  ((Equiv.trans_apply (funTwistEquiv (appDisc F).toFunctor (appDisc G).toFunctor).symm
    ((twistedDunivEquiv (appDisc F).toFunctor (appDisc G)).trans
      ((natEquiv (code (appDisc F).toFunctor) (code (appDisc G).toFunctor)).trans
        (codeNatEquiv (appDisc F).toFunctor (appDisc G)))) θ).trans
    ((Equiv.trans_apply (twistedDunivEquiv (appDisc F).toFunctor (appDisc G))
      ((natEquiv (code (appDisc F).toFunctor) (code (appDisc G).toFunctor)).trans
        (codeNatEquiv (appDisc F).toFunctor (appDisc G))) _).trans
      (Equiv.trans_apply (natEquiv (code (appDisc F).toFunctor) (code (appDisc G).toFunctor))
        (codeNatEquiv (appDisc F).toFunctor (appDisc G)) _))).trans
    (congrArg (fun T => codeNatEquiv (appDisc F).toFunctor (appDisc G)
      (natEquiv (code (appDisc F).toFunctor) (code (appDisc G).toFunctor) T))
      (twistedDunivEquiv_funLam θ))

/-- The component at `a` of the natural transformation of `θ` is the functor of the restriction of
the section of `θ` to the fibre `F a`. -/
theorem natPiEquiv_app (θ : Tm(emptyCtx ▹ CatModel.constTy emptyCtx A ▹ app F, (app G)⦃𝐩 (app F)⦄))
    (a : (emptyCtx ▹ CatModel.constTy emptyCtx A : Cat.{v + 1, v + 1})) :
    (natPiEquiv F G θ).app a = ULift.down ((toTwistedHomU (appDisc F).toFunctor (appDisc G)).obj
      ((funSection (CatModel.Tm.toSection θ)).obj a)) := by
  rw [natPiEquiv_eq]
  exact congrArg (fun X => (codeNatEquiv (appDisc F).toFunctor (appDisc G)
    (natSectionEquiv X)).app a) (DisplayedModel.Tm.toSection_ofSection _)

/-- **The bijection is the expected one**: the component at `a` of the natural transformation of
`θ` sends `x` to the value of `θ` at `(a, x)`. -/
theorem natPiEquiv_app_obj
    (θ : Tm(emptyCtx ▹ CatModel.constTy emptyCtx A ▹ app F, (app G)⦃𝐩 (app F)⦄))
    (a : (emptyCtx ▹ CatModel.constTy emptyCtx A : Cat.{v + 1, v + 1}))
    (x : (appDisc F).toFunctor.obj a) :
    ((natPiEquiv F G θ).app a).toFunctor.obj x = ULift.down ((CatModel.Tm.toSection θ).obj
      ((∫ (CatModel.lift (appDisc F).toFunctor)).tot (a := a) (ULift.up.{v + 1} x))) := by
  rw [natPiEquiv_app]
  rfl

end ComprehensionCategory.OverCat
