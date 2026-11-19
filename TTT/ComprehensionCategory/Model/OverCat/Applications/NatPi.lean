import ComprehensionCategory.Model.OverCat.Applications.TwistedDirectedUnivalence

/-!
# Natural transformations as terms of a dependent type

The paper's Proposition `internal-nat-pi`: for `F : Γ ⥤ Cat` and a copresheaf `G : Γ ⥤ Cat` into
discrete categories, of level `v`, the terms

```
  Γ ▹ x : F ⊢ θ : G
```

are the natural transformations `F ⟶ G` (`natPiEquiv`). The paper takes `Γ` to be a type `A` in
the empty context and `F` discrete too; here `Γ` is any context of level `v + 1`, which plays the
role of `a : A`, and `F` need not be discrete. As in the paper, the bijection is the chain

```
  Tm(Γ ▹ x : F, G) ≅ Tm_d(Γ, F̄ → G)            (funTwistEquiv, Shared/FunTwist)
                   ≅ Tm_d(Γ, Hom_U(F̄, G))       (twistedDunivEquiv, twisted directed univalence)
                   ≅ (code F ⟶ code G)          (natEquiv, Applications/NatHom)
                   ≅ (F ⟶ G)                    (codeNatEquiv)
```

## Twisted directed univalence

The second step is twisted directed univalence (`Applications/TwistedDirectedUnivalence`), at `F`
and `G`: the displayed categories of `F̄ → G` and of `Hom_U(F̄, G)` are isomorphic, fibrewise, by
`toTwistedHomU` and `ofTwistedHomU`, so their sections, the terms of the two types, correspond.

## The natural transformations

The last step is that the vertical natural transformations between the sections of the codes
`code F` and `code G`, terms of the universe `U Γ`, are the natural transformations `F ⟶ G`,
through `AsSmall` (`codeNatEquiv`). The composite sends `θ` to the natural transformation whose
component at `γ` sends `x` to the value of `θ` at `(γ, x)` (`natPiEquiv_app_obj`), and it is
natural in `Γ` (`natPiEquiv_pull`).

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

variable {Γ : Cat.{v + 1, v + 1}} {F : Γ ⥤ Cat.{v, v}} {G : IDiscOb.{v, v} Γ}

/-! ## The natural transformations -/

variable (F G) in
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

variable (F G) in
/-- **The paper's Proposition `internal-nat-pi`**: the terms of `G` in context `Γ ▹ x : F` are the
natural transformations `F ⟶ G`, through `F̄ → G`, `Hom_U(F̄, G)` and the natural transformations
between the codes. -/
def natPiEquiv :
    Tm(Γ ▹ CatModel.lift F, (CatModel.lift G.toFunctor)⦃𝐩 (CatModel.lift F)⦄) ≃
      (F ⟶ G.toFunctor) :=
  (funTwistEquiv F G.toFunctor).symm.trans ((twistedDunivEquiv F G).trans
    ((natEquiv (code F) (code G.toFunctor)).trans (codeNatEquiv F G)))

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

/-- The bijection `natPiEquiv`, computed up to the last steps. -/
theorem natPiEquiv_eq
    (θ : Tm(Γ ▹ CatModel.lift F, (CatModel.lift G.toFunctor)⦃𝐩 (CatModel.lift F)⦄)) :
    natPiEquiv F G θ = codeNatEquiv F G (natEquiv (code F) (code G.toFunctor)
      (DisplayedModel.Tm.ofSection
        ((toTwistedHomU F G).mapSection (funSection (CatModel.Tm.toSection θ))))) := by
  rw [natPiEquiv, Equiv.trans_apply, Equiv.trans_apply, twistedDunivEquiv_funLam]
  exact Equiv.trans_apply _ _ _

/-- The component at `γ` of the natural transformation of `θ` is the functor of the restriction of
the section of `θ` to the fibre `F γ`. -/
theorem natPiEquiv_app
    (θ : Tm(Γ ▹ CatModel.lift F, (CatModel.lift G.toFunctor)⦃𝐩 (CatModel.lift F)⦄)) (γ : Γ) :
    (natPiEquiv F G θ).app γ =
      ULift.down ((toTwistedHomU F G).obj ((funSection (CatModel.Tm.toSection θ)).obj γ)) := by
  rw [natPiEquiv_eq]
  exact congrArg (fun X => (codeNatEquiv F G (natSectionEquiv X)).app γ)
    (DisplayedModel.Tm.toSection_ofSection _)

/-- **The bijection is the expected one**: the component at `γ` of the natural transformation of
`θ` sends `x` to the value of `θ` at `(γ, x)`. -/
theorem natPiEquiv_app_obj
    (θ : Tm(Γ ▹ CatModel.lift F, (CatModel.lift G.toFunctor)⦃𝐩 (CatModel.lift F)⦄)) (γ : Γ)
    (x : F.obj γ) :
    ((natPiEquiv F G θ).app γ).toFunctor.obj x = ULift.down ((CatModel.Tm.toSection θ).obj
      ((∫ (CatModel.lift F)).tot (a := γ) (ULift.up.{v + 1} x))) := by
  rw [natPiEquiv_app]
  rfl

/-- **The bijection is natural in `Γ`**: the natural transformation of `θ⦃𝐪(σ, F)⦄` is the
restriction along `σ` of that of `θ`. -/
theorem natPiEquiv_pull {Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ)
    (θ : Tm(Γ ▹ CatModel.lift F, (CatModel.lift G.toFunctor)⦃𝐩 (CatModel.lift F)⦄)) :
    natPiEquiv (σ.toFunctor ⋙ F) (SmallIDisc.pull σ G) θ⦃𝐪(σ, CatModel.lift F)⦄ =
      Functor.whiskerLeft σ.toFunctor (natPiEquiv F G θ) := by
  refine NatTrans.ext (funext fun δ => ?_)
  have hobj : ∀ x, ((natPiEquiv (σ.toFunctor ⋙ F) (SmallIDisc.pull σ G)
      θ⦃𝐪(σ, CatModel.lift F)⦄).app δ).toFunctor.obj x =
        ((natPiEquiv F G θ).app (σ.toFunctor.obj δ)).toFunctor.obj x := fun x => by
    refine (natPiEquiv_app_obj _ δ x).trans (Eq.trans ?_ (natPiEquiv_app_obj θ _ x).symm)
    exact congrArg ULift.down (eq_of_heq (CatModel.Tm.toSection_pull_obj 𝐪(σ, CatModel.lift F) θ
      ((∫ (CatModel.lift (σ.toFunctor ⋙ F))).tot (a := δ) (ULift.up.{v + 1} x))))
  exact Cat.Hom.ext (Functor.hext hobj fun x y _ =>
    @hom_heq_of_isDiscrete _ _ (G.isDiscrete (σ.toFunctor.obj δ)) _ _ _ _ (hobj x) (hobj y) _ _)

end ComprehensionCategory.OverCat
