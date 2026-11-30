import ComprehensionCategory.Model.OverCat.Applications.NatHom
import ComprehensionCategory.Model.OverCat.Applications.DirectedUnivalence
import ComprehensionCategory.Model.OverCat.Applications.TwistedDirectedUnivalence
import ComprehensionCategory.Model.OverCat.Applications.NatPi
import ComprehensionCategory.Model.OverCat.Applications.Yoneda
import ComprehensionCategory.Model.OverCat.Applications.YonedaCorollary

/-!
# Applications

The paper's applications, synthetic category theory in Twisted Type Theory, in the models over
`Cat`.

* `DirectedUnivalence`: directed univalence. For a contravariant type `A` and a discrete type `B`,
  the function type `A → B`, the Π-type of `B` weakened, is discrete (`funDisc`). For `A` and
  `B` of level `v`, it is isomorphic to the Hom-type `Hom_U(A, B)` of the universe at their codes
  (`homU`), by a strict natural isomorphism of functors `Γ ⥤ Cat` (`dunivIso`), not an equality:
  the values of `A → B` are the sections of the constant family `B γ` over `A γ`, those of
  `Hom_U(A, B)` the `ULift`ed functors. Both types and the isomorphism are stable under
  substitution, and the isomorphism gives a bijection of terms, natural in `Γ` (`dunivTmEquiv`),
  as an isomorphism of `IDisc` (`IDisc.isoOfNatIso`, `Tm.mapEquiv`).
* `NatHom`: natural transformations as terms of twisted Hom-types. The twisted Hom-type
  `Hom_B(f̄, g)` of two terms (`twistedHomAt`), the twist of the Hom-type substituted along their
  pairing, is the straightening of a displayed category whose objects over `γ` are the morphisms
  `f γ ⟶ g γ` and whose morphisms are the naturality squares, so its terms are the vertical natural
  transformations between the sections of `f` and `g` (`natEquiv`), naturally in `Γ`; for functors
  `F G : A ⥤ B`, the natural transformations `F ⟶ G` (`natHomEquiv`). The twisted Hom-type of
  Hom-Intro is the instance at the variable, twice, by `rfl`.
* `NatPi`: natural transformations as terms in an extended context. The copresheaves on a type `A`
  in the empty context, a category, are the terms `F : A → U_s`, the Π-type of the universe of
  discrete types (`copresheafTy`), whose application decodes to the discrete type `F a` in context
  `a : A` (`appDisc F`, with functor `⟦F⟧`). For copresheaves `F` and `G`, the terms of `G a` in
  context `a : A ▹ x : F a` are the natural transformations `⟦F⟧ ⟶ ⟦G⟧` (`natPiEquiv`), by the
  paper's chain: application of the twisted function type `F̄a → G a` (`Shared/FunTwist`),
  twisted directed univalence (`TwistedDirectedUnivalence`), and `natEquiv` at the universe. The
  bijection sends `θ` to the transformation whose component at `a` sends `x` to the value of `θ`
  at `(a, x)`.
* `TwistedDirectedUnivalence`: the twisted form of directed univalence. For a type `A` and a
  discrete type `B` of level `v`, the terms of the twisted function type `Ā → B`
  (`Shared/FunTwist`) are those of the twisted Hom-type `Hom_U(Ā, B)` of the universe at their
  codes (`twistedDunivEquiv`), by a vertical isomorphism between their displayed categories, built
  fibrewise: over `γ`, both have the functors `A γ ⥤ B γ` as objects, and over `k` at most one
  morphism, when the naturality square commutes. Both types are stable under substitution, and the
  bijection is natural in `Γ` (`twistedDunivEquiv_pull`). It is apart from `DirectedUnivalence`,
  since the twisted Hom-type sees the rules of `Cat/TermRules`, under which the untwisted proof of
  naturality times out.
* `Yoneda`: the lemma before the Yoneda corollary. For a type `A` in the empty context and terms
  `F : A → U_s` and `a₀ : A` in context `Γ`, the bijection between the terms of `F b` in context
  `Γ ▹ b : A ▹ f : Homₐ(ā₀, b)` and those of `F a₀` in context `Γ`, substitution along the
  reflexivity, with inverse `k ↦ j(f, k)`, Hom-Elim with the premise `k` (`yonedaEquiv`), if empty
  types are unique. One round trip is Hom-Comp, and the other is, as in the paper, Hom-Elim into
  the Hom-type `Hom_{F b}(θ, j(f, θ*))` of the discrete model, with the premise `Refl_{θ*}`,
  followed by Hom-Disc. The premise is Hom-Intro at `θ*`, a term of the twisted Hom-type of the
  discrete type `F a₀`, which is its Hom-type by Twist-Disc: the lemma uses the axiom
  `emptyUnique`, through the op-Disc rules.
* `YonedaCorollary`: the Yoneda corollary. For a small category `A`, a copresheaf `F : A ⥤ Type v`
  and an object `a₀`, the natural transformations `hom(a₀, -) ⟶ F` are the elements of `F a₀`
  (`yonedaCorollary`), by the paper's chain in the empty context, for `A` as a type, the constant
  type at `AsSmall A`, the copresheaves as terms `λb. Hom_A(a₀, b)` and `F` of `A → U_s` and
  `a₀ : A` the constant term: natural transformations `⟦λb. Hom_A(a₀, b)⟧ ⟶ ⟦F⟧` (`typeToCat` is
  fully faithful), terms of `F b` in context `b : A ▹ f : Hom_A(a₀, b)` (`natPiEquiv`), terms of
  `F b` in the context `b : A ▹ᵈ f : Homₐ(ā₀, b)` of Hom-elimination, isomorphic to it since both
  are the coslice `a₀/A` (`homElimCtxIsoCosliceCtx`, through `cosliceCtxIso`), terms of `F a₀`
  (the lemma), and the elements of `F a₀`. As the lemma, it uses the axiom `emptyUnique`.
-/

universe u v

open CategoryTheory Displayed ComprehensionCategory OverCat CatModel DiscreteModel
  Opfibration.Straightening Displayed.Discrete.Straightening

open scoped Displayed

/-! ## Directed univalence -/

section DirectedUnivalence

/-- The function type into a discrete type is discrete, a type of the discrete model whose functor
is the Π-type. -/
example {Γ : Cat.{u, u}} (A : ICatOpLax.{u, u}.Ty Γ)
    (B : IDisc.{u, u}.Ty Γ) : (funDisc A B).toFunctor = Π[A] (funCodDisc A B) :=
  rfl

/-- **Directed univalence**: `A → B` and `Hom_U(A, B)` are isomorphic. -/
recall ComprehensionCategory.OverCat.dunivIso {Γ : Cat.{v + 1, v + 1}} (A : Op' Γ ⥤ Cat.{v, v})
    (B : IDiscOb.{v, v} Γ) : (funU A B).toFunctor ≅ (homU A B).toFunctor

/-- Both types are stable under substitution, by `rfl` in the kernel, and so is the
isomorphism. -/
recall ComprehensionCategory.OverCat.funU_pull {Γ : Cat.{v + 1, v + 1}}
    (A : Op' Γ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ) {Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) :
    (funU A B)⦃σ⦄ = funU (ICatOpLax.reindex σ.toFunctor A) (SmallIDisc.pull σ B)

recall ComprehensionCategory.OverCat.homU_pull {Γ : Cat.{v + 1, v + 1}}
    (A : Op' Γ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ) {Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) :
    (homU A B)⦃σ⦄ = homU (ICatOpLax.reindex σ.toFunctor A) (SmallIDisc.pull σ B)

recall ComprehensionCategory.OverCat.dunivIso_pull {Γ : Cat.{v + 1, v + 1}}
    {A : Op' Γ ⥤ Cat.{v, v}} {B : IDiscOb.{v, v} Γ} {Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) :
    Functor.isoWhiskerLeft σ.toFunctor (dunivIso A B) ≍
      dunivIso (ICatOpLax.reindex σ.toFunctor A) (SmallIDisc.pull σ B)

/-- **Directed univalence for terms**, natural in `Γ`. -/
recall ComprehensionCategory.OverCat.dunivTmEquiv {Γ : Cat.{v + 1, v + 1}}
    (A : Op' Γ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ) : Tm(Γ, funU A B) ≃ Tm(Γ, homU A B)

recall ComprehensionCategory.OverCat.dunivTmEquiv_pull {Γ : Cat.{v + 1, v + 1}}
    {A : Op' Γ ⥤ Cat.{v, v}} {B : IDiscOb.{v, v} Γ} {Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ)
    (t : Tm(Γ, funU A B)) :
    (dunivTmEquiv A B t)⦃σ⦄.castTy (homU_pull A B σ) =
      dunivTmEquiv (ICatOpLax.reindex σ.toFunctor A) (SmallIDisc.pull σ B)
        (t⦃σ⦄.castTy (funU_pull A B σ))

end DirectedUnivalence

/-! ## Natural transformations as terms of twisted Hom-types -/

section NatHom

variable {Γ : Cat.{u, u}} {B : ICatLax.{u, u}.Ty Γ}

/-- The twisted Hom-type of two terms is the twist of the Hom-type, substituted along their
pairing. -/
recall ComprehensionCategory.OverCat.twistedHomAt_eq (f g : Tm(Γ, B)) :
    twistedHomAt f g =
      (twist (homFunctor B))⦃consSec g.sec (f.castTy (pull_sec_weak g).symm)⦄

/-- **The terms of `Hom_B(f̄, g)` are the natural transformations from `f` to `g`.** -/
recall ComprehensionCategory.OverCat.natEquiv (f g : Tm(Γ, B)) :
    Tm(Γ, twistedHomAt f g) ≃ (Tm.toSection f ⟶ Tm.toSection g)

/-- The bijection is natural in `Γ`. -/
recall ComprehensionCategory.OverCat.natEquiv_pull {Δ : Cat.{u, u}} (σ : Δ ⟶ Γ)
    (f g : Tm(Γ, B)) (t : Tm(Γ, twistedHomAt f g)) :
    natEquiv f⦃σ⦄ g⦃σ⦄ (t⦃σ⦄.castTy (twistedHomAt_pull σ f g)) ≍
      Section.Hom.pull σ (natEquiv f g t)

/-- **The paper's statement**: for `F G : A ⥤ B`, the terms of `a : A ⊢ Hom_B(F̄a, Ga)` are the
natural transformations `F ⟶ G`. -/
recall ComprehensionCategory.OverCat.natHomEquiv {A B : Cat.{u, u}} (F G : A ⥤ B) :
    Tm(A, twistedHomAt (B := constTy A B) (Tm.ofConst F) (Tm.ofConst G)) ≃ (F ⟶ G)

/-- The twisted Hom-type of Hom-Intro is the twisted Hom-type of the variable with itself. -/
example (A : ICatLax.{u, u}.Ty Γ) : twistedHom A = twistedHomAt (var A) (var A) :=
  twistedHom_eq_twistedHomAt A

end NatHom

/-! ## Twisted directed univalence -/

section TwistedDirectedUnivalence

/-- **Twisted directed univalence**: the terms of `Ā → B` are those of `Hom_U(Ā, B)`. -/
recall ComprehensionCategory.OverCat.twistedDunivEquiv {Γ : Cat.{v + 1, v + 1}}
    (A : Γ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ) :
    Tm(Γ, funTwist A B.toFunctor) ≃ Tm(Γ, twistedHomU A B)

/-- `Hom_U(Ā, B)` is stable under substitution, as `Ā → B` is (`funTwist_pull`). -/
recall ComprehensionCategory.OverCat.twistedHomU_pull {Γ Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ)
    (A : Γ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ) :
    (twistedHomU A B)⦃σ⦄ = twistedHomU (σ.toFunctor ⋙ A) (SmallIDisc.pull σ B)

/-- The bijection is natural in `Γ`. -/
recall ComprehensionCategory.OverCat.twistedDunivEquiv_pull {Γ Δ : Cat.{v + 1, v + 1}}
    (σ : Δ ⟶ Γ) {A : Γ ⥤ Cat.{v, v}} {B : IDiscOb.{v, v} Γ} (t : Tm(Γ, funTwist A B.toFunctor)) :
    (twistedDunivEquiv A B t)⦃σ⦄.castTy (twistedHomU_pull σ A B) =
      twistedDunivEquiv (σ.toFunctor ⋙ A) (SmallIDisc.pull σ B)
        (t⦃σ⦄.castTy (funTwist_pull σ A B.toFunctor))

end TwistedDirectedUnivalence

/-! ## Natural transformations as terms of a discrete type -/

section NatPi

variable {A : Cat.{v + 1, v + 1}} {F G : Tm(emptyCtx, copresheafTy emptyCtx A)}

/-- **The terms of `G a` in context `a : A ▹ x : F a` are the natural transformations
`⟦F⟧ ⟶ ⟦G⟧`.** -/
recall ComprehensionCategory.OverCat.natPiEquiv (F G : Tm(emptyCtx, copresheafTy emptyCtx A)) :
    Tm(emptyCtx ▹ CatModel.constTy emptyCtx A ▹ app F, (app G)⦃𝐩 (app F)⦄) ≃
      ((appDisc F).toFunctor ⟶ (appDisc G).toFunctor)

/-- The component at `a` sends `x` to the value of `θ` at `(a, x)`. -/
recall ComprehensionCategory.OverCat.natPiEquiv_app_obj
    (θ : Tm(emptyCtx ▹ CatModel.constTy emptyCtx A ▹ app F, (app G)⦃𝐩 (app F)⦄))
    (a : (emptyCtx ▹ CatModel.constTy emptyCtx A : Cat.{v + 1, v + 1}))
    (x : (appDisc F).toFunctor.obj a) :
    ((natPiEquiv F G θ).app a).toFunctor.obj x = ULift.down ((CatModel.Tm.toSection θ).obj
      ((∫ (CatModel.lift (appDisc F).toFunctor)).tot (a := a) (ULift.up.{v + 1} x)))

end NatPi

/-! ## The Yoneda lemma -/

section Yoneda

variable {Γ : Cat.{v + 1, v + 1}} {A : Cat.{v + 1, v + 1}} {F : Tm(Γ, copresheafTy Γ A)}
  {a₀ : Tm(Γ, CatModel.constTy Γ A)}

/-- `A → U_s`, for a category `A`, a type in the empty context: the Π-type of the universe of
discrete types over the constant type at `A`. -/
example : copresheafTy Γ A = piTy (CatOpModel.constTy Γ A) (UDisc (Γ ▹ CatOpModel.constTy Γ A)) :=
  rfl

/-- `F a₀` is the substitution of `F b` along the section of `a₀`. -/
example : appAt F a₀ = (app F)⦃a₀.sec⦄ :=
  rfl

/-- `j(refl_a₀, k) ≡ k`, by Hom-Comp. -/
recall ComprehensionCategory.OverCat.yonedaFun_yonedaInv (k : Tm(Γ, appAt F a₀)) :
    yonedaFun (yonedaInv k) = k

/-- `j(f, θ*) ≡ θ`, by Hom-Elim into `Hom_{F b}(θ, j(f, θ*))` with the premise `Refl_{θ*}`, and
Hom-Disc. -/
recall ComprehensionCategory.OverCat.yonedaInv_yonedaFun
    (θ : Tm(homElimCtx a₀, (app F)⦃homElimCod a₀⦄)) : yonedaInv (yonedaFun θ) = θ

/-- **The lemma before the Yoneda corollary**: for `A` a type in the empty context, `F : A → U_s`
and `a₀ : A`, the terms of `F b` over the context of Hom-Elim are those of `F a₀`, if empty types
are unique. -/
recall ComprehensionCategory.OverCat.yonedaEquiv (F : Tm(Γ, copresheafTy Γ A))
    (a₀ : Tm(Γ, CatModel.constTy Γ A)) :
    Tm(homElimCtx a₀, (app F)⦃homElimCod a₀⦄) ≃ Tm(Γ, appAt F a₀)

/-- The bijection is the substitution along the reflexivity. -/
example (θ : Tm(homElimCtx a₀, (app F)⦃homElimCod a₀⦄)) :
    yonedaEquiv F a₀ θ = θ⦃homElimR a₀⦄ :=
  rfl

end Yoneda

/-! ## The Yoneda corollary -/

section YonedaCorollary

/-- The context of `natPiEquiv`, of the category model, is the coslice `a₀/A`, as is that of
Hom-elimination. -/
recall ComprehensionCategory.OverCat.cosliceCtxIso {A : Cat.{v, v}} (a₀ : A) :
    cosliceCtx a₀ ≅ Cat.of (cosliceCat A a₀)

/-- So the context of Hom-elimination is that of `natPiEquiv`. -/
recall ComprehensionCategory.OverCat.homElimCtxIsoCosliceCtx {A : Cat.{v, v}} (a₀ : A) :
    homElimCtx (ptTm a₀) ≅ cosliceCtx a₀

/-- The terms of a type in the empty context are the objects of its value. -/
recall ComprehensionCategory.OverCat.emptyCtxTmEquiv (X : ICatLax.{v + 1, v + 1}.Ty emptyCtx) :
    Tm(emptyCtx, X) ≃ X.obj star

/-- **The Yoneda corollary**: the natural transformations `hom(a₀, -) ⟶ F` are the elements of
`F a₀`. -/
recall ComprehensionCategory.OverCat.yonedaCorollary {A : Cat.{v, v}} (a₀ : A) (F : A ⥤ Type v)
    : (coyoneda.obj (Opposite.op a₀) ⟶ F) ≃ F.obj a₀

end YonedaCorollary
