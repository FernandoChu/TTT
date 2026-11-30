import Paper.Statements

/-!
# Directed type theory, with a twist

The paper *Directed type theory, with a twist* (Chu, North) introduces Twisted Type Theory, whose
semantics is in the category models over `Cat`: dependent 2-sided fibrations (D2SFibs) and their
straightening give the twist of a type, from which come Hom-types with introduction, elimination
and computation rules, twisted function types, and the opposites of Σ-types, and with them a
synthetic proof of the Yoneda lemma.

This file restates the paper's definitions and results that link to the formalization, in its
order, each with one `recall`, under its number in the paper. The results that the formalization
splits into several declarations are bundled in `Paper/Statements.lean` (`Paper.proposition16`,
…), with `∧` for propositions, `×` for data and `×'` for both. A definition bundled from several
definitions of the library is recalled with its value, so that the recall names them.

* Section 2, the category models: Definitions 2, 3, 4, 6 and 8, Propositions 5, 10, 13, 14, 16, 19,
  20 and 22, and Remark 7. The four models are `IDisc` (discrete), `ICatLax` (covariant),
  `ICatOpLax` (contravariant) and `IProf` (displayed, the lax normal functors `Aᵒᵖ → Prof` into
  Mathlib's bicategory `ProfCat`, whose 1-cells `X ⟶ Y` are the functors `X ⥤ Yᵒᵖ ⥤ Type` as in the
  paper), and those of fibrations, which the paper takes as non-split, are `DiscOpfibCat`,
  `SplitOpfibLax`, `SplitFibLax` and `DisplayedCat`, the last equivalent to `cod Cat`
  (`DisplayedCat.codEquiv`). Here reindexing in the latter is strictly functorial, so they are split
  too. The CwFs of Definition 8 are those of the split comprehension categories
  (`ComprehensionCategory/CwF`), and Proposition 10, the soundness of TTT₀, is that they share
  `Cat`, whose empty context `ctx₀` is terminal (`isTerminalDiscrete'PUnit`).
* Section 3, D2SFibs and twisted types: Example 24, Definitions 25, 26, 29 and 31, Remarks 30 and
  34, Lemma 32, and Propositions 33, 35 and 37. Example 24, on the context extension by a Hom-type,
  is in `Paper/HomContexts`, and Proposition 37, on that by its twist, in the library
  (`OverCat/Shared/TwistHom`), since Hom-Intro is defined through it. The category `ICat` of indexed
  categories and strict transformations is `ICatStr`, D2SFibs are doubly displayed over split
  opfibrations (`SplitD2SFib`), and the fibred category of D2SFibs over `ICat` is `D2SFibICat`, the
  reindexing of `D2SFibStr`, over `SplitOpfibStr ≃ ICatStr`. Proposition 33 is stated over both.
* Section 4, Twisted Type Theory: Example 38, Propositions 39, 40, 41 and 42, and Corollary 44,
  the soundness of TTT, which bundles the propositions that validate the rules of TTT, those of
  Sections 2 to 4, in the category model with contexts `Cat.{v + 1, v + 1}`.
* Section 5, applications: Propositions 45, 46 and 47, Lemma 48 and Corollary 49.
* Appendix A, straightening for D2SFibs: Propositions 50, 51, 53, 54 and 55, and Lemma 52. Its
  last result is Proposition 33 again.

As in the paper (Section 9), uniqueness of empty types is assumed, as the axiom `emptyUnique`
(`Logic/EmptyUnique`). It gives op-Disc and Hom-Disc (Propositions 20 and 22), Twist-Disc
(Proposition 35), through op-Disc as a rewrite rule, and so Lemma 48 and Corollary 49.
-/

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

open CategoryTheory Displayed ComprehensionCategory OverCat CatModel DiscreteModel
  Opfibration.Straightening Displayed.Discrete.Straightening

open scoped Displayed Displayed.Opfibration.Straightening

/-! ## Section 2: category models of MLTT -/

/-- **Definition 2** (comprehension category): over a category with a chosen terminal object, a
comprehension structure on a fibration, full comprehension categories, and split ones. -/
recall Paper.definition2 :
    ({C : Type u} → [Category.{v} C] → (one : C) → Limits.IsTerminal one →
      (D : Displayed.{v₂, u₂} C) → [Fib D] → Type _) ×'
    ({C : Type u} → [Category.{v} C] → (one : C) → Limits.IsTerminal one →
      (D : Displayed.{v₂, u₂} C) → [Fib D] → [Comprehension D] → Type _) ×'
    ({C : Type u} → [Category.{v} C] → (one : C) → Limits.IsTerminal one →
      (D : Displayed.{v₂, u₂} C) → Type _) :=
  ⟨fun _ _ D _ => Comprehension D, fun _ _ D _ _ => FullComprehension D,
    fun _ _ D => SplitComprehension D⟩

/-- **Definition 3** (non-split comprehension categories over `Cat`): the discrete opfibration,
split opfibration, split fibration and functor pseudo-models. -/
recall Paper.definition3 :
    FullComprehension DiscOpfibCat.{u, u, u, u} × FullComprehension SplitOpfibLax.{u, u, u, u} ×
      FullComprehension SplitFibLax.{u, u, u, u} × FullComprehension DisplayedCat.{u, u, u, u}

/-- **Definition 4** (split comprehension categories over `Cat`): the four categories of indexed
categories are split fibrations over `Cat`. -/
recall Paper.definition4 :
    SplitFib IDisc.{v₂, u₂, v₁, u₁} × SplitFib ICatLax.{v₂, u₂, v₁, u₁} ×
      SplitFib Fibration.Straightening.ICatOpLax.{v₂, u₂, v₁, u₁} ×
      SplitFib Straightening.IProf.{u₂, v₁, u₁}

/-- **Proposition 5** (straightening–unstraightening): fibred equivalences over `Cat`. -/
recall Paper.proposition5 :
    VertEquivalence IDisc.{v₂, u₂, v₁, u₁} DiscOpfibCat.{v₂, u₂, v₁, u₁} ×
      VertEquivalence ICatLax.{v₂, u₂, v₁, u₁} SplitOpfibLax.{v₂, u₂, v₁, u₁} ×
      VertEquivalence Fibration.Straightening.ICatOpLax.{v₂, u₂, v₁, u₁}
        SplitFibLax.{v₂, u₂, v₁, u₁} ×
      VertEquivalence Straightening.IProf.{u₂, v₁, u₁} DisplayedCat.{u₂, u₂, v₁, u₁} ×
      CartesianFunctor (𝟭 Cat.{u, u}) IDisc.{u, u, u, u} DiscOpfibCat.{u, u, u, u} ×
      CartesianFunctor (𝟭 Cat.{u, u}) ICatLax.{u, u, u, u} SplitOpfibLax.{u, u, u, u} ×
      CartesianFunctor (𝟭 Cat.{u, u}) Fibration.Straightening.ICatOpLax.{u, u, u, u}
        SplitFibLax.{u, u, u, u} ×
      CartesianFunctor (𝟭 Cat.{v₁, u₁}) Straightening.IProf.{u₂, v₁, u₁}
        DisplayedCat.{u₂, u₂, v₁, u₁}

/-- **Definition 6**: the discrete, covariant, contravariant and displayed category models, full
split comprehension categories whose comprehension is induced by the unstraightening. -/
recall Paper.definition6 :
    (SplitComprehension IDisc.{u, u, u, u} × FullComprehension IDisc.{u, u, u, u} ×
        StrictComprehensionMap (𝟭 Cat.{u, u}) IDisc.{u, u, u, u} DiscOpfibCat.{u, u, u, u}) ×
      (SplitComprehension ICatLax.{u, u, u, u} × FullComprehension ICatLax.{u, u, u, u} ×
        StrictComprehensionMap (𝟭 Cat.{u, u}) ICatLax.{u, u, u, u} SplitOpfibLax.{u, u, u, u}) ×
      (SplitComprehension Fibration.Straightening.ICatOpLax.{u, u, u, u} ×
        FullComprehension Fibration.Straightening.ICatOpLax.{u, u, u, u} ×
        StrictComprehensionMap (𝟭 Cat.{u, u}) Fibration.Straightening.ICatOpLax.{u, u, u, u}
          SplitFibLax.{u, u, u, u}) ×
      (SplitComprehension Straightening.IProf.{u, u, u} ×
        FullComprehension Straightening.IProf.{u, u, u} ×
        StrictComprehensionMap (𝟭 Cat.{u, u}) Straightening.IProf.{u, u, u}
          DisplayedCat.{u, u, u, u})

/-- **Remark 7**, its last sentence: `DispCat(A)` is isomorphic to the category of displayed
categories over `A`. -/
recall Paper.remark7 :
    Straightening.straighten ⋙ᵥ Straightening.unstraighten =
        VertFunctor.id DisplayedCat.{u, u, v₁, u₁} ∧
      Straightening.unstraighten ⋙ᵥ Straightening.straighten =
        VertFunctor.id Straightening.IProf.{u, v₁, u₁}

/-- **Definition 8** (CwFs): the CwFs of the four models, Dybjer's categories with families,
whose presheaves of types `Ty_k` and of terms `Tm_k` give, for a category `Γ`, the objects of the
fibre over `Γ` and the sections of their comprehensions. -/
recall Paper.definition8 :
    CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} ×
      CwF.{u + 1, u} Cat.{u, u} :=
  ⟨IDisc.{u, u, u, u}.toCwF, ICatLax.{u, u, u, u}.toCwF,
    Fibration.Straightening.ICatOpLax.{u, u, u, u}.toCwF, Straightening.IProf.{u, u, u}.toCwF⟩

/-- **Proposition 10** (soundness of TTT₀): the four models share the category of contexts `Cat`,
whose terminal object `ctx₀` interprets the empty context, and are CwFs, which interpret context
extension, variables, weakening and substitution. -/
recall Paper.proposition10 :
    Limits.IsTerminal ctx₀.{u} ×
      (CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} × CwF.{u + 1, u} Cat.{u, u} ×
        CwF.{u + 1, u} Cat.{u, u}) :=
  ⟨isTerminalDiscrete'PUnit, Paper.definition8⟩

/-- **Proposition 13**: the strict maps between the models; in the empty context, the
contravariant types are the covariant ones (◇-Swap-Ty), the comprehensions agree on them, and the
terms are the same (◇-Swap-Tm); Lift-Intro, Lift-Elim and Lift-Ext. -/
recall Paper.proposition13 :
    StrictComprehensionMap (𝟭 Cat.{u, u}) IDisc.{u, u, u, u} ICatLax.{u, u, u, u} ×'
      StrictComprehensionMap (𝟭 Cat.{u, u}) ICatLax.{u, u, u, u} Straightening.IProf.{u, u, u} ×'
      StrictComprehensionMap (𝟭 Cat.{u, u}) Fibration.Straightening.ICatOpLax.{u, u, u, u}
        Straightening.IProf.{u, u, u} ×'
      (Fibration.Straightening.ICatOpLax.{u, u, u, u}.Ty ctx₀ = ICatLax.{u, u, u, u}.Ty ctx₀) ×'
      (ICatLax.{u, u}.Ty ctx₀ ≃ Fibration.Straightening.ICatOpLax.{u, u}.Ty ctx₀) ×'
      (∀ A : ICatLax.{u, u}.Ty ctx₀.{u}, swapTy A ≍ A) ×'
      (∀ A : ICatLax.{u, u}.Ty ctx₀.{u}, CatOpModel.compr.obj (swapTy A) = CatModel.compr.obj A) ×'
      (∀ A : ICatLax.{u, u}.Ty ctx₀, Tm(ctx₀, A) ≃ Tm(ctx₀, swapTy A)) ×'
      (∀ {C : Type u₁} [Category.{v₁} C] {D : Displayed.{v₃, u₃} C} [Fib D] [Comprehension D]
        {E : Displayed.{v₄, u₄} C} [Fib E] [Comprehension E]
        (M : StrictComprehensionMap (𝟭 C) D E) {Γ : C} {A : D.Ty Γ},
        Tm(Γ, A) ≃ Tm(Γ, M.toPre.obj A)) ×'
      (∀ {C : Type u₁} [Category.{v₁} C] {D : Displayed.{v₃, u₃} C} [Fib D] [Comprehension D]
        {E : Displayed.{v₄, u₄} C} [Fib E] [Comprehension E]
        (M : StrictComprehensionMap (𝟭 C) D E) {Γ : C} (A : D.Ty Γ),
        Γ ▹ M.toPre.obj A = Γ ▹ A)

/-- **Proposition 14** (universes): `U_s`, `U` and `Uᵒᵖ` in the category model. -/
recall Paper.proposition14 :
    HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} SmallIDisc.{v} ×'
      HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} CatModel.SmallICat.{v} ×'
      HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} CatOpModel.SmallICatOp.{v} ×'
      (∀ Γ : Cat.{v + 1, v + 1}, Uop Γ = CatModel.op (CatModel.U Γ))

/-- **Proposition 16** (Σ-types), strictly stable and strictly preserved by the strict inclusions
(Lift-Σ). -/
recall Paper.proposition16 :
    HasSigma IDisc.{u, u, u, u} ×' HasSigma ICatLax.{u, u, u, u} ×'
      HasSigma Fibration.Straightening.ICatOpLax.{u, u, u, u} ×'
      HasSigma Straightening.IProf.{u, u, u} ×'
      (forgetComprehensionMap.{u}.PreservesSigma ∧ catToDispComprehensionMap.{u}.PreservesSigma ∧
        catOpToDispComprehensionMap.{u}.PreservesSigma)

/-- **Proposition 19** (Π-types): Π-types of the category model over the contravariant one, with
abstraction and application inverse to each other, stable under substitution. -/
recall ComprehensionCategory.OverCat.hasPi :
    HasPi Fibration.Straightening.ICatOpLax.{u, u, u, u} ICatLax.{u, u, u, u}

/-- **Proposition 20** (opposite types): op-Inv, stability under substitution, op-Disc and the
strict preservation by the inclusion of the discrete model. -/
recall Paper.proposition20 :
    (∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ), DiscreteModel.op (DiscreteModel.op A) = A) ∧
      (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ), CatModel.op (CatModel.op A) = A) ∧
      (∀ {Γ : Cat.{u, u}} (A : Fibration.Straightening.ICatOpLax.{u, u}.Ty Γ),
        CatOpModel.op (CatOpModel.op A) = A) ∧
      (∀ {Δ Γ : Cat.{u, u}} (σ : Δ ⟶ Γ) (A : IDisc.{u, u}.Ty Γ),
        (DiscreteModel.op A)⦃σ⦄ = DiscreteModel.op A⦃σ⦄) ∧
      (∀ {Δ Γ : Cat.{u, u}} (σ : Δ ⟶ Γ) (A : ICatLax.{u, u}.Ty Γ),
        (CatModel.op A)⦃σ⦄ = CatModel.op A⦃σ⦄) ∧
      (∀ {Δ Γ : Cat.{u, u}} (σ : Δ ⟶ Γ) (A : Fibration.Straightening.ICatOpLax.{u, u}.Ty Γ),
        (CatOpModel.op A)⦃σ⦄ = CatOpModel.op A⦃σ⦄) ∧
      (∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ), DiscreteModel.op A = A) ∧
      (∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ),
        forgetComprehensionMap.toPre.obj (DiscreteModel.op A) =
          CatModel.op (forgetComprehensionMap.toPre.obj A))

/-- **Proposition 22** (Hom-types): Hom-Form, stable under substitution and strictly preserved by
the inclusion of the discrete model, and Hom-Disc. -/
recall Paper.proposition22 :
    (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a : Tm(Γ, CatModel.op A))
        (b : Tm(Γ, A)), (homAt a b)⦃σ⦄ = homAt (A := A⦃σ⦄) a⦃σ⦄ b⦃σ⦄) ∧
      (∀ {Γ : Cat.{u, u}} {A : IDisc.{u, u}.Ty Γ} (a : Tm(Γ, DiscreteModel.op A)) (b : Tm(Γ, A)),
        homDiscAt a b = homAt (A := forgetComprehensionMap.toPre.obj A)
          (forgetComprehensionMap.tmEquiv a) (forgetComprehensionMap.tmEquiv b)) ∧
      (∀ {Γ : Cat.{u, u}} {A : IDisc.{u, u}.Ty Γ} (a b : Tm(Γ, A)),
        Tm(Γ, homDiscAt (OverCat.Tm.toOp a) b) → a = b)

/-! ## Section 3: dependent 2-sided fibrations and twisted types -/

/-- **Example 24**: for a type `A` in the empty context, the context
`a : Aᵒᵖ ▹ b : A ▹ f : Hom_A(a, b)`, with the Hom-type of the two variables, is the twisted arrow
category of `A ⟨⟩`, the category of elements of its hom-functor. -/
recall Paper.twistedArrowIso (A : ICatLax.{u, u}.Ty ctx₀) :
    (ctx₀ ▹ Aᵒᵖ ▹ A⦃𝐩 Aᵒᵖ⦄ ▹
        forgetComprehensionMap.toPre.obj (homAt (Paper.varOp A) (Paper.varCo A)) : Cat.{u, u}) ≅
      Cat.of (Functor.hom (A.obj pt₀)).Elements

/-- **Definition 25** (dependent profunctors): over `F : A ⥤ Cat`, the functors
`(∫ (F ⋙ opFunctor')).Total ⥤ Cat`, from the context extension `A ▹ Fᵒᵖ`. -/
recall DoubleDisplayed.DProf : DoubleDisplayed ICatStr.{v₂, u₂, v₁, u₁}

/-- **Definition 26** (unstraightening of dependent profunctors): a category doubly displayed over
`∫ F`. -/
recall DoubleDisplayed.D2SFib.Straightening.Unstraightening {A : Type u₁} [Category.{v₁} A]
    {F : A ⥤ Cat.{v₂, u₂}} (P : (∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) :
    DoubleDisplayed.{v₃, u₃} (∫ F)

/-- **Definition 29** (D2SFib): a split D2SFib over a split opfibration `B`. -/
recall DoubleDisplayed.SplitD2SFib {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A}
    [SplitOpfib B] (C : DoubleDisplayed.{v₃, u₃} B) : Type _

/-- **Remark 30** (D2SFibs as fibrations in a 2-category): a split fibration in a 2-category is
an algebra of the dual comma AWFS, through the comma objects `B/f`
(`TwoCategory/Factorization/SplitFib`), and in `Cat` these are the split fibrations
(`Displayed/Fibration/RAlgebraEquiv`). The split opfibrations over `A` form a 2-category
`SplitOpfibStr₂ A` with comma objects, and for given pushforwards, the split D2SFib structures are
the algebras on the projection to `B` in it (`DoubleDisplayed/D2SFib/RAlgebraEquiv`). -/
recall Paper.remark30 :
    (∀ {E : Cat.{u, u}} (D : Displayed.{u, u} E), SplitFib D ≃ Fibration.RAlgStr E D) ×'
      (∀ (A : Type u₁) [Category.{v₁} A], TwoCategory.HasCommas (SplitOpfibStr₂.{u} A)) ×'
      (∀ {A : Type u₁} [Category.{v₁} A] {B : SplitOpfibStr₂.{u} A}
        (C : DoubleDisplayed.{u, u} B.D) [p : DoubleDisplayed.SplitD2SPush C],
        {s : DoubleDisplayed.SplitD2SFib C //
            @DoubleDisplayed.SplitD2SFib.toSplitD2SPush _ _ _ _ C s = p} ≃
          DoubleDisplayed.D2SFib.RAlgStr₂ C)

/-- **Definition 31** (cartesian functors between D2SFibs): maps of D2SFibs, here over any
opcartesian functor `H`; over the identity, the morphisms of the category `D2SFibCat B`. -/
recall DoubleDisplayed.D2SFibMap {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A}
    [SplitOpfib B] {A' : Type u₄} [Category.{v₄} A'] {B' : Displayed.{v₅, u₅} A'}
    [SplitOpfib B'] {F : A ⥤ A'} (H : OpcartesianFunctor F B B') (C : DoubleDisplayed.{v₃, u₃} B)
    (C' : DoubleDisplayed.{v₆, u₆} B') [DoubleDisplayed.SplitD2SFib C]
    [DoubleDisplayed.SplitD2SFib C'] : Type _

/-- **Lemma 32**: D2SFibs pull back along opcartesian functors, and form a split fibration. -/
recall Paper.lemma32 :
    (∀ {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A} [SplitOpfib B]
        {A' : Type u₄} [Category.{v₄} A'] {B' : Displayed.{v₅, u₅} A'} [SplitOpfib B']
        {F : A ⥤ A'} (H : OpcartesianFunctor F B B') (C' : DoubleDisplayed.{v₆, u₆} B')
        [DoubleDisplayed.SplitD2SFib C'],
        DoubleDisplayed.SplitD2SFib (C'.reindex H.toDispFunctor)) ×
      DoubleDisplayed.SplitDDFib DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}

/-- **Proposition 33** (straightening–unstraightening for D2SFibs): a fibred equivalence over
`ICatStr ≃ SplitOpfibStr`, and over `ICatStr` itself, as in the paper. -/
recall Paper.proposition33 :
    DoubleDisplayed.EquivalenceOver
        Opfibration.Straightening.straighteningEquivStr.{v₂, u₂, v₁, u₁}
        DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
        DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} ×
      DoubleDisplayed.EquivalenceOver
        (Displayed.VertEquivalence.refl Opfibration.Straightening.ICatStr.{v₂, u₂, v₁, u₁})
        DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
        DoubleDisplayed.D2SFib.Straightening.D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁} ×
      DoubleDisplayed.SplitDDFib DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁} ×
      DoubleDisplayed.SplitDDFib DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}

/-- **Remark 34** (Street's two-sided fibrations): for fixed `A` and `B`, Street's split
two-sided fibrations over `A × B` are the split D2SFibs over `∫ (constCat A B)`, profunctors are
the dependent profunctors over `constCat A B`, and Street's equivalence `Prof(A, B) ≃ 2SFib(A, B)`
forms a commutative square with the straightening of D2SFibs over `constCat A B`
(`DoubleDisplayed/D2SFib/TwoSidedEquiv`). Fibred over `Cat × Cat`, the equivalence `Prof ≃ 2SFib`
commutes with the inclusions into `DProf` and `D2SFib`, over the inclusion of `Cat × Cat` into
`ICat` (`DoubleDisplayed/D2SFib/TwoSidedFibred`). -/
recall Paper.remark34 :
    (∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
        (E : Displayed.{v₃, u₃} (A × B)),
        DoubleDisplayed.SplitTwoSidedFib E ≃
          DoubleDisplayed.SplitD2SFib (DoubleDisplayed.ofProd E)) ×'
      (∀ (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B],
        Cat.of (∫ (DoubleDisplayed.constCat A B ⋙ opFunctor')).Total ≅ Cat.of (A × Bᵒᵖ)) ×'
      (∀ (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B],
        (A × Bᵒᵖ ⥤ Cat.{v₃, u₃}) ≌ DoubleDisplayed.TwoSidedFibCat.{v₃, u₃} A B) ×'
      (∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
        (P : A × Bᵒᵖ ⥤ Cat.{v₃, u₃}),
        ((DoubleDisplayed.streetEquiv A B).functor.obj P).E =
          DoubleDisplayed.twoSidedUnstraightening P) ×'
      (∀ (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B],
        (DoubleDisplayed.streetEquiv.{v₃, u₃} A B).functor ⋙
            (DoubleDisplayed.twoSidedEquiv A B).functor =
          (DoubleDisplayed.profEquiv A B).functor ⋙
            (DoubleDisplayed.D2SFib.Straightening.fiberEquiv
              (DoubleDisplayed.constCat A B)).functor) ×'
      Displayed.VertEquivalence DoubleDisplayed.Prof.{v₃, u₃, v₂, u₂, v₁, u₁}
        DoubleDisplayed.TwoSidedFibStr.{v₃, u₃, v₂, u₂, v₁, u₁} ×'
      DispFunctor.comp DoubleDisplayed.streetFunctor.{v₃, u₃, v₂, u₂, v₁, u₁}
          DoubleDisplayed.twoSidedIncl.{v₃, u₃, v₂, u₂, v₁, u₁} =
        DispFunctor.comp DoubleDisplayed.profIncl.{v₃, u₃, v₂, u₂, v₁, u₁}
          (DoubleDisplayed.DDFunctor.overTotal
            DoubleDisplayed.D2SFib.Straightening.unstraightenICat.{v₃, u₃, v₂, u₂, v₁, u₁})

/-- **Proposition 35** (twisted types): Twist, Twist-Weak, Twist-Disc and stability under
substitution. -/
recall Paper.proposition35 :
    (∀ {Γ : Cat.{u, u}} (B C : ICatLax.{u, u}.Ty Γ), twist (C⦃𝐩 (Bᵒᵖ)⦄) = (catToDisp C)⦃𝐩 B⦄) ∧
      (∀ {Γ : Cat.{u, u}} (B : IDisc.{u, u}.Ty Γ) (C : ICatLax.{u, u}.Ty (Γ ▹ DiscreteModel.op B)),
        twist (B := B.toFunctor) C = catToDisp C) ∧
      (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {B : ICatLax.{u, u}.Ty Γ}
        (C : ICatLax.{u, u}.Ty (Γ ▹ Bᵒᵖ)), (twist C)⦃𝐪(σ, B)⦄ = twist (C⦃𝐪(σ, Bᵒᵖ)⦄))

/-- **Proposition 37**: the context of the twisted Hom-type is `Γ ▹ A^→`, and its projection to
`Γ ▹ b : A ▹ a : A` is fibrewise `⟨cod, dom⟩`. -/
recall Paper.proposition37 :
    (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ),
        ((Γ ▹ A ▹ A⦃𝐩 A⦄) ▹ twist (homFunctor A) : Cat.{u, u}) ≅ Γ ▹ arrowTy A) ×'
      (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ),
        (twistHomIso A).hom ≫ codDom A = 𝐩 (twist (homFunctor A)))

/-! ## Section 4: Twisted Type Theory -/

/-- **Example 38**: `Γ ▹ a : A ⊢ Homₐ(ā, a)`, the twist of the Hom-type substituted along the
diagonal. -/
recall ComprehensionCategory.OverCat.twistedHom_eq {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ) :
    twistedHom A = (twist (homFunctor A))⦃diag A⦄

/-- **Proposition 39** (Hom-Intro): `Γ ⊢ refl_a₀ : Homₐ(ā₀, a₀)`, stable under substitution. -/
recall Paper.proposition39 :
    (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        Tm(Γ, ((twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄)⦃a₀.sec⦄)) ×'
      (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        (reflAt a₀)⦃σ⦄ = reflAt a₀⦃σ⦄)

/-- **Proposition 40** (Hom-Elim and Hom-Comp): the context `Γ ▹ b : A ▹ f : Homₐ(ā₀, b)` of the
motive, the substitution `[a₀/b, refl_a₀/f]`, the eliminator `j`, its computation rule, and its
stability under substitution. -/
recall Paper.proposition40 :
    (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        homElimCtx a₀ = (Γ ▹ A ▹ (twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄ : Cat.{u, u})) ×'
      (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        homElimR a₀ = consSec a₀.sec (reflAt a₀)) ×'
      (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} {a₀ : Tm(Γ, A)}
        (D : ICatLax.{u, u}.Ty (homElimCtx a₀)), Tm(Γ, D⦃homElimR a₀⦄) → Tm(homElimCtx a₀, D)) ×'
      (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} {a₀ : Tm(Γ, A)}
        (D : ICatLax.{u, u}.Ty (homElimCtx a₀)) (d : Tm(Γ, D⦃homElimR a₀⦄)),
        (homElim D d)⦃homElimR a₀⦄ = d) ×'
      (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} {a₀ : Tm(Γ, A)}
        (D : ICatLax.{u, u}.Ty (homElimCtx a₀)) (d : Tm(Γ, D⦃homElimR a₀⦄)),
        (homElim D d)⦃homElimCtxMap σ a₀⦄ = homElim (D⦃homElimCtxMap σ a₀⦄) d⦃σ⦄)

/-- **Proposition 41** (twisted function types): `Ā → B`, the twist of `Y → X` at the codes of `A`
and `B`, has the terms of `B` in context `Γ ▹ a : A`, naturally in `Γ`. -/
recall Paper.proposition41 :
    (∀ {Γ : Cat.{v + 1, v + 1}} (A B : Γ ⥤ Cat.{v, v}),
        funTwist A B =
          (twist (B := CatModel.U (funCtx₀ Γ)) (Π[funDom Γ] (funCod Γ)⦃𝐩 (funDom Γ)⦄))⦃consSec
            (CatModel.code B).sec (CatModel.code A)⦄) ×'
      (∀ {Γ : Cat.{v + 1, v + 1}} (A B : Γ ⥤ Cat.{v, v}),
        Tm(Γ, funTwist A B) ≃ Tm(Γ ▹ CatModel.lift A, (CatModel.lift B)⦃𝐩 (CatModel.lift A)⦄)) ×'
      (∀ {Γ Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) (A B : Γ ⥤ Cat.{v, v}),
        (funTwist A B)⦃σ⦄ = funTwist (σ.toFunctor ⋙ A) (σ.toFunctor ⋙ B)) ×'
      (∀ {Γ Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) {A B : Γ ⥤ Cat.{v, v}} (t : Tm(Γ, funTwist A B)),
        funTwistEquiv (σ.toFunctor ⋙ A) (σ.toFunctor ⋙ B) (t⦃σ⦄.castTy (funTwist_pull σ A B)) =
          (funTwistEquiv A B t)⦃𝐪(σ, CatModel.lift A)⦄)

/-- **Proposition 42** (opposites of Σ-types): `Tm(Γ, (Σ[A] B)ᵒᵖ) ≃ Σ x : Tm(Γ, Aᵒᵖ),
Tm_d(Γ, Bᵒᵖ[x̄/a])`, from an isomorphism of contexts, naturally in `Γ`. -/
recall Paper.proposition42 :
    (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ) (B : ICatLax.{u, u}.Ty (Γ ▹ A)),
        Tm(Γ, (Σ[A] B)ᵒᵖ) ≃ Σ x : Tm(Γ, Aᵒᵖ), Tm(Γ, (twist (B := Aᵒᵖ) (Bᵒᵖ))⦃x.sec⦄)) ×'
      (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ) (B : ICatLax.{u, u}.Ty (Γ ▹ A)),
        (Γ ▹ Aᵒᵖ ▹ twist (B := Aᵒᵖ) (Bᵒᵖ) : Cat.{u, u}) ≅ Γ ▹ (Σ[A] B)ᵒᵖ) ×'
      (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} {B : ICatLax.{u, u}.Ty (Γ ▹ A)}
        {Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) (t : Tm(Γ, (Σ[A] B)ᵒᵖ)),
        opFst (A := A⦃σ⦄) (B := B⦃𝐪(σ, A)⦄) t⦃σ⦄ = (opFst t)⦃σ⦄) ×'
      (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} {B : ICatLax.{u, u}.Ty (Γ ▹ A)}
        {Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) (t : Tm(Γ, (Σ[A] B)ᵒᵖ)),
        (opSnd (A := A⦃σ⦄) (B := B⦃𝐪(σ, A)⦄) t⦃σ⦄).sec ≍ ((opSnd t)⦃σ⦄).sec)

/-- **Corollary 44** (soundness of TTT): the category model of TTT₀ validates all the rules of
TTT, by the propositions above, in the contexts `Cat.{v + 1, v + 1}`. -/
recall Paper.corollary44 :
    type_of% @Paper.proposition13.{v + 1, v₁, u₁, v₃, u₃, v₄, u₄} ×'
      type_of% @Paper.proposition14.{v} ×'
      type_of% @Paper.proposition16.{v + 1} ×'
      type_of% @ComprehensionCategory.OverCat.hasPi.{v + 1} ×'
      type_of% @Paper.proposition20.{v + 1} ×'
      type_of% @Paper.proposition22.{v + 1} ×'
      type_of% @Paper.proposition35.{v + 1} ×'
      type_of% @Paper.proposition39.{v + 1} ×'
      type_of% @Paper.proposition40.{v + 1} ×'
      type_of% @Paper.proposition41.{v} ×'
      type_of% @Paper.proposition42.{v + 1} :=
  ⟨Paper.proposition13, Paper.proposition14, Paper.proposition16,
    ComprehensionCategory.OverCat.hasPi, Paper.proposition20, Paper.proposition22,
    Paper.proposition35, Paper.proposition39, Paper.proposition40, Paper.proposition41,
    Paper.proposition42⟩

/-! ## Section 5: applications -/

/-- **Proposition 45** (directed univalence and its twisted form), naturally in `Γ`. -/
recall Paper.proposition45 :
    (∀ {Γ : Cat.{v + 1, v + 1}} (A : Op' Γ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ),
        Tm(Γ, funU A B) ≃ Tm(Γ, homU A B)) ×'
      (∀ {Γ : Cat.{v + 1, v + 1}} {A : Op' Γ ⥤ Cat.{v, v}} {B : IDiscOb.{v, v} Γ}
        {Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) (t : Tm(Γ, funU A B)),
        (dunivTmEquiv A B t)⦃σ⦄.castTy (homU_pull A B σ) =
          dunivTmEquiv (Fibration.Straightening.reindex σ.toFunctor A) (SmallIDisc.pull σ B)
            (t⦃σ⦄.castTy (funU_pull A B σ))) ×'
      (∀ {Γ : Cat.{v + 1, v + 1}} (A : Γ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ),
        Tm(Γ, funTwist A B.toFunctor) ≃ Tm(Γ, twistedHomU A B)) ×'
      (∀ {Γ Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) {A : Γ ⥤ Cat.{v, v}} {B : IDiscOb.{v, v} Γ}
        (t : Tm(Γ, funTwist A B.toFunctor)),
        (twistedDunivEquiv A B t)⦃σ⦄.castTy (twistedHomU_pull σ A B) =
          twistedDunivEquiv (σ.toFunctor ⋙ A) (SmallIDisc.pull σ B)
            (t⦃σ⦄.castTy (funTwist_pull σ A B.toFunctor)))

/-- **Proposition 46** (natural transformations as terms of twisted Hom-types): for
`F G : A ⥤ B`, the terms of `a : A ⊢ Hom_B(F̄a, Ga)` are the natural transformations `F ⟶ G`. -/
recall ComprehensionCategory.OverCat.natHomEquiv {A B : Cat.{u, u}} (F G : A ⥤ B) :
    Tm(A, twistedHomAt (B := constTy A B) (Tm.ofConst F) (Tm.ofConst G)) ≃ (F ⟶ G)

/-- **Proposition 47** (natural transformations as terms in an extended context): for a type `A`
in the empty context and copresheaves `F, G : A → U_s`, the terms of `G a` in context
`a : A ▹ x : F a` are the natural transformations `⟦F⟧ ⟶ ⟦G⟧`. -/
recall ComprehensionCategory.OverCat.natPiEquiv {A : Cat.{v + 1, v + 1}}
    (F G : Tm(emptyCtx, copresheafTy emptyCtx A)) :
    Tm(emptyCtx ▹ CatModel.constTy emptyCtx A ▹ app F, (app G)⦃𝐩 (app F)⦄) ≃
      ((appDisc F).toFunctor ⟶ (appDisc G).toFunctor)

/-- **Lemma 48**: for `A` a type in the empty context, `F : A → U_s` and `a₀ : A`, the terms of
`F b` in context `Γ ▹ b : A ▹ f : Homₐ(ā₀, b)` are those of `F a₀`. -/
recall ComprehensionCategory.OverCat.yonedaEquiv {Γ : Cat.{v + 1, v + 1}} {A : Cat.{v + 1, v + 1}}
    (F : Tm(Γ, copresheafTy Γ A)) (a₀ : Tm(Γ, CatModel.constTy Γ A)) :
    Tm(homElimCtx a₀, (app F)⦃homElimCod a₀⦄) ≃ Tm(Γ, appAt F a₀)

/-- **Corollary 49** (Yoneda): the natural transformations `hom(a₀, -) ⟶ F` are the elements of
`F a₀`. -/
recall ComprehensionCategory.OverCat.yonedaCorollary {A : Cat.{v, v}} (a₀ : A) (F : A ⥤ Type v)
    : (coyoneda.obj (Opposite.op a₀) ⟶ F) ≃ F.obj a₀

/-! ## Appendix A: straightening and unstraightening for D2SFibs -/

/-- **Proposition 50**: the unstraightening of a dependent profunctor is a split D2SFib. -/
recall DoubleDisplayed.D2SFib.Straightening.Unstraightening.instSplitD2SFib {A : Type u₁}
    [Category.{v₁} A] {F : A ⥤ Cat.{v₂, u₂}} (P : (∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) :
    DoubleDisplayed.SplitD2SFib (DoubleDisplayed.D2SFib.Straightening.Unstraightening P)

/-- **Proposition 51**: unstraightening is a functor, sending morphisms of dependent profunctors
to maps of D2SFibs; here over all indexed categories at once. -/
recall DoubleDisplayed.D2SFib.Straightening.unstraighten :
    DoubleDisplayed.DDFunctor Opfibration.Straightening.unstraightenStr
      DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}

/-- **Lemma 52**: `α_! β^* f = (B(α)β)^* α_! f`, the interchange of the pushforward and pullback
on morphisms. -/
recall DoubleDisplayed.D2SFib.pushMap_pullMap {A : Type u₁} [Category.{v₁} A]
    {B : Displayed.{v₂, u₂} A} [SplitOpfib B] {C : DoubleDisplayed.{v₃, u₃} B}
    [DoubleDisplayed.SplitD2SFib C] {a a' : A} (α : a ⟶ a') {b b' : B.Ob a} (β : b ⟶[𝟙 a] b')
    {c c' : C.Fiber b'} (f : c ⟶ c') :
    DoubleDisplayed.D2SFib.pushMap α (DoubleDisplayed.D2SFib.pullMap β f) =
      DoubleDisplayed.D2SFib.pullMap (B.pushMap α β) (DoubleDisplayed.D2SFib.pushMap α f)

/-- **Proposition 53**: the straightening of a D2SFib, `(a, b) ↦ C_(a, b)`, with `(α, β)` sent to
`β^* ∘ α_!`. -/
recall DoubleDisplayed.D2SFib.Straightening.straightenObj {A : Type u₁} [Category.{v₁} A]
    {B : Displayed.{v₂, u₂} A} [SplitOpfib B] (C : DoubleDisplayed.{v₃, u₃} B)
    [DoubleDisplayed.SplitD2SFib C] : Bᵒᵖ.Total ⥤ Cat.{v₃, u₃}

/-- **Proposition 54**: straightening is a functor, sending maps of D2SFibs to morphisms of
dependent profunctors; here over all split opfibrations at once. -/
recall DoubleDisplayed.D2SFib.Straightening.straighten :
    DoubleDisplayed.DDFunctor Opfibration.Straightening.straightenStr
      DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}

section Appendix

open DoubleDisplayed.D2SFib.Straightening

/-- **Proposition 55**: the unit `P ≅ Ψ(Φ(P))` and the counit `Φ(Ψ(E)) ≅ E`, by maps of D2SFibs
inverse to each other. -/
recall Paper.proposition55 :
    (∀ {A : Type u₁} [Category.{v₁} A] {F : A ⥤ Cat.{v₂, u₂}}
        (P : (∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}),
        P ≅ straightenObj (Unstraightening P)) ×'
      (∀ {A : Cat.{v₁, u₁}} {B : SplitOpfibOb.{v₂, u₂} A}
        (E : DoubleDisplayed.D2SFibCat.{v₃, u₃} B.toDisplayed),
        DoubleDisplayed.D2SFibMap (counitStrHom B) (Unstraightening (straightenDProf E)) E.C) ×'
      (∀ {A : Cat.{v₁, u₁}} {B : SplitOpfibOb.{v₂, u₂} A}
        (E : DoubleDisplayed.D2SFibCat.{v₃, u₃} B.toDisplayed),
        DoubleDisplayed.D2SFibMap (counitStrInv B) E.C (Unstraightening (straightenDProf E))) ×'
      (∀ {A : Cat.{v₁, u₁}} {B : SplitOpfibOb.{v₂, u₂} A}
        (E : DoubleDisplayed.D2SFibCat.{v₃, u₃} B.toDisplayed),
        (counitHom E).comp (counitInv E) ≍
          DoubleDisplayed.D2SFibMap.id (Unstraightening (straightenDProf E))) ×'
      (∀ {A : Cat.{v₁, u₁}} {B : SplitOpfibOb.{v₂, u₂} A}
        (E : DoubleDisplayed.D2SFibCat.{v₃, u₃} B.toDisplayed),
        (counitInv E).comp (counitHom E) ≍ DoubleDisplayed.D2SFibMap.id E.C)

end Appendix
