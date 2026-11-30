import Paper.Statements

/-!
# Directed type theory, with a twist

The paper *Directed type theory, with a twist* (Chu, North) introduces Twisted Type Theory, whose
semantics is in the category models over `Cat`: dependent 2-sided fibrations (D2SFibs) and their
straightening give the twist of a type, from which come Hom-types with introduction, elimination
and computation rules, twisted function types, and the opposites of Σ-types, and with them a
synthetic proof of the Yoneda lemma.

This file restates the paper's numbered definitions and results, in its order, each with one
`recall`, under its number in the paper. The results that the formalization splits into several
declarations are bundled in `Paper/Statements.lean` (`Paper.proposition16`, …), with `∧`
for propositions, `×` for data and `×'` for both. A definition bundled from several definitions of
the library is recalled with its value, so that the recall names them.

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
* Section 3, D2SFibs and twisted types: Example 23, Definitions 24, 25, 28 and 30, Remarks 29 and
  33, Lemma 31, and Propositions 32, 34 and 36. Example 23, on the context extension by a Hom-type,
  is in `Paper/HomContexts`, and Proposition 36, on that by its twist, in the library
  (`OverCat/Shared/TwistHom`), since Hom-Intro is defined through it. The category `ICat` of indexed
  categories and strict transformations is `ICatStr`, D2SFibs are doubly displayed over split
  opfibrations (`SplitD2SFib`), and the fibred category of D2SFibs over `ICat` is `D2SFibICat`, the
  reindexing of `D2SFibStr`, over `SplitOpfibStr ≃ ICatStr`. Proposition 32 is stated over both.
* Section 4, Twisted Type Theory: Example 37, Propositions 38, 39, 40 and 41, and Corollary 43,
  the soundness of TTT, which bundles the propositions that validate the rules of TTT, those of
  Sections 2 to 4, in the category model with contexts `Cat.{v + 1, v + 1}`.
* Section 5, applications: Propositions 44, 45 and 46, Lemma 47 and Corollary 48.
* Appendix A, straightening for D2SFibs: Propositions 49, 50, 52, 53 and 54, and Lemma 51. Its
  last result is Proposition 32 again.

Differences from the paper:

* ◇-Swap (Proposition 13): the paper has the fibres of the covariant and contravariant models over
  the terminal category equal. Here their objects are: the contravariant types are indexed over
  `Op' ctx₀`, which is `ctx₀` by `propext` (`ty_ctx₀_eq`, and `swapTy` is the identity across it).
  Their morphisms, lax and oplax transformations, are different structures, so the fibres are
  isomorphic (`swapFiber`, bijective on objects and fully faithful), and the context extensions are
  isomorphic over `ctx₀`, naturally (`OverCat/Shared/EmptySwap`): the transports along the morphisms
  of `ctx₀`, identities by eta, are identities only propositionally. The library also has, in any
  context `Γ`, the constant type at a category `A` in both models, with the same terms, the functors
  `Γ ⥤ A` (`CatModel.Tm.constEquiv`, `CatOpModel.Tm.constEquiv`).
* Definition 2 does not ask for a terminal object of the category of contexts. That of `Cat`, which
  interprets the empty context, is in Proposition 10.
* Remark 7: only its last sentence, that `DispCat(A)` is isomorphic to the category of displayed
  categories over `A`, is formalized. The rest compares the models with the literature.
* Example 23 has the variables of the Hom-type in the order of the library, `b : A ▹ a : Aᵒᵖ`,
  whose contravariant variable comes last, and a type in the empty context is a category `A`, as
  for ◇-Swap. The twisted arrow category is the category of elements of the hom-functor.
* Proposition 45 is in the context `A` rather than `⋆ ▹ a : A`, and Proposition 46 holds in any
  context `Γ`, for `F : Γ ⥤ Cat` and `G` into discrete categories.
* Lemma 47 and Corollary 48 take the uniqueness of empty types as a hypothesis `hE`, and Twist-Disc
  (Proposition 34) holds through the rule op-Disc, from the axiom `emptyUnique`
  (`Logic/EmptyUniqueAxiom`).

* Remark 29 (D2SFibs are the fibrations in the 2-category of split opfibrations over `A`): a split
  fibration in a 2-category is an algebra of the dual comma AWFS, through the comma objects `B/f`
  (`TwoCategory/Factorization/SplitFib`), whose algebras in `Cat` are the split fibrations
  (`Displayed/Fibration/RAlgebraEquiv`). The split opfibrations over `A` form a 2-category
  `SplitOpfibStr₂ A` with comma objects, and for given pushforwards, the split D2SFib structures
  are the algebras on the projection to `B` (`DoubleDisplayed/D2SFib/RAlgebraEquiv`).
* Remark 33: for fixed `A` and `B`, Street's split two-sided fibrations
  over `A × B` are the split D2SFibs over `∫ (constCat A B)`, profunctors are the dependent
  profunctors over `constCat A B`, and Street's equivalence `Prof(A, B) ≃ 2SFib(A, B)` is the
  straightening of D2SFibs over `constCat A B` through these, with which it forms a commutative
  square (`DoubleDisplayed/D2SFib/TwoSidedEquiv`). Fibred over `Cat × Cat`, the equivalence
  `Prof ≃ 2SFib` commutes with the inclusions into `DProf` and `D2SFib`, over the inclusion of
  `Cat × Cat` into `ICat` (`DoubleDisplayed/D2SFib/TwoSidedFibred`).

Not restated:

* the notations (1, 12, 21, 26, 27 and 35);
* the syntax: Definitions 9 and 42, of TTT₀ and TTT;
* Definition 11, which names the interpretation of Proposition 10 the category model of TTT₀ and
  says what it means for it to validate a rule;
* Remarks 15 and 18, which compare with the literature, and Remark 17, on why discrete types take
  values in discrete categories rather than sets.
-/

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

open CategoryTheory Displayed ComprehensionCategory OverCat CatModel DiscreteModel
  Opfibration.Straightening Displayed.Discrete.Straightening

open scoped Displayed Displayed.Opfibration.Straightening

/-! ## Section 2: category models of MLTT -/

/-- **Definition 2** (comprehension category): a comprehension structure on a fibration, full
comprehension categories, and split ones. -/
recall Paper.definition2 :
    ({C : Type u} → [Category.{v} C] → (D : Displayed.{v₂, u₂} C) → [Fib D] → Type _) ×'
    ({C : Type u} → [Category.{v} C] → (D : Displayed.{v₂, u₂} C) → [Fib D] →
      [Comprehension D] → Type _) ×'
    ({C : Type u} → [Category.{v} C] → (D : Displayed.{v₂, u₂} C) → Type _) :=
  ⟨@Comprehension, @FullComprehension, @SplitComprehension⟩

/-- **Definition 3** (non-split comprehension categories over `Cat`): the discrete opfibration,
split opfibration, split fibration and functor models. -/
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

/-- **Proposition 13**: the strict maps between the models; ◇-Swap, the fibres over the empty
context isomorphic, with the comprehensions agreeing on them, and ◇-Swap-Tm; Lift-Intro, Lift-Elim
and Lift-Ext. -/
recall Paper.proposition13 :
    StrictComprehensionMap (𝟭 Cat.{u, u}) IDisc.{u, u, u, u} ICatLax.{u, u, u, u} ×'
      StrictComprehensionMap (𝟭 Cat.{u, u}) ICatLax.{u, u, u, u} Straightening.IProf.{u, u, u} ×'
      StrictComprehensionMap (𝟭 Cat.{u, u}) Fibration.Straightening.ICatOpLax.{u, u, u, u}
        Straightening.IProf.{u, u, u} ×'
      (ICatLax.{u, u}.Ty ctx₀ ≃ Fibration.Straightening.ICatOpLax.{u, u}.Ty ctx₀) ×'
      (Fibration.Straightening.ICatOpLax.{u, u, u, u}.Ty ctx₀ = ICatLax.{u, u, u, u}.Ty ctx₀) ×'
      (∀ A : ICatLax.{u, u}.Ty ctx₀.{u}, swapTy A ≍ A) ×'
      swapFiber.{u}.FullyFaithful ×'
      ((∀ A : ICatLax.{u, u}.Ty ctx₀, (swapExtIso A).hom ≫ 𝐩 (swapTy A) = 𝐩 A) ∧
        ∀ {A B : ICatLax.{u, u}.Fiber ctx₀} (α : A ⟶ B),
          ICatLax.extMap α ≫ (swapExtIso B).hom =
            (swapExtIso A).hom ≫ Fibration.Straightening.ICatOpLax.extMap (swapFiber.map α)) ×'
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

/-- **Proposition 16** (Σ and unit types), strictly stable and strictly preserved by the strict
inclusions. -/
recall Paper.proposition16 :
    HasSigma IDisc.{u, u, u, u} ×' HasSigma ICatLax.{u, u, u, u} ×'
      HasSigma Fibration.Straightening.ICatOpLax.{u, u, u, u} ×'
      HasSigma Straightening.IProf.{u, u, u} ×'
      HasUnit IDisc.{u, u, u, u} ×' HasUnit ICatLax.{u, u, u, u} ×'
      HasUnit Fibration.Straightening.ICatOpLax.{u, u, u, u} ×'
      HasUnit Straightening.IProf.{u, u, u} ×'
      (forgetComprehensionMap.{u}.PreservesSigma ∧ forgetComprehensionMap.{u}.PreservesUnit ∧
        catToDispComprehensionMap.{u}.PreservesSigma ∧
        catToDispComprehensionMap.{u}.PreservesUnit ∧
        catOpToDispComprehensionMap.{u}.PreservesSigma ∧
        catOpToDispComprehensionMap.{u}.PreservesUnit)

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
      (EmptyUnique.{u} → ∀ {Γ : Cat.{u, u}} (A : IDisc.{u, u}.Ty Γ), DiscreteModel.op A = A) ∧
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
      (∀ {Γ : Cat.{u, u}} (hE : EmptyUnique.{u}) {A : IDisc.{u, u}.Ty Γ} (a b : Tm(Γ, A)),
        Tm(Γ, homDiscAt (OverCat.Tm.toOp hE a) b) → a = b)

/-! ## Section 3: dependent 2-sided fibrations and twisted types -/

/-- **Example 23**: for a category `A`, a type in the empty context, the context
`b : A ▹ a : Aᵒᵖ ▹ f : Hom_A(a, b)` is the twisted arrow category of `A`, the category of elements
of its hom-functor. -/
recall Paper.twistedArrowIso (A : Cat.{u, u}) :
    (ctx₀ ▹ Paper.closedTy A ▹
        ((Paper.closedTy A)⦃𝐩 (Paper.closedTy A)⦄)ᵒᵖ ▹
        homFunctor (Paper.closedTy A) : Cat.{u, u}) ≅
      Cat.of (Functor.hom A).Elements

/-- **Definition 24** (dependent profunctors): over `F : A ⥤ Cat`, the functors
`(∫ (F ⋙ opFunctor')).Total ⥤ Cat`, from the context extension `A ▹ Fᵒᵖ`. -/
recall DoubleDisplayed.DProf : DoubleDisplayed ICatStr.{v₂, u₂, v₁, u₁}

/-- **Definition 25** (unstraightening of dependent profunctors): a category doubly displayed over
`∫ F`. -/
recall DoubleDisplayed.D2SFib.Straightening.Unstraightening {A : Type u₁} [Category.{v₁} A]
    {F : A ⥤ Cat.{v₂, u₂}} (P : (∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) :
    DoubleDisplayed.{v₃, u₃} (∫ F)

/-- **Definition 28** (D2SFib): a split D2SFib over a split opfibration `B`. -/
recall DoubleDisplayed.SplitD2SFib {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A}
    [SplitOpfib B] (C : DoubleDisplayed.{v₃, u₃} B) : Type _

/-- **Remark 29** (D2SFibs as fibrations in a 2-category): split fibrations in `Cat` are the
algebras of the dual comma AWFS, the split opfibrations over `A` form a 2-category with comma
objects, and the split D2SFibs with given pushforwards are the algebras on the projection in it. -/
recall Paper.remark29 :
    (∀ {E : Cat.{u, u}} (D : Displayed.{u, u} E), SplitFib D ≃ Fibration.RAlgStr E D) ×'
      (∀ (A : Type u₁) [Category.{v₁} A], TwoCategory.HasCommas (SplitOpfibStr₂.{u} A)) ×'
      (∀ {A : Type u₁} [Category.{v₁} A] {B : SplitOpfibStr₂.{u} A}
        (C : DoubleDisplayed.{u, u} B.D) [p : DoubleDisplayed.SplitD2SPush C],
        {s : DoubleDisplayed.SplitD2SFib C //
            @DoubleDisplayed.SplitD2SFib.toSplitD2SPush _ _ _ _ C s = p} ≃
          DoubleDisplayed.D2SFib.RAlgStr₂ C)

/-- **Definition 30** (cartesian functors between D2SFibs): maps of D2SFibs, here over any
opcartesian functor `H`; over the identity, the morphisms of the category `D2SFibCat B`. -/
recall DoubleDisplayed.D2SFibMap {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A}
    [SplitOpfib B] {A' : Type u₄} [Category.{v₄} A'] {B' : Displayed.{v₅, u₅} A'}
    [SplitOpfib B'] {F : A ⥤ A'} (H : OpcartesianFunctor F B B') (C : DoubleDisplayed.{v₃, u₃} B)
    (C' : DoubleDisplayed.{v₆, u₆} B') [DoubleDisplayed.SplitD2SFib C]
    [DoubleDisplayed.SplitD2SFib C'] : Type _

/-- **Lemma 31**: D2SFibs pull back along opcartesian functors, and form a split fibration. -/
recall Paper.lemma31 :
    (∀ {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A} [SplitOpfib B]
        {A' : Type u₄} [Category.{v₄} A'] {B' : Displayed.{v₅, u₅} A'} [SplitOpfib B']
        {F : A ⥤ A'} (H : OpcartesianFunctor F B B') (C' : DoubleDisplayed.{v₆, u₆} B')
        [DoubleDisplayed.SplitD2SFib C'],
        DoubleDisplayed.SplitD2SFib (C'.reindex H.toDispFunctor)) ×
      DoubleDisplayed.SplitDDFib DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}

/-- **Proposition 32** (straightening–unstraightening for D2SFibs): a fibred equivalence over
`ICatStr ≃ SplitOpfibStr`, and over `ICatStr` itself, as in the paper. -/
recall Paper.proposition32 :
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

/-- **Remark 33** (Street's two-sided fibrations): they are the split D2SFibs over constant
families, profunctors are the dependent profunctors over constant families, and Street's
equivalence commutes with the straightening of D2SFibs, for fixed `A` and `B` and fibred over
`Cat × Cat`. -/
recall Paper.remark33 :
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

/-- **Proposition 34** (twisted types): Twist, Twist-Weak, Twist-Disc and stability under
substitution. -/
recall Paper.proposition34 :
    (∀ {Γ : Cat.{u, u}} (B C : ICatLax.{u, u}.Ty Γ), twist (C⦃𝐩 (Bᵒᵖ)⦄) = (catToDisp C)⦃𝐩 B⦄) ∧
      (∀ {Γ : Cat.{u, u}} (B : IDisc.{u, u}.Ty Γ) (C : ICatLax.{u, u}.Ty (Γ ▹ DiscreteModel.op B)),
        twist (B := B.toFunctor) C = catToDisp C) ∧
      (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {B : ICatLax.{u, u}.Ty Γ}
        (C : ICatLax.{u, u}.Ty (Γ ▹ Bᵒᵖ)), (twist C)⦃𝐪(σ, B)⦄ = twist (C⦃𝐪(σ, Bᵒᵖ)⦄))

/-- **Proposition 36**: the context of the twisted Hom-type is `Γ ▹ A^→`, and its projection to
`Γ ▹ b : A ▹ a : A` is fibrewise `⟨cod, dom⟩`. -/
recall Paper.proposition36 :
    (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ),
        ((Γ ▹ A ▹ A⦃𝐩 A⦄) ▹ twist (homFunctor A) : Cat.{u, u}) ≅ Γ ▹ arrowTy A) ×'
      (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ),
        (twistHomIso A).hom ≫ codDom A = 𝐩 (twist (homFunctor A)))

/-! ## Section 4: Twisted Type Theory -/

/-- **Example 37**: `Γ ▹ a : A ⊢ Homₐ(ā, a)`, the twist of the Hom-type substituted along the
diagonal. -/
recall ComprehensionCategory.OverCat.twistedHom_eq {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ) :
    twistedHom A = (twist (homFunctor A))⦃diag A⦄

/-- **Proposition 38** (Hom-Intro): `Γ ⊢ refl_a₀ : Homₐ(ā₀, a₀)`, stable under substitution. -/
recall Paper.proposition38 :
    (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        Tm(Γ, ((twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄)⦃a₀.sec⦄)) ×'
      (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        (reflAt a₀)⦃σ⦄ = reflAt a₀⦃σ⦄)

/-- **Proposition 39** (Hom-Elim and Hom-Comp): the context `Γ ▹ b : A ▹ f : Homₐ(ā₀, b)` of the
motive, the substitution `[a₀/b, refl_a₀/f]`, the eliminator `j`, its computation rule, and its
stability under substitution. -/
recall Paper.proposition39 :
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

/-- **Proposition 40** (twisted function types): `Ā → B`, the twist of `Y → X` at the codes of `A`
and `B`, has the terms of `B` in context `Γ ▹ a : A`, naturally in `Γ`. -/
recall Paper.proposition40 :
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

/-- **Proposition 41** (opposites of Σ-types): `Tm(Γ, (Σ[A] B)ᵒᵖ) ≃ Σ x : Tm(Γ, Aᵒᵖ),
Tm_d(Γ, Bᵒᵖ[x̄/a])`, from an isomorphism of contexts, naturally in `Γ`. -/
recall Paper.proposition41 :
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

/-- **Corollary 43** (soundness of TTT): the category model of TTT₀ validates all the rules of
TTT, by the propositions above, in the contexts `Cat.{v + 1, v + 1}`. -/
recall Paper.corollary43 :
    type_of% @Paper.proposition13.{v + 1, v₁, u₁, v₃, u₃, v₄, u₄} ×'
      type_of% @Paper.proposition14.{v} ×'
      type_of% @Paper.proposition16.{v + 1} ×'
      type_of% @ComprehensionCategory.OverCat.hasPi.{v + 1} ×'
      type_of% @Paper.proposition20.{v + 1} ×'
      type_of% @Paper.proposition22.{v + 1} ×'
      type_of% @Paper.proposition34.{v + 1} ×'
      type_of% @Paper.proposition38.{v + 1} ×'
      type_of% @Paper.proposition39.{v + 1} ×'
      type_of% @Paper.proposition40.{v} ×'
      type_of% @Paper.proposition41.{v + 1} :=
  ⟨Paper.proposition13, Paper.proposition14, Paper.proposition16,
    ComprehensionCategory.OverCat.hasPi, Paper.proposition20, Paper.proposition22,
    Paper.proposition34, Paper.proposition38, Paper.proposition39, Paper.proposition40,
    Paper.proposition41⟩

/-! ## Section 5: applications -/

/-- **Proposition 44** (directed univalence and its twisted form), naturally in `Γ`. -/
recall Paper.proposition44 :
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

/-- **Proposition 45** (natural transformations as terms of twisted Hom-types): for
`F G : A ⥤ B`, the terms of `a : A ⊢ Hom_B(F̄a, Ga)` are the natural transformations `F ⟶ G`. -/
recall ComprehensionCategory.OverCat.natHomEquiv {A B : Cat.{u, u}} (F G : A ⥤ B) :
    Tm(A, twistedHomAt (B := constTy A B) (Tm.ofConst F) (Tm.ofConst G)) ≃ (F ⟶ G)

/-- **Proposition 46** (natural transformations as terms in an extended context): the terms of `G`
in context `Γ ▹ x : F` are the natural transformations `F ⟶ G`. -/
recall ComprehensionCategory.OverCat.natPiEquiv {Γ : Cat.{v + 1, v + 1}} (F : Γ ⥤ Cat.{v, v})
    (G : IDiscOb.{v, v} Γ) :
    Tm(Γ ▹ CatModel.lift F, (CatModel.lift G.toFunctor)⦃𝐩 (CatModel.lift F)⦄) ≃
      (F ⟶ G.toFunctor)

/-- **Lemma 47**: for `A` a type in the empty context, `F : A → U_s` and `a₀ : A`, the terms of
`F b` in context `Γ ▹ b : A ▹ f : Homₐ(ā₀, b)` are those of `F a₀`, if empty types are unique. -/
recall ComprehensionCategory.OverCat.yonedaEquiv {Γ : Cat.{v + 1, v + 1}} {A : Cat.{v + 1, v + 1}}
    (F : Tm(Γ, copresheafTy Γ A)) (a₀ : Tm(Γ, CatModel.constTy Γ A)) (hE : EmptyUnique.{v + 1}) :
    Tm(homElimCtx a₀, (app F)⦃homElimCod a₀⦄) ≃ Tm(Γ, appAt F a₀)

/-- **Corollary 48** (Yoneda): the natural transformations `hom(a₀, -) ⟶ F` are the elements of
`F a₀`, if empty types are unique. -/
recall ComprehensionCategory.OverCat.yonedaCorollary {A : Cat.{v, v}} (a₀ : A) (F : A ⥤ Type v)
    (hE : EmptyUnique.{v + 1}) : (coyoneda.obj (Opposite.op a₀) ⟶ F) ≃ F.obj a₀

/-! ## Appendix A: straightening and unstraightening for D2SFibs -/

/-- **Proposition 49**: the unstraightening of a dependent profunctor is a split D2SFib. -/
recall DoubleDisplayed.D2SFib.Straightening.Unstraightening.instSplitD2SFib {A : Type u₁}
    [Category.{v₁} A] {F : A ⥤ Cat.{v₂, u₂}} (P : (∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) :
    DoubleDisplayed.SplitD2SFib (DoubleDisplayed.D2SFib.Straightening.Unstraightening P)

/-- **Proposition 50**: unstraightening is a functor, sending morphisms of dependent profunctors
to maps of D2SFibs; here over all indexed categories at once. -/
recall DoubleDisplayed.D2SFib.Straightening.unstraighten :
    DoubleDisplayed.DDFunctor Opfibration.Straightening.unstraightenStr
      DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}

/-- **Lemma 51**: `α_! β^* f = (B(α)β)^* α_! f`, the interchange of the pushforward and pullback
on morphisms. -/
recall DoubleDisplayed.D2SFib.pushMap_pullMap {A : Type u₁} [Category.{v₁} A]
    {B : Displayed.{v₂, u₂} A} [SplitOpfib B] {C : DoubleDisplayed.{v₃, u₃} B}
    [DoubleDisplayed.SplitD2SFib C] {a a' : A} (α : a ⟶ a') {b b' : B.Ob a} (β : b ⟶[𝟙 a] b')
    {c c' : C.Fiber b'} (f : c ⟶ c') :
    DoubleDisplayed.D2SFib.pushMap α (DoubleDisplayed.D2SFib.pullMap β f) =
      DoubleDisplayed.D2SFib.pullMap (B.pushMap α β) (DoubleDisplayed.D2SFib.pushMap α f)

/-- **Proposition 52**: the straightening of a D2SFib, `(a, b) ↦ C_(a, b)`, with `(α, β)` sent to
`β^* ∘ α_!`. -/
recall DoubleDisplayed.D2SFib.Straightening.straightenObj {A : Type u₁} [Category.{v₁} A]
    {B : Displayed.{v₂, u₂} A} [SplitOpfib B] (C : DoubleDisplayed.{v₃, u₃} B)
    [DoubleDisplayed.SplitD2SFib C] : Bᵒᵖ.Total ⥤ Cat.{v₃, u₃}

/-- **Proposition 53**: straightening is a functor, sending maps of D2SFibs to morphisms of
dependent profunctors; here over all split opfibrations at once. -/
recall DoubleDisplayed.D2SFib.Straightening.straighten :
    DoubleDisplayed.DDFunctor Opfibration.Straightening.straightenStr
      DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}

section Appendix

open DoubleDisplayed.D2SFib.Straightening

/-- **Proposition 54**: the unit `P ≅ Ψ(Φ(P))` and the counit `Φ(Ψ(E)) ≅ E`, by maps of D2SFibs
inverse to each other. -/
recall Paper.proposition54 :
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
