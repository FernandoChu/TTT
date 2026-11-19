import Papers.TTT.Statements

/-!
# Directed type theory, with a twist

The paper *Directed type theory, with a twist* (Chu, North) introduces Twisted Type Theory, whose
semantics is in the category models over `Cat`: dependent 2-sided fibrations (D2SFibs) and their
straightening give the twist of a type, from which come Hom-types with introduction, elimination
and computation rules, twisted function types, and the opposites of Σ-types, and with them a
synthetic proof of the Yoneda lemma.

This file restates the paper's numbered definitions and results, in its order, each with one
`recall`, under its number in the paper. The results that the formalization splits into several
declarations are bundled in `Papers/TTT/Statements.lean` (`Papers.TTT.proposition12`, …), with `∧`
for propositions, `×` for data and `×'` for both. A definition bundled from several definitions of
the library is recalled with its value, so that the recall names them.

* Section 2, the category models: Definitions 2, 3, 4 and 7, Remark 5, Propositions 6, 10, 11, 12,
  14, 15 and 17. The four models are `IDisc` (discrete), `ICatLax` (covariant), `ICatOpLax`
  (contravariant) and `IProf` (displayed, the lax normal functors `Aᵒᵖ → Prof` into Mathlib's
  bicategory `ProfCat`, whose 1-cells `X ⟶ Y` are the functors `X ⥤ Yᵒᵖ ⥤ Type` as in the paper),
  and those of fibrations, which the paper takes as non-split, are `DiscOpfibCat`,
  `SplitOpfibLax`, `SplitFibLax` and `DisplayedCat`, the last equivalent to `cod Cat`
  (`DisplayedCat.codEquiv`). Here reindexing in the latter is strictly functorial, so they are
  split too.
* Section 3, D2SFibs and twisted types: Example 18, Definitions 19, 20, 23 and 25, Remarks 24 and
  28, Lemma 26, Propositions 27, 29 and 31, Example 32. Example 18 and Proposition 31, on the
  context extensions by Hom-types, are in `Papers/TTT/HomContexts`. The category `ICat` of indexed
  categories and strict transformations is `ICatStr`, D2SFibs are doubly displayed over split
  opfibrations (`SplitD2SFib`), and the fibred category of D2SFibs over `ICat` is `D2SFibICat`, the
  reindexing of `D2SFibStr`, over `SplitOpfibStr ≃ ICatStr`. Proposition 27 is stated over both.
* Section 4, the rules of TTT: Propositions 33, 34, 35 and 36.
* Section 5, applications: Propositions 38, 39 and 41, Remark 40, Lemma 42 and Corollary 43.
* Appendix A, straightening for D2SFibs: Propositions 44, 45, 47, 48 and 49, and Lemma 46. Its
  last result is Proposition 27 again.

Differences from the paper:

* ◇-Swap (Proposition 10): a type in the empty context is a category `K`, which is a type of both
  the category model and the contravariant one in any context (`constTy Γ K`), with the same terms.
* Example 18 has the variables of the Hom-type in the order of the library, `b : K ▹ a : Kᵒᵖ`,
  whose contravariant variable comes last, and a type in the empty context is a category `K`, as
  for ◇-Swap. The twisted arrow category is the category of elements of the hom-functor.
* Proposition 39 is in the context `A` rather than `⋆ ▹ a : A`, and Proposition 41 holds in any
  context `Γ`, for `F : Γ ⥤ Cat` and `G` into discrete categories.
* Lemma 42 and Corollary 43 take the uniqueness of empty types as a hypothesis `hE`, and Twist-Disc
  (Proposition 29) holds through the rule op-Disc, from the axiom `emptyUnique`
  (`Logic/EmptyUniqueAxiom`).

* Remark 24 (D2SFibs are the fibrations in the 2-category of split opfibrations over `A`): a split
  fibration in a 2-category is an algebra of the dual comma AWFS, through the comma objects `B/f`
  (`TwoCategory/Factorization/SplitFib`), whose algebras in `Cat` are the split fibrations
  (`Displayed/Fibration/RAlgebraEquiv`). The split opfibrations over `A` form a 2-category
  `SplitOpfibStr₂ A` with comma objects, and for given pushforwards, the split D2SFib structures
  are the algebras on the projection to `B` (`DoubleDisplayed/D2SFib/RAlgebraEquiv`).
* Remark 28: for fixed `A` and `B`, Street's split two-sided fibrations
  over `A × B` are the split D2SFibs over `∫ (constCat A B)`, profunctors are the dependent
  profunctors over `constCat A B`, and Street's equivalence `Prof(A, B) ≃ 2SFib(A, B)` is the
  straightening of D2SFibs over `constCat A B` through these, with which it forms a commutative
  square (`DoubleDisplayed/D2SFib/TwoSidedEquiv`). Fibred over `Cat × Cat`, the equivalence
  `Prof ≃ 2SFib` commutes with the inclusions into `DProf` and `D2SFib`, over the inclusion of
  `Cat × Cat` into `ICat` (`DoubleDisplayed/D2SFib/TwoSidedFibred`).

Not restated: the notations (1, 9, 16, 21, 22, 30), Remarks 8 and 13 (comments on the literature),
and Definition 37, which gathers the rules of the results above.
-/

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

open CategoryTheory Displayed ComprehensionCategory OverCat CatModel DiscreteModel
  Opfibration.Straightening Displayed.Discrete.Straightening

open scoped Displayed Displayed.Opfibration.Straightening

/-! ## Section 2: category models of MLTT -/

/-- **Definition 2** (comprehension category): a comprehension structure on a fibration, full
comprehension categories, and split ones. -/
recall Papers.TTT.definition2 :
    ({C : Type u} → [Category.{v} C] → (D : Displayed.{v₂, u₂} C) → [Fib D] → Type _) ×'
    ({C : Type u} → [Category.{v} C] → (D : Displayed.{v₂, u₂} C) → [Fib D] →
      [Comprehension D] → Type _) ×'
    ({C : Type u} → [Category.{v} C] → (D : Displayed.{v₂, u₂} C) → Type _) :=
  ⟨@Comprehension, @FullComprehension, @SplitComprehension⟩

/-- **Definition 3** (non-split comprehension categories over `Cat`): the discrete opfibration,
split opfibration, split fibration and functor models. -/
recall Papers.TTT.definition3 :
    FullComprehension DiscOpfibCat.{u, u, u, u} × FullComprehension SplitOpfibLax.{u, u, u, u} ×
      FullComprehension SplitFibLax.{u, u, u, u} × FullComprehension DisplayedCat.{u, u, u, u}

/-- **Definition 4** (split comprehension categories over `Cat`): the four categories of indexed
categories are split fibrations over `Cat`. -/
recall Papers.TTT.definition4 :
    SplitFib IDisc.{v₂, u₂, v₁, u₁} × SplitFib ICatLax.{v₂, u₂, v₁, u₁} ×
      SplitFib Fibration.Straightening.ICatOpLax.{v₂, u₂, v₁, u₁} ×
      SplitFib Straightening.IProf.{u₂, v₁, u₁}

/-- **Remark 5**: `DispCat(A)` is isomorphic to the category of displayed categories over `A`. -/
recall Papers.TTT.remark5 :
    Straightening.straighten ⋙ᵥ Straightening.unstraighten =
        VertFunctor.id DisplayedCat.{u, u, v₁, u₁} ∧
      Straightening.unstraighten ⋙ᵥ Straightening.straighten =
        VertFunctor.id Straightening.IProf.{u, v₁, u₁}

/-- **Proposition 6** (straightening–unstraightening): fibred equivalences over `Cat`. -/
recall Papers.TTT.proposition6 :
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

/-- **Definition 7**: the discrete, covariant, contravariant and displayed category models, full
split comprehension categories whose comprehension is induced by the unstraightening. -/
recall Papers.TTT.definition7 :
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

/-- **Proposition 10**: the strict maps between the models, ◇-Swap, Lift-Intro, Lift-Elim and
Lift-Ext. -/
recall Papers.TTT.proposition10 :
    StrictComprehensionMap (𝟭 Cat.{u, u}) IDisc.{u, u, u, u} ICatLax.{u, u, u, u} ×'
      StrictComprehensionMap (𝟭 Cat.{u, u}) ICatLax.{u, u, u, u} Straightening.IProf.{u, u, u} ×'
      StrictComprehensionMap (𝟭 Cat.{u, u}) Fibration.Straightening.ICatOpLax.{u, u, u, u}
        Straightening.IProf.{u, u, u} ×'
      (∀ {Γ K : Cat.{u, u}}, Tm(Γ, CatModel.constTy Γ K) ≃ (Γ ⥤ K)) ×'
      (∀ {Γ K : Cat.{u, u}}, Tm(Γ, CatOpModel.constTy Γ K) ≃ (Γ ⥤ K)) ×'
      (∀ {C : Type u₁} [Category.{v₁} C] {D : Displayed.{v₃, u₃} C} [Fib D] [Comprehension D]
        {E : Displayed.{v₄, u₄} C} [Fib E] [Comprehension E]
        (M : StrictComprehensionMap (𝟭 C) D E) {Γ : C} {A : D.Ty Γ},
        Tm(Γ, A) ≃ Tm(Γ, M.toPre.obj A)) ×'
      (∀ {C : Type u₁} [Category.{v₁} C] {D : Displayed.{v₃, u₃} C} [Fib D] [Comprehension D]
        {E : Displayed.{v₄, u₄} C} [Fib E] [Comprehension E]
        (M : StrictComprehensionMap (𝟭 C) D E) {Γ : C} (A : D.Ty Γ),
        Γ ▹ M.toPre.obj A = Γ ▹ A)

/-- **Proposition 11** (universes): `U_s`, `U` and `Uᵒᵖ` in the category model. -/
recall Papers.TTT.proposition11 :
    HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} SmallIDisc.{v} ×'
      HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} CatModel.SmallICat.{v} ×'
      HasUniverse ICatLax.{v + 1, v + 1, v + 1, v + 1} CatOpModel.SmallICatOp.{v} ×'
      (∀ Γ : Cat.{v + 1, v + 1}, Uop Γ = CatModel.op (CatModel.U Γ))

/-- **Proposition 12** (Σ and unit types), strictly stable and strictly preserved by the strict
inclusions. -/
recall Papers.TTT.proposition12 :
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

/-- **Proposition 14** (Π-types): Π-types of the category model over the contravariant one, with
abstraction and application inverse to each other, stable under substitution. -/
recall ComprehensionCategory.OverCat.hasPi :
    HasPi Fibration.Straightening.ICatOpLax.{u, u, u, u} ICatLax.{u, u, u, u}

/-- **Proposition 15** (opposite types): op-Inv, stability under substitution, op-Disc and the
strict preservation by the inclusion of the discrete model. -/
recall Papers.TTT.proposition15 :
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

/-- **Proposition 17** (Hom-types): Hom-Form, stable under substitution and strictly preserved by
the inclusion of the discrete model, and Hom-Disc. -/
recall Papers.TTT.proposition17 :
    (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a : Tm(Γ, CatModel.op A))
        (b : Tm(Γ, A)), (homAt a b)⦃σ⦄ = homAt (A := A⦃σ⦄) a⦃σ⦄ b⦃σ⦄) ∧
      (∀ {Γ : Cat.{u, u}} {A : IDisc.{u, u}.Ty Γ} (a : Tm(Γ, DiscreteModel.op A)) (b : Tm(Γ, A)),
        homDiscAt a b = homAt (A := forgetComprehensionMap.toPre.obj A)
          (forgetComprehensionMap.tmEquiv a) (forgetComprehensionMap.tmEquiv b)) ∧
      (∀ {Γ : Cat.{u, u}} (hE : EmptyUnique.{u}) {A : IDisc.{u, u}.Ty Γ} (a b : Tm(Γ, A)),
        Tm(Γ, homDiscAt (OverCat.Tm.toOp hE a) b) → a = b)

/-! ## Section 3: dependent 2-sided fibrations and twisted types -/

/-- **Example 18**: for a category `K`, a type in the empty context, the context
`b : K ▹ a : Kᵒᵖ ▹ f : Hom_K(a, b)` is the twisted arrow category of `K`, the category of elements
of its hom-functor. -/
recall Papers.TTT.twistedArrowIso (K : Cat.{u, u}) :
    (Papers.TTT.ctx₀ ▹ Papers.TTT.closedTy K ▹
        ((Papers.TTT.closedTy K)⦃𝐩 (Papers.TTT.closedTy K)⦄)ᵒᵖ ▹
        homFunctor (Papers.TTT.closedTy K) : Cat.{u, u}) ≅
      Cat.of (Functor.hom K).Elements

/-- **Definition 19** (dependent profunctors): over `F : A ⥤ Cat`, the functors
`(∫ (F ⋙ opFunctor')).Total ⥤ Cat`, from the context extension `A ▹ Fᵒᵖ`. -/
recall DoubleDisplayed.DProf : DoubleDisplayed ICatStr.{v₂, u₂, v₁, u₁}

/-- **Definition 20** (unstraightening of dependent profunctors): a category doubly displayed over
`∫ F`. -/
recall DoubleDisplayed.D2SFib.Straightening.Unstraightening {A : Type u₁} [Category.{v₁} A]
    {F : A ⥤ Cat.{v₂, u₂}} (P : (∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) :
    DoubleDisplayed.{v₃, u₃} (∫ F)

/-- **Definition 23** (D2SFib): a split D2SFib over a split opfibration `B`. -/
recall DoubleDisplayed.SplitD2SFib {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A}
    [SplitOpfib B] (C : DoubleDisplayed.{v₃, u₃} B) : Type _

/-- **Remark 24** (D2SFibs as fibrations in a 2-category): split fibrations in `Cat` are the
algebras of the dual comma AWFS, the split opfibrations over `A` form a 2-category with comma
objects, and the split D2SFibs with given pushforwards are the algebras on the projection in it. -/
recall Papers.TTT.remark24 :
    (∀ {E : Cat.{u, u}} (D : Displayed.{u, u} E), SplitFib D ≃ Fibration.RAlgStr E D) ×'
      (∀ (A : Type u₁) [Category.{v₁} A], TwoCategory.HasCommas (SplitOpfibStr₂.{u} A)) ×'
      (∀ {A : Type u₁} [Category.{v₁} A] {B : SplitOpfibStr₂.{u} A}
        (C : DoubleDisplayed.{u, u} B.D) [p : DoubleDisplayed.SplitD2SPush C],
        {s : DoubleDisplayed.SplitD2SFib C //
            @DoubleDisplayed.SplitD2SFib.toSplitD2SPush _ _ _ _ C s = p} ≃
          DoubleDisplayed.D2SFib.RAlgStr₂ C)

/-- **Definition 25** (cartesian functors between D2SFibs): maps of D2SFibs, here over any
opcartesian functor `H`; over the identity, the morphisms of the category `D2SFibCat B`. -/
recall DoubleDisplayed.D2SFibMap {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A}
    [SplitOpfib B] {A' : Type u₄} [Category.{v₄} A'] {B' : Displayed.{v₅, u₅} A'}
    [SplitOpfib B'] {F : A ⥤ A'} (H : OpcartesianFunctor F B B') (C : DoubleDisplayed.{v₃, u₃} B)
    (C' : DoubleDisplayed.{v₆, u₆} B') [DoubleDisplayed.SplitD2SFib C]
    [DoubleDisplayed.SplitD2SFib C'] : Type _

/-- **Lemma 26**: D2SFibs pull back along opcartesian functors, and form a split fibration. -/
recall Papers.TTT.lemma26 :
    (∀ {A : Type u₁} [Category.{v₁} A] {B : Displayed.{v₂, u₂} A} [SplitOpfib B]
        {A' : Type u₄} [Category.{v₄} A'] {B' : Displayed.{v₅, u₅} A'} [SplitOpfib B']
        {F : A ⥤ A'} (H : OpcartesianFunctor F B B') (C' : DoubleDisplayed.{v₆, u₆} B')
        [DoubleDisplayed.SplitD2SFib C'],
        DoubleDisplayed.SplitD2SFib (C'.reindex H.toDispFunctor)) ×
      DoubleDisplayed.SplitDDFib DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}

/-- **Proposition 27** (straightening–unstraightening for D2SFibs): a fibred equivalence over
`ICatStr ≃ SplitOpfibStr`, and over `ICatStr` itself, as in the paper. -/
recall Papers.TTT.proposition27 :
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

/-- **Remark 28** (Street's two-sided fibrations): they are the split D2SFibs over constant
families, profunctors are the dependent profunctors over constant families, and Street's
equivalence commutes with the straightening of D2SFibs, for fixed `A` and `B` and fibred over
`Cat × Cat`. -/
recall Papers.TTT.remark28 :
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

/-- **Proposition 29** (twisted types): Twist, Twist-Weak, Twist-Disc and stability under
substitution. -/
recall Papers.TTT.proposition29 :
    (∀ {Γ : Cat.{u, u}} (B C : ICatLax.{u, u}.Ty Γ), twist (C⦃𝐩 (Bᵒᵖ)⦄) = (catToDisp C)⦃𝐩 B⦄) ∧
      (∀ {Γ : Cat.{u, u}} (B : IDisc.{u, u}.Ty Γ) (C : ICatLax.{u, u}.Ty (Γ ▹ DiscreteModel.op B)),
        twist (B := B.toFunctor) C = catToDisp C) ∧
      (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {B : ICatLax.{u, u}.Ty Γ}
        (C : ICatLax.{u, u}.Ty (Γ ▹ Bᵒᵖ)), (twist C)⦃𝐪(σ, B)⦄ = twist (C⦃𝐪(σ, Bᵒᵖ)⦄))

/-- **Proposition 31**: the context of the twisted Hom-type is `Γ ▹ A^→`, and its projection to
`Γ ▹ b : A ▹ a : A` is fibrewise `⟨cod, dom⟩`. -/
recall Papers.TTT.proposition31 :
    (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ),
        ((Γ ▹ A ▹ A⦃𝐩 A⦄) ▹ twist (homFunctor A) : Cat.{u, u}) ≅ Γ ▹ Papers.TTT.arrowTy A) ×'
      (∀ {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ),
        (Papers.TTT.twistHomIso A).hom ≫ Papers.TTT.codDom A = 𝐩 (twist (homFunctor A)))

/-- **Example 32**: `Γ ▹ a : A ⊢ Homₐ(ā, a)`, the twist of the Hom-type substituted along the
diagonal. -/
recall ComprehensionCategory.OverCat.twistedHom_eq {Γ : Cat.{u, u}} (A : ICatLax.{u, u}.Ty Γ) :
    twistedHom A = (twist (homFunctor A))⦃diag A⦄

/-- **Proposition 33** (Hom-Intro): `Γ ⊢ refl_a₀ : Homₐ(ā₀, a₀)`, stable under substitution. -/
recall Papers.TTT.proposition33 :
    (∀ {Γ : Cat.{u, u}} {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        Tm(Γ, ((twist (homFunctor A))⦃(a₀⦃𝐩 A⦄).sec⦄)⦃a₀.sec⦄)) ×'
      (∀ {Γ Δ : Cat.{u, u}} (σ : Δ ⟶ Γ) {A : ICatLax.{u, u}.Ty Γ} (a₀ : Tm(Γ, A)),
        (reflAt a₀)⦃σ⦄ = reflAt a₀⦃σ⦄)

/-- **Proposition 34** (Hom-Elim and Hom-Comp): the context `Γ ▹ b : A ▹ f : Homₐ(ā₀, b)` of the
motive, the substitution `[a₀/b, refl_a₀/f]`, the eliminator `j`, its computation rule, and its
stability under substitution. -/
recall Papers.TTT.proposition34 :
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

/-- **Proposition 35** (twisted function types): `Ā → B`, the twist of `Y → X` at the codes of `A`
and `B`, has the terms of `B` in context `Γ ▹ a : A`, naturally in `Γ`. -/
recall Papers.TTT.proposition35 :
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

/-- **Proposition 36** (opposites of Σ-types): `Tm(Γ, (Σ[A] B)ᵒᵖ) ≃ Σ x : Tm(Γ, Aᵒᵖ),
Tm_d(Γ, Bᵒᵖ[x̄/a])`, from an isomorphism of contexts, naturally in `Γ`. -/
recall Papers.TTT.proposition36 :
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

/-! ## Section 5: applications -/

/-- **Proposition 38** (directed univalence and its twisted form), naturally in `Γ`. -/
recall Papers.TTT.proposition38 :
    (∀ {Γ : Cat.{v + 1, v + 1}} (A : (↑Γ)ᵒᵖ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ),
        Tm(Γ, funU A B) ≃ Tm(Γ, homU A B)) ×'
      (∀ {Γ : Cat.{v + 1, v + 1}} {A : (↑Γ)ᵒᵖ ⥤ Cat.{v, v}} {B : IDiscOb.{v, v} Γ}
        {Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) (t : Tm(Γ, funU A B)),
        (dunivTmEquiv A B t)⦃σ⦄.castTy (homU_pull A B σ) =
          dunivTmEquiv (σ.toFunctor.op ⋙ A) (SmallIDisc.pull σ B)
            (t⦃σ⦄.castTy (funU_pull A B σ))) ×'
      (∀ {Γ : Cat.{v + 1, v + 1}} (A : Γ ⥤ Cat.{v, v}) (B : IDiscOb.{v, v} Γ),
        Tm(Γ, funTwist A B.toFunctor) ≃ Tm(Γ, twistedHomU A B)) ×'
      (∀ {Γ Δ : Cat.{v + 1, v + 1}} (σ : Δ ⟶ Γ) {A : Γ ⥤ Cat.{v, v}} {B : IDiscOb.{v, v} Γ}
        (t : Tm(Γ, funTwist A B.toFunctor)),
        (twistedDunivEquiv A B t)⦃σ⦄.castTy (twistedHomU_pull σ A B) =
          twistedDunivEquiv (σ.toFunctor ⋙ A) (SmallIDisc.pull σ B)
            (t⦃σ⦄.castTy (funTwist_pull σ A B.toFunctor)))

/-- **Proposition 39** (`internal-nat-hom`): for `F G : A ⥤ K`, the terms of
`a : A ⊢ Hom_K(F̄a, Ga)` are the natural transformations `F ⟶ G`. -/
recall ComprehensionCategory.OverCat.natHomEquiv {A K : Cat.{u, u}} (F G : A ⥤ K) :
    Tm(A, twistedHomAt (B := constTy A K) (Tm.ofConst F) (Tm.ofConst G)) ≃ (F ⟶ G)

/-- **Remark 40** (lax ends): the lifts of the diagonal through the unstraightening of a profunctor
form its lax end, which for discrete values is its end, and for `Hom_K(F-, G-)` the natural
transformations `F ⟶ G`. -/
recall Papers.TTT.remark40 :
    (∀ {A : Type u₁} [Category.{v₁} A]
        (P : (∫ (DoubleDisplayed.constCat A A ⋙ opFunctor')).Total ⥤ Cat.{v₂, u₂}),
        Cat.of (DoubleDisplayed.D2SFib.Straightening.liftDisp P).Section ≅
          Cat.of (DoubleDisplayed.D2SFib.Straightening.LaxEnd P)) ×'
      (∀ {A : Type u₁} [Category.{v₁} A]
        (P : (∫ (DoubleDisplayed.constCat A A ⋙ opFunctor')).Total ⥤ Cat.{v₂, u₂})
        [∀ x, IsDiscrete (P.obj x)],
        DoubleDisplayed.D2SFib.Straightening.LaxEnd P ≃
          DoubleDisplayed.D2SFib.Straightening.EndSet P) ×'
      (∀ {A : Type u₁} [Category.{v₁} A] {K : Type u₂} [Category.{v₂} K] (F G : A ⥤ K),
        DoubleDisplayed.D2SFib.Straightening.EndSet
          (DoubleDisplayed.D2SFib.Straightening.homProf F G) ≃ (F ⟶ G)) ×'
      (∀ {A : Type u₁} [Category.{v₁} A] {K : Type u₂} [Category.{v₂} K] (F G : A ⥤ K),
        (DoubleDisplayed.D2SFib.Straightening.liftDisp
          (DoubleDisplayed.D2SFib.Straightening.homProf F G)).Section ≃ (F ⟶ G))

/-- **Proposition 41** (`internal-nat-pi`): the terms of `G` in context `Γ ▹ x : F` are the natural
transformations `F ⟶ G`. -/
recall ComprehensionCategory.OverCat.natPiEquiv {Γ : Cat.{v + 1, v + 1}} (F : Γ ⥤ Cat.{v, v})
    (G : IDiscOb.{v, v} Γ) :
    Tm(Γ ▹ CatModel.lift F, (CatModel.lift G.toFunctor)⦃𝐩 (CatModel.lift F)⦄) ≃
      (F ⟶ G.toFunctor)

/-- **Lemma 42**: for `A` a type in the empty context, `F : A → U_s` and `a₀ : A`, the terms of
`F b` in context `Γ ▹ b : A ▹ f : Homₐ(ā₀, b)` are those of `F a₀`, if empty types are unique. -/
recall ComprehensionCategory.OverCat.yonedaEquiv {Γ : Cat.{v + 1, v + 1}} {A : Cat.{v + 1, v + 1}}
    (F : Tm(Γ, copresheafTy Γ A)) (a₀ : Tm(Γ, CatModel.constTy Γ A)) (hE : EmptyUnique.{v + 1}) :
    Tm(homElimCtx a₀, (app F)⦃homElimCod a₀⦄) ≃ Tm(Γ, appAt F a₀)

/-- **Corollary 43** (Yoneda): the natural transformations `hom(a₀, -) ⟶ P` are the elements of
`P a₀`, if empty types are unique. -/
recall ComprehensionCategory.OverCat.yonedaCorollary {K : Cat.{v, v}} (a₀ : K) (P : K ⥤ Type v)
    (hE : EmptyUnique.{v + 1}) : (coyoneda.obj (Opposite.op a₀) ⟶ P) ≃ P.obj a₀

/-! ## Appendix A: straightening and unstraightening for D2SFibs -/

/-- **Proposition 44**: the unstraightening of a dependent profunctor is a split D2SFib. -/
recall DoubleDisplayed.D2SFib.Straightening.Unstraightening.instSplitD2SFib {A : Type u₁}
    [Category.{v₁} A] {F : A ⥤ Cat.{v₂, u₂}} (P : (∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) :
    DoubleDisplayed.SplitD2SFib (DoubleDisplayed.D2SFib.Straightening.Unstraightening P)

/-- **Proposition 45**: unstraightening is a functor, sending morphisms of dependent profunctors
to maps of D2SFibs; here over all indexed categories at once. -/
recall DoubleDisplayed.D2SFib.Straightening.unstraighten :
    DoubleDisplayed.DDFunctor Opfibration.Straightening.unstraightenStr
      DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}

/-- **Lemma 46**: `α_! β^* f = (B(α)β)^* α_! f`, the interchange of the pushforward and pullback
on morphisms. -/
recall DoubleDisplayed.D2SFib.pushMap_pullMap {A : Type u₁} [Category.{v₁} A]
    {B : Displayed.{v₂, u₂} A} [SplitOpfib B] {C : DoubleDisplayed.{v₃, u₃} B}
    [DoubleDisplayed.SplitD2SFib C] {a a' : A} (α : a ⟶ a') {b b' : B.Ob a} (β : b ⟶[𝟙 a] b')
    {c c' : C.Fiber b'} (f : c ⟶ c') :
    DoubleDisplayed.D2SFib.pushMap α (DoubleDisplayed.D2SFib.pullMap β f) =
      DoubleDisplayed.D2SFib.pullMap (B.pushMap α β) (DoubleDisplayed.D2SFib.pushMap α f)

/-- **Proposition 47**: the straightening of a D2SFib, `(a, b) ↦ C_(a, b)`, with `(α, β)` sent to
`β^* ∘ α_!`. -/
recall DoubleDisplayed.D2SFib.Straightening.straightenObj {A : Type u₁} [Category.{v₁} A]
    {B : Displayed.{v₂, u₂} A} [SplitOpfib B] (C : DoubleDisplayed.{v₃, u₃} B)
    [DoubleDisplayed.SplitD2SFib C] : Bᵒᵖ.Total ⥤ Cat.{v₃, u₃}

/-- **Proposition 48**: straightening is a functor, sending maps of D2SFibs to morphisms of
dependent profunctors; here over all split opfibrations at once. -/
recall DoubleDisplayed.D2SFib.Straightening.straighten :
    DoubleDisplayed.DDFunctor Opfibration.Straightening.straightenStr
      DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}

section Appendix

open DoubleDisplayed.D2SFib.Straightening

/-- **Proposition 49**: the unit `P ≅ Ψ(Φ(P))` and the counit `Φ(Ψ(E)) ≅ E`, by maps of D2SFibs
inverse to each other. -/
recall Papers.TTT.proposition49 :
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
