import DoubleDisplayed.D2SFib.Basic
import DoubleDisplayed.D2SFib.Push
import DoubleDisplayed.D2SFib.Map
import DoubleDisplayed.D2SFib.Category
import DoubleDisplayed.D2SFib.D2SFibStr
import DoubleDisplayed.D2SFib.Straightening.Readme
import DoubleDisplayed.D2SFib.TwoSided
import DoubleDisplayed.D2SFib.TwoSidedEquiv
import DoubleDisplayed.D2SFib.TwoSidedFibred
import DoubleDisplayed.D2SFib.RAlgebra
import DoubleDisplayed.D2SFib.RAlgebraEquiv

/-!
# Dependent 2-sided fibrations

In this folder we define dependent 2-sided fibrations (D2SFibs) over a split opfibration `B` over
`A`: categories doubly displayed over `B` with chosen cartesian lifts of the vertical morphisms of
`B`, chosen opcartesian lifts over those of `B`, and a strict interchange between the two. The
split ones form a category `D2SFibCat B`. Over all split opfibrations, with the opcartesian
functors between them, the split D2SFibs form a split fibration over `SplitOpfibStr`. Over all
indexed categories `F : A ⥤ Cat`, with the strict transformations between them, the dependent
profunctors, the functors from the total category of `∫ (F ⋙ opFunctor')` to `Cat`, form a split
fibration over `ICatStr`. Straightening is an equivalence between the two, over the equivalence
`ICatStr ≃ SplitOpfibStr`.

The files are:

* `Basic`: cloven (`D2SFib`), pre-split (`PreSplitD2SFib`) and split (`SplitD2SFib`) D2SFibs,
  like the (op)fibrations of `Displayed/`.
* `Push`: the split opfibration half of a D2SFib (`SplitD2SPush`), its chosen opcartesian lifts.
* `Map`: maps of D2SFibs over an opcartesian functor `H : B ⟶ B'` (`D2SFibMap`), which preserve
  the chosen lifts, and the reindexing of a D2SFib along `H`.
* `Category`: the category `D2SFibCat B` of split D2SFibs, whose morphisms are the maps of
  D2SFibs over the identity of `B`.
* `D2SFibStr`: the split D2SFibs over all split opfibrations, doubly displayed over
  `SplitOpfibStr`, a split fibration by reindexing.
* `Straightening/`: the dependent profunctors over all indexed categories, doubly displayed over
  `ICatStr`, a split fibration by precomposition (`DProf`), and the equivalence between `DProf`
  and `D2SFibStr`, over the equivalence `ICatStr ≃ SplitOpfibStr`.
* `TwoSided`: Street's split two-sided fibrations, on categories displayed over `A × B`
  (`SplitTwoSidedFib`), are the split D2SFibs over the constant family `∫ (constCat A B)`
  (`splitD2SFibEquiv`): the fibrewise cartesian lifts of a D2SFib are cartesian for the projection
  to `B`, by factoring through the opcartesian lifts first. Profunctors `A × Bᵒᵖ ⥤ Cat` are the
  dependent profunctors over `constCat A B` (`prodOpIso`), and their unstraightenings are split
  two-sided fibrations.
* `TwoSidedEquiv`: Street's equivalence between profunctors and split two-sided fibrations
  (`streetEquiv`), whose functor is Street's unstraightening of profunctors: the straightening of
  D2SFibs over `constCat A B`, through the equivalence between split two-sided fibrations and split
  D2SFibs over `∫ (constCat A B)` (`twoSidedEquiv`), with which it forms a commutative square
  (`streetEquiv_square`), on the nose.
* `TwoSidedFibred`: the same, fibred over `Cat × Cat`: the profunctors (`Prof`) and the split
  two-sided fibrations with the maps over `F × G` (`TwoSidedFibStr`) are equivalent over
  `Cat × Cat` (`streetEquivFibred`), and the equivalence commutes with the inclusions into `DProf`
  and the D2SFibs over `ICat` (`streetFunctor_comp_twoSidedIncl`).
* `RAlgebra`: D2SFibs are split fibrations in the 2-category `SplitOpfibStr₂ A` of split
  opfibrations over `A`: the total of a split D2SFib is a split opfibration over `A`, and its
  projection to `B` is an algebra of the 2-monad of the dual comma AWFS (`ralg`), whose action
  `(b, ⟨b', x⟩, β) ↦ ⟨b, pull β x⟩` determines the chosen pullbacks and cartesian lifts.
* `RAlgebraEquiv`: conversely, for given pushforwards, the split D2SFib structures are the
  algebras on the projection (`splitD2SFibEquivRAlg`), by restricting an algebra to the fibres of
  `B`, where it is a split fibration (`Displayed.Fibration.splitFibEquiv`).
-/

universe v₁ u₁ v₂ u₂ v₃ u₃ u

open CategoryTheory Displayed

open scoped Displayed.Opfibration.Straightening

/-! ## Main results -/

/-- **Street's split two-sided fibrations are the split D2SFibs over constant families.** -/
recall DoubleDisplayed.splitD2SFibEquiv {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] (E : Displayed.{v₃, u₃} (A × B)) :
    DoubleDisplayed.SplitTwoSidedFib E ≃ DoubleDisplayed.SplitD2SFib (DoubleDisplayed.ofProd E)

/-- **D2SFibs are split fibrations in the 2-category of split opfibrations**: algebras of the dual
comma AWFS on it. -/
recall DoubleDisplayed.D2SFib.ralg {A : Type u₁} [Category.{v₁} A] {B : SplitOpfibStr₂.{u} A}
    (C : DoubleDisplayed.{u, u} B.D) [DoubleDisplayed.SplitD2SFib C] :
    TwoCategory.SplitFib.RAlg (SplitOpfibStr₂.{u} A)

/-- **Profunctors are dependent profunctors over constant families**: the index category of the
dependent profunctors over `constCat A B` is `A × Bᵒᵖ`. -/
recall DoubleDisplayed.prodOpIso (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B] :
    Cat.of (∫ (DoubleDisplayed.constCat A B ⋙ opFunctor')).Total ≅ Cat.of (A × Bᵒᵖ)

/-- **Street's equivalence between profunctors and split two-sided fibrations.** -/
recall DoubleDisplayed.streetEquiv (A : Type u₁) [Category.{v₁} A] (B : Type u₂)
    [Category.{v₂} B] :
    (A × Bᵒᵖ ⥤ Cat.{v₃, u₃}) ≌ DoubleDisplayed.TwoSidedFibCat.{v₃, u₃} A B

/-- The functor of Street's equivalence is Street's unstraightening of profunctors. -/
recall DoubleDisplayed.streetEquiv_functor_obj (A : Type u₁) [Category.{v₁} A] (B : Type u₂)
    [Category.{v₂} B] (P : A × Bᵒᵖ ⥤ Cat.{v₃, u₃}) :
    ((DoubleDisplayed.streetEquiv A B).functor.obj P).E = DoubleDisplayed.twoSidedUnstraightening P

/-- **Street's equivalence commutes with the straightening of D2SFibs**, over one pair `(A, B)`. -/
recall DoubleDisplayed.streetEquiv_square (A : Type u₁) [Category.{v₁} A] (B : Type u₂)
    [Category.{v₂} B] :
    (DoubleDisplayed.streetEquiv.{v₃, u₃} A B).functor ⋙
        (DoubleDisplayed.twoSidedEquiv A B).functor =
      (DoubleDisplayed.profEquiv A B).functor ⋙
        (DoubleDisplayed.D2SFib.Straightening.fiberEquiv (DoubleDisplayed.constCat A B)).functor

/-- **D2SFibs are the fibrations in the 2-category of split opfibrations**: for given
pushforwards, the split D2SFib structures are the algebras of the dual comma AWFS on the
projection. -/
recall DoubleDisplayed.D2SFib.splitD2SFibEquivRAlg {A : Type u₁} [Category.{v₁} A]
    {B : SplitOpfibStr₂.{u} A} (C : DoubleDisplayed.{u, u} B.D)
    [p : DoubleDisplayed.SplitD2SPush C] :
    {s : DoubleDisplayed.SplitD2SFib C //
        @DoubleDisplayed.SplitD2SFib.toSplitD2SPush _ _ _ _ C s = p} ≃
      DoubleDisplayed.D2SFib.RAlgStr₂ C

/-- **Street's equivalence, fibred over `Cat × Cat`.** -/
recall DoubleDisplayed.streetEquivFibred :
    Displayed.VertEquivalence DoubleDisplayed.Prof.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.TwoSidedFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}

/-- **Street's equivalence commutes with the straightening of D2SFibs**, fibred over `Cat × Cat`. -/
recall DoubleDisplayed.streetFunctor_comp_twoSidedIncl :
    DispFunctor.comp DoubleDisplayed.streetFunctor.{v₃, u₃, v₂, u₂, v₁, u₁}
        DoubleDisplayed.twoSidedIncl.{v₃, u₃, v₂, u₂, v₁, u₁} =
      DispFunctor.comp DoubleDisplayed.profIncl.{v₃, u₃, v₂, u₂, v₁, u₁}
        (DoubleDisplayed.DDFunctor.overTotal
          DoubleDisplayed.D2SFib.Straightening.unstraightenICat.{v₃, u₃, v₂, u₂, v₁, u₁})
