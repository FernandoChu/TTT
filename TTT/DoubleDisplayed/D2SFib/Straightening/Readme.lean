import DoubleDisplayed.D2SFib.Straightening.Equivalence
import DoubleDisplayed.D2SFib.Straightening.Fiber
import DoubleDisplayed.D2SFib.Straightening.OverICat

/-!
# Straightening for D2SFibs

In this folder we compare two doubly displayed categories:

* `DProf`, the dependent profunctors, doubly displayed over `ICatStr`, the indexed categories and
  strict transformations: over a functor `F : A ⥤ Cat`, the functors
  `(∫ (F ⋙ opFunctor')).Total ⥤ Cat` from the total category of the unstraightening of its
  pointwise opposite, which is the context extension `Γ ▹ Fᵒᵖ` of the category model;
* `D2SFibStr` (`D2SFib/D2SFibStr.lean`), the split D2SFibs, doubly displayed over
  `SplitOpfibStr`, the split opfibrations and opcartesian functors: over `B`, the category
  `D2SFibCat B`.

The unstraightening `unstraighten` and the straightening `straighten` form an equivalence
`straighteningEquiv` between them, lying over the straightening–unstraightening equivalence
`ICatStr ≃ SplitOpfibStr` of split opfibrations. The fibers are in `Cat.{v₃, u₃}`, independently
of the base.

The files give its ingredients:

* `DProf`: the chosen horizontal and vertical morphisms of `(∫ (F ⋙ opFunctor')).Total`, whose
  laws are rules, the functor `totalMap τ` that a strict transformation `τ` induces between these
  categories, and the split fibration `DProf`, whose reindexing along `τ` sends `P'` to
  `totalMap τ ⋙ P'`.
* `Unstraighten`: the unstraightening `Unstraightening C` of a dependent profunctor `C` over `B`,
  a split D2SFib over `∫ B`, the map of D2SFibs over
  `τ.unstraighten` of a morphism of dependent profunctors over `τ`, and the functor
  `unstraighten : DProf ⟶ D2SFibStr`.
* `Straighten`: the straightening of a D2SFib `C` over a split opfibration `B`, the functor
  `⟨a, b⟩ ↦ C.Fiber b`, which sends a morphism `⟨α, β⟩` to `pushFunctor α ⋙ pullFunctor β`, as a
  dependent profunctor over the functor of the fibres of `B`, and the functor
  `straighten : D2SFibStr ⟶ DProf`.
* `Equivalence`: the unit `P ≅ straightenObj (Unstraightening P)`, by identity functors, the
  counit `Unstraightening (straightenDProf E) ⟶ E` over the counit of `ICatStr ≃ SplitOpfibStr`,
  by `d2sHomEquiv`, and the equivalence `straighteningEquiv`.
* `Fiber`: its restriction to the fibres over `F` and `∫ F`, an equivalence of categories
  `fiberEquiv` between the dependent profunctors over `F`, with natural transformations, and the
  D2SFibs over `∫ F` (the unit of `ICatStr ≃ SplitOpfibStr` at `F` being the identity).
* `OverICat`: the paper's form, over `ICat`: the D2SFibs indexed by functors `F : A ⥤ Cat`
  (`D2SFibICat`, the reindexing of `D2SFibStr` along the unstraightening, a split fibration), and
  the equivalence `straighteningEquivICat : DProf ≃ D2SFibICat` over the identity of `ICatStr`,
  fibred as every such equivalence (`EquivalenceOver.fibred`).

The laws of D2SFibs are rules, so the Grothendieck construction, its `D2SFib` structure and much of
the unit and counit hold by `rfl`. This is a rewrite of a development on Lean and Mathlib
`v4.30.0-rc2` whose laws were stated with `castHom`, `eqToHom` and `HEq` (commit `4b55ea2` of this
repository), at about half its size.
-/

universe v₃ u₃ v₂ u₂ v₁ u₁

open CategoryTheory Displayed

open scoped Displayed.Opfibration.Straightening

/-! ## Main results -/

/-- **Straightening–unstraightening for D2SFibs**: an equivalence between dependent profunctors over
`ICatStr` and split D2SFibs over `SplitOpfibStr`, lying over the straightening–unstraightening
equivalence `ICatStr ≃ SplitOpfibStr`. -/
recall DoubleDisplayed.D2SFib.Straightening.straighteningEquiv :
    DoubleDisplayed.EquivalenceOver
      Displayed.Opfibration.Straightening.straighteningEquivStr.{v₂, u₂, v₁, u₁}
      DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}

recall DoubleDisplayed.DProf.splitDDFib :
    DoubleDisplayed.SplitDDFib DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}

recall DoubleDisplayed.D2SFibStr.splitDDFib :
    DoubleDisplayed.SplitDDFib DoubleDisplayed.D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}

/-- **Straightening–unstraightening for D2SFibs over one indexed category `F`.** -/
recall DoubleDisplayed.D2SFib.Straightening.fiberEquiv {A : Type u₁} [Category.{v₁} A]
    (F : A ⥤ Cat.{v₂, u₂}) :
    ((∫ (F ⋙ opFunctor')).Total ⥤ Cat.{v₃, u₃}) ≌ DoubleDisplayed.D2SFibCat.{v₃, u₃} (∫ F)

/-- **Straightening–unstraightening for D2SFibs over `ICat`**, as in the paper: over the identity of
`ICatStr`. -/
recall DoubleDisplayed.D2SFib.Straightening.straighteningEquivICat :
    DoubleDisplayed.EquivalenceOver
      (Displayed.VertEquivalence.refl Displayed.ICatStr.{v₂, u₂, v₁, u₁})
      DoubleDisplayed.DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
      DoubleDisplayed.D2SFib.Straightening.D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁}

recall DoubleDisplayed.D2SFib.Straightening.D2SFibICat.splitDDFib :
    DoubleDisplayed.SplitDDFib
      DoubleDisplayed.D2SFib.Straightening.D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁}
