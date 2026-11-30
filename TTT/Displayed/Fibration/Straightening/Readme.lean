import Displayed.Fibration.Straightening.Equivalence
import Displayed.Fibration.Straightening.Pi

/-!
# Straightening for fibrations

The dual of `Opfibration/Straightening/`. In this folder we compare two categories displayed over
`Cat`:

* `ICatOpLax`: which has as objects over a category `A` the functors `Op' A ⥤ Cat`; a morphism over
  `u : A ⟶ B` is an oplax transformation `OplaxTrans F (ICatOpLax.reindex u G)`, where `reindex u G`
  is `opFunctor'.map u ⋙ G` written out;
* `SplitFibLax` (`Fibration/SplitFibLax.lean`): an object over `A` is a displayed category over
  `A` with a split cleavage, and a morphism over `u` is any displayed functor over `u`, not
  necessarily preserving the chosen lifts.

The vertical functor `unstraighten : ICatOpLax ⟶ SplitFibLax` sends `F` to the displayed category
`∫⁻ F` whose fibre over `a` is `F a`, with morphisms `x ⟶[f] y` the morphisms
`x ⟶ F.mapOp f y`, pulling back along `F`. It is an equivalence over `Cat`,
`straighteningEquivLax`.

Here `Op' A` is the strictly involutive opposite `opFunctor'.obj A`, on the objects of `A` itself,
so that over a category that is its own opposite, such as the empty context `discrete' PUnit`, the
contravariant indexed categories are the covariant ones. A functor `F : Op' A ⥤ Cat` is applied to
the morphisms of `A` through `F.mapOp`, whose functor laws are rules (`Rules.OpFunctor`), and such
functors are built with `Functor.mkOp`, which states their laws with the identities and composites
of `A`, where the rules apply.

The files give its ingredients:

* `ICatOpLax`: lax transformations between functors `Op' A ⥤ Cat`, and the split fibration
  `ICatOpLax`, whose reindexing along `u` sends `G` to `reindex u G`.
* `Unstraighten`: the functor `unstraighten`, and the inverse of its action on morphisms. Transport
  in `∫⁻ F` along `f` is `F.mapOp f`, as a rule (`unstraightenPullMap`).
* `Straighten`: the straightening `straighten`, sending a split fibration `D` to the functor
  `Op' A ⥤ Cat` of its fibres, and a displayed functor `H` to the oplax transformation with
  components `H` and 2-cells the cartesian factorizations of the images of the chosen lifts.
* `Equivalence`: the unit, which is the identity, the counit, and the equivalence
  `straighteningEquivLax`, whose unstraightening preserves the chosen cartesian lifts
  (`unstraightenCartesian`).
* `Pi`: the dependent product `piDisp A E` along `∫⁻ A` of a displayed category `E` over its total
  category, whose objects over `γ` are the sections of `E` over the fibre `A γ`, and whose
  sections are those of `E` (`piSectionEquiv`). It has no dual in `Opfibration/Straightening/`.
  Its rules `obj_totalClift_fibreIncl` and `map_totalClift_fibreIncl` identify, for a functor `B`
  out of the total category, `B` of the two factorizations `(𝟙, A g φ') ≫ (g, 𝟙)` and
  `(g, 𝟙) ≫ (𝟙, φ')` of `(g, A g φ')`, oriented towards the chosen lift first.
-/

universe v u v₁ u₁

open CategoryTheory Displayed Displayed.Fibration.Straightening

/-! ## Main results -/

/-- **Straightening–unstraightening for split fibrations** is an equivalence over `Cat`. -/
recall Displayed.Fibration.Straightening.straighteningEquivLax :
    VertEquivalence ICatOpLax.{v, u, v₁, u₁} SplitFibLax.{v, u, v₁, u₁}

/-- The unstraightening preserves the chosen cartesian lifts. -/
recall Displayed.Fibration.Straightening.unstraightenCartesian :
    CartesianFunctor (𝟭 Cat.{v₁, u₁}) ICatOpLax.{v, u, v₁, u₁} SplitFibLax.{v, u, v₁, u₁}

recall Displayed.ICatOpLax.splitFib : SplitFib ICatOpLax.{v, u, v₁, u₁}

/-- The unstraightening `∫⁻ F` of `F : Op' A ⥤ Cat` is a split fibration. -/
recall Displayed.Fibration.Straightening.unstraightenSplitFib {A : Type u₁}
    [Category.{v₁} A] (F : Op' A ⥤ Cat.{v, u}) : SplitFib (∫⁻ F)

/-- The unstraightening is fully faithful: displayed functors from `∫⁻ F` to `∫⁻ G` over `u` are
oplax transformations `OplaxTrans F (ICatOpLax.reindex u G)`. -/
recall Displayed.Fibration.Straightening.unstraightenFullyFaithful :
    unstraighten.{v, u, v₁, u₁}.FullyFaithful

/-- The sections of the dependent product along `∫⁻ A` are those of `E`. -/
recall Displayed.Fibration.Straightening.piSectionEquiv {Γ : Cat.{u, u}} {A : Op' Γ ⥤ Cat.{u, u}}
    {E : Displayed.{u, u} (∫⁻ A).Total} : (piDisp A E).Section ≃ E.Section
