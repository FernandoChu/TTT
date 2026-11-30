import Displayed.Fibration.Basic
import Displayed.Fibration.CartesianFunctor
import Displayed.Fibration.Codomain
import Displayed.Fibration.DisplayedCat
import Displayed.Fibration.RAlgebra
import Displayed.Fibration.RAlgebraEquiv
import Displayed.Fibration.Sigma
import Displayed.Fibration.SplitFibLax
import Displayed.Fibration.Straightening.Readme

/-!
# Fibrations

The exact dual of `Opfibration/`, whose `Readme.lean` explains the design. The duals of
`Opfibration/RAlgebra` and `Opfibration/RAlgebraEquiv` are stated for the dual comma AWFS, which
factors through the comma objects `B/f` (`TwoCategory/Factorization/SplitFib`), and their names are
in the namespace `Displayed.Fibration`.

* `Basic`: cartesian morphisms (`IsCartesian`), displayed functors preserving them
  (`DispFunctor.PreservesCartesian`), fibred equivalences (`FibredEquivalence`), equivalences over
  the base whose functor and inverse preserve them, as every equivalence over the base does
  (`VertEquivalence.fibred`), and cloven fibrations (`Fib`), with chosen
  `pull f y` and `clift f y : pull f y ⟶[f] y`, the cartesian factorization, the transport
  `pullMap` and its functors, and split versions (`PreSplitFib`, `SplitFib`). Cleavages transfer
  along equivalences over the base.
* `CartesianFunctor`: cartesian functors, displayed functors over a functor that preserve the
  chosen cartesian lifts strictly, with identities and composites; vertical ones preserve all
  cartesian morphisms.
* `Codomain`: the cartesian morphisms of the codomain displayed category `cod C` are the pullback
  squares, so `cod C` is a fibration if `C` has chosen pullbacks.
* `DisplayedCat`: `DisplayedCat` is a split fibration over `Cat`, by reindexing. Taking total
  categories sends reindexings to pullbacks, in `CodCatEquiv/Fibration`.
* `RAlgebra`: split fibrations are algebras of the dual comma AWFS on `Cat`: the projection of a
  split fibration is an `R'`-algebra, with action `(e, x, f : e ⟶ π x) ↦ pull f x`
  (`Fibration.ralg`), the split fibration is determined by it, and cartesian functors are
  morphisms of `R'`-algebras.
* `RAlgebraEquiv`: conversely, every `R'`-algebra structure on the projection of `D` comes from a
  split fibration structure on `D`, an equivalence (`Fibration.splitFibEquiv`).
* `Sigma`: fibrations compose, and so do split fibrations.
* `SplitFibLax`: the split fibrations and displayed functors between them, a category displayed
  over `Cat`. The reindexing of a split fibration is a split fibration, so `SplitFibLax` is a
  split fibration over `Cat`.
* `Straightening/`: functors `Aᵒᵖ ⥤ Cat` and their unstraightenings, an equivalence with the split
  fibrations over `Cat` (see its `Readme.lean`).
-/

universe v₁ u₁ v₂ u₂ v₃ u₃ v u

open CategoryTheory Limits Displayed

open scoped Displayed

/-! ## Main results -/

/-- A vertical equivalence preserves cartesian morphisms. -/
recall Displayed.VertEquivalence.isCartesianMap {A : Type u₁} [Category.{v₁} A]
    {D E : Displayed A} (e : VertEquivalence D E) : e.functor.PreservesCartesian

/-- **Every equivalence over the base is a fibred equivalence.** -/
recall Displayed.VertEquivalence.fibred {A : Type u₁} [Category.{v₁} A]
    {D : Displayed.{v₂, u₂} A} {E : Displayed.{v₃, u₃} A} (e : VertEquivalence D E) :
    FibredEquivalence D E

/-- A cleavage transfers along a vertical equivalence. -/
recall Displayed.VertEquivalence.fib {A : Type u₁} [Category.{v₁} A] {D E : Displayed A}
    (e : VertEquivalence D E) [Fib D] : Fib E

/-- Split fibrations compose: for `D` over `A` and `E` over `D.Total`, the composite is a split
fibration over `A`. -/
recall Displayed.sigmaSplitFib {A : Type u₁} [Category.{v₁} A] {D : Displayed.{v₂, u₂} A}
    {E : Displayed.{v₃, u₃} D.Total} [SplitFib D] [SplitFib E] :
    SplitFib (D.sigmaDisp E)

/-- The cartesian morphisms of `cod C` are the pullback squares. -/
recall Displayed.cod.isLimitOfIsCartesian {C : Type u} [Category.{v} C] {a a' : C}
    {f : a ⟶ a'} {x : (cod C).Ob a} {y : (cod C).Ob a'} {φ : x ⟶[f] y} (H : IsCartesian φ) :
    IsLimit (cod.cone φ)

recall Displayed.cod.isCartesianOfIsLimit {C : Type u} [Category.{v} C] {a a' : C}
    {f : a ⟶ a'} {x : (cod C).Ob a} {y : (cod C).Ob a'} {φ : x ⟶[f] y}
    (P : IsLimit (cod.cone φ)) : IsCartesian φ

/-- With chosen pullbacks, `cod C` is a fibration. -/
recall Displayed.cod.fib {C : Type u} [Category.{v} C] [ChosenPullbacks C] : Fib (cod C)

/-- **Split fibrations are the algebras of the dual comma AWFS on `Cat`.** -/
recall Displayed.Fibration.splitFibEquiv {E : Cat.{u, u}} (D : Displayed.{u, u} E) :
    SplitFib D ≃ Displayed.Fibration.RAlgStr E D
