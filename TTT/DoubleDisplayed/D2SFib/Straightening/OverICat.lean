import DoubleDisplayed.D2SFib.Straightening.Equivalence
import Tactic.KernelTactic

/-!
# Straightening–unstraightening for D2SFibs, over `ICat`

The paper indexes D2SFibs by functors `B : A ⥤ Cat`, and states their straightening as a fibred
equivalence over `ICat`. The library indexes them by split opfibrations (`D2SFibStr`, doubly
displayed over `SplitOpfibStr`), and `straighteningEquiv` lies over the equivalence
`ICatStr ≃ SplitOpfibStr`. This file gives the paper's form:

* `D2SFibICat`, doubly displayed over `ICatStr`: over `F : A ⥤ Cat`, the split D2SFibs over `∫ F`,
  and over a strict transformation `τ`, the maps of D2SFibs over `τ.unstraighten`. It is the
  reindexing of `D2SFibStr` along the unstraightening, by `rfl` (`D2SFibICat_eq`), and so a split
  fibration (`D2SFibICat.splitDDFib`).
* `straighteningEquivICat : DProf ≃ D2SFibICat`, an equivalence lying over the identity of
  `ICatStr` (`VertEquivalence.refl`), with functors `unstraightenICat` and `straightenICat`. Its
  unit and counit are those of `straighteningEquiv`: the unit of `ICatStr ≃ SplitOpfibStr` is the
  identity, and its counit at `∫ F`, `counitStrHom`, is the identity through the rules, so the
  components of `straighteningEquiv` have the types that this equivalence asks for, which the
  kernel checks. As every equivalence over the identity, it is fibred
  (`EquivalenceOver.fibred`, in `DoubleDisplayed/FibredEquivalence`).
-/

universe v₃ u₃ v₂ u₂ v₁ u₁

namespace DoubleDisplayed.D2SFib.Straightening

open CategoryTheory Displayed DoubleDisplayed D2SFib

open scoped Displayed DoubleDisplayed Displayed.Opfibration.Straightening

open Displayed (ICatStr StrictTrans)
open Displayed.Opfibration.Straightening (unstraightenStr)

-- The universes of the fibers only occur in the levels of `D2SFibICat` through the `max` of the
-- levels of its objects and morphisms.
set_option linter.checkUnivs false in
/-- **The fibred category of D2SFibs over `ICat`**, as in the paper: over an indexed category
`F : A ⥤ Cat`, the split D2SFibs over `∫ F`, and over a strict transformation `τ`, the maps of
D2SFibs over its unstraightening. It is the reindexing of `D2SFibStr` along the unstraightening
`ICatStr ⟶ SplitOpfibStr` (`D2SFibICat_eq`). As `D2SFibStr`, it is reducible, its fibres being the
categories `D2SFibCat (∫ F)`. -/
abbrev D2SFibICat : DoubleDisplayed ICatStr.{v₂, u₂, v₁, u₁} where
  Ob {A} (F : A ⥤ Cat.{v₂, u₂}) := D2SFibCat.{v₃, u₃} (∫ F)
  Hom {_ _ u F G} (τ : StrictTrans F (u.toFunctor ⋙ G)) E E' :=
    D2SFibMap (StrictTrans.unstraighten (u := u.toFunctor) τ) (D2SFibCat.C E) (D2SFibCat.C E')
  id E := D2SFibMap.id (D2SFibCat.C E)
  comp Φ Ψ := Φ.comp Ψ

/-- `D2SFibICat` is the reindexing of `D2SFibStr` along the unstraightening. -/
theorem D2SFibICat_eq :
    D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁} = D2SFibStr.{v₃, u₃, v₂, u₂, v₁, u₁}.reindex
      unstraightenStr.{v₂, u₂, v₁, u₁} :=
  rfl

/-- **The D2SFibs over `ICat` are a split fibration**, as the reindexing of `D2SFibStr`
(`D2SFibStr.splitDDFib`): the pullback along `τ` is that along its unstraightening. -/
instance D2SFibICat.splitDDFib : SplitDDFib D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁} :=
  reindexSplitDDFib unstraightenStr.{v₂, u₂, v₁, u₁} D2SFibStr

/-- **The unstraightening of dependent profunctors**, into the D2SFibs over `ICat`: a dependent
profunctor `P` over `F` goes to its unstraightening, and a morphism over `τ` to the map of D2SFibs
of its components. -/
def unstraightenICat :
    DDFunctor (Displayed.VertFunctor.id ICatStr.{v₂, u₂, v₁, u₁}) DProf.{v₃, u₃, v₂, u₂, v₁, u₁}
      D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁} where
  obj P := unstraightenObj P
  map {_ _ _ _ _ τ _ _} κ := unstraightenStrMap (τ := τ) κ
  map_comp _ _ := D2SFibMap.ext (DDFunctor.ext (fun _ => rfl) fun _ => HEq.rfl)

/-- **The straightening of the D2SFibs over `ICat`**: a D2SFib over `∫ F` goes to the functor of
its fibres, a dependent profunctor over `F`, and a map of D2SFibs over the unstraightening of `τ`
to the natural transformation of its fiber functors. -/
def straightenICat :
    DDFunctor (Displayed.VertFunctor.id ICatStr.{v₂, u₂, v₁, u₁})
      D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁} DProf.{v₃, u₃, v₂, u₂, v₁, u₁} where
  obj E := by kernel_exact straightenObj (D2SFibCat.C E)
  map Φ := by kernel_exact straightenStrMap Φ
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Straightening–unstraightening for D2SFibs, over `ICat`**, as in the paper: an equivalence
between the dependent profunctors and the D2SFibs, both fibred over `ICatStr`, lying over its
identity. Its unit and counit are those of `straighteningEquiv`, which lies over the equivalence
`ICatStr ≃ SplitOpfibStr`, whose unit is the identity and whose counit at `∫ F` is, through the
rules, the identity too: the types of its components are checked in the kernel. -/
def straighteningEquivICat :
    EquivalenceOver (VertEquivalence.refl ICatStr.{v₂, u₂, v₁, u₁})
      DProf.{v₃, u₃, v₂, u₂, v₁, u₁} D2SFibICat.{v₃, u₃, v₂, u₂, v₁, u₁} where
  functor := unstraightenICat
  inverse := straightenICat
  unitHom P := by kernel_exact (unitApp P).hom
  unitInv P := by kernel_exact (unitApp P).inv
  unitHom_unitInv _ := by kernel_rfl'
  unitInv_unitHom _ := by kernel_rfl'
  unitHom_naturality _ := by kernel_rfl'
  counitHom {_ F} E := by
    kernel_exact counitHom (B := unstraightenStr.obj F) E
  counitInv {_ F} E := by
    kernel_exact counitInv (B := unstraightenStr.obj F) E
  counitHom_counitInv {_ F} E := by
    kernel_exact counitHom_comp_counitInv
      (B := unstraightenStr.obj F) E
  counitInv_counitHom {_ F} E := by
    kernel_exact counitInv_comp_counitHom
      (B := unstraightenStr.obj F) E
  counitHom_naturality {_ _ u F G τ _ _} Φ := by
    kernel_exact counitHom_naturality
      (B := unstraightenStr.obj F)
      (B' := unstraightenStr.obj G)
      (H := StrictTrans.unstraighten (u := u.toFunctor) τ) Φ

end DoubleDisplayed.D2SFib.Straightening
