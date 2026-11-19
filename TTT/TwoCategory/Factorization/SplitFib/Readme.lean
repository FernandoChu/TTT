import TwoCategory.Factorization.SplitFib.Basic
import TwoCategory.Factorization.SplitFib.AWFS
import TwoCategory.Factorization.SplitFib.Cat

/-!
# The dual comma factorization

The dual of `SplitOpfib/`, named likewise after the algebras of its 2-monad. In a 2-category `B`
with comma objects, every 1-cell factors as `f = L'f ≫ R'f` through `B/f`, the comma object of
`𝟙 B` and `f`, rather than through `f/B`. This is an AWFS, the comma AWFS of the 2-category with
the 2-cells of `B` reversed. In `Cat`, the algebras
of its 2-monad `R'` are the split fibrations (`Displayed/Fibration/RAlgebraEquiv`), as those of the
comma AWFS are the split opfibrations; in the 2-category of split opfibrations over `A`
(`Displayed/Opfibration/TwoCategory`), the split D2SFibs are among them
(`DoubleDisplayed/D2SFib/RAlgebra`). The names are those of `SplitOpfib/`, in the namespace
`TwoCategory.SplitFib`, except for the AWFS itself, `splitFibAWFS` beside `splitOpfibAWFS`.

* `Basic`: the factorization, as strict 2-functors `L' R' : Arr B ⥤ Arr B`. A square
  `m : f ⟶ g` acts on comma objects by `commaMap m`, induced by the universal 2-cell of `B/f`
  whiskered with `m.right`, and the functor laws are rules.
* `AWFS`: the dual comma factorization is an AWFS (`splitFibAWFS`). `R'` is a 2-monad, with
  unit `(L'f, 𝟙)` and multiplication `(π'_f, 𝟙)`, composing the universal 2-cells of `B/R'f` and
  `B/f`; `L'` a 2-comonad, with counit `(𝟙, R'f)` and comultiplication `(𝟙, σ'_f)`, induced by the
  2-cell `τ'_f : 𝟙 ⟶ q'_f ≫ L'f`; and `(σ'_f, π'_f)` is a distributive law of `L'` over `R'`. The
  2-cells go the other way from those of `SplitOpfib/`, and the proofs are the same:
  extensionality into comma objects and `kernel_rfl`.
* `Cat`: the dual comma AWFS on `Cat.{u, u}` (`Cat.splitFibAWFS`), through
  `B/f = Comma (𝟭 B) f`, the triples `(b, a, β : b ⟶ f a)`, computed by `rfl`.
-/

open CategoryTheory

universe w v u

/-! ## Main results -/

/-- The dual comma factorization is an AWFS. -/
example {B : Type u} [TwoCategory.{w, v} B] [TwoCategory.HasCommas B] : TwoCategory.AWFS B :=
  TwoCategory.splitFibAWFS B

/-- The dual comma AWFS on `Cat`. -/
example : TwoCategory.AWFS Cat.{u, u} :=
  TwoCategory.Cat.splitFibAWFS

/-- `R'` factors `f` through `B/f`: `L'f ≫ R'f = f`. -/
recall CategoryTheory.TwoCategory.SplitFib.L_obj_hom_comp_R_obj_hom {B : Type u}
    [TwoCategory.{w, v} B] [TwoCategory.HasCommas B] (f : TwoCategory.Arr B) :
    (TwoCategory.SplitFib.L.obj f).hom ≫ (TwoCategory.SplitFib.R.obj f).hom = f.hom
