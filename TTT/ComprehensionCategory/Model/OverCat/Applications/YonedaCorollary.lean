import ComprehensionCategory.Model.OverCat.Applications.Yoneda
import ComprehensionCategory.Model.OverCat.Applications.NatPi

/-!
# The Yoneda corollary

The paper's Yoneda corollary: for a category `A`, a copresheaf `F : A → Set` and an object
`a₀ ∈ A`, the natural transformations `hom_A(a₀, -) ⟶ F` are the elements of `F a₀`
(`yonedaCorollary`). Here `A` is a small category `K : Cat.{v, v}`, so that its Hom-functor
`coyoneda.obj (op a₀) : K ⥤ Type v` and the copresheaf `P : K ⥤ Type v` have the level `v` of the
types of the universes, as Proposition `internal-nat-pi` requires (`natPiEquiv`,
`Applications/NatPi`). In the model, `K` is the category `AsSmall K` of level `v + 1`
(`smallTy K`).

As in the paper, the bijection is the chain, in the empty context `⋄` (`emptyCtx`, the category
with one object), which `yonedaCorollary` follows as a `calc`:

```
  (hom(a₀, -) ⟶ P) ≅ Nat(Hom_A(a₀, b), F b)             (natTransEquiv, appDisc_copresheafTm)
                   ≅ Tm(b : A ▹ f : Hom_A(a₀, b), F b)   (natPiEquiv, internal-nat-pi)
                   ≅ Tm(b : A ▹ᵈ f : Homₐ(ā₀, b), F b)   (cosliceIso)
                   ≅ Tm(⋄, F a₀)                         (yonedaEquiv, lem:yoneda)
                   ≅ P a₀                                (emptyCtxTmEquiv, appAtValueEquiv)
```

* `F : A → U_s` is the term of the copresheaf in the empty context (`copresheafTm P`), the
  abstraction of the code of `P`, and `a₀ : A` the constant term at `a₀` (`ptTm a₀`). Decoding the
  application of `F` gives back `P`, as a functor into discrete categories over `⋄ ▹ b : A`
  (`appDisc_copresheafTm`), only propositionally, through `piApp_piLam`. This equality is used at
  both ends of the chain.
* The natural transformations `hom(a₀, -) ⟶ P` of `Type`-valued functors are those of the functors
  into discrete categories (`typeToCat`, which is fully faithful) on `⋄ ▹ b : A`, which is
  equivalent to `K` (`ctxEquiv`). These are the natural transformations of `internal-nat-pi`, for
  the type `Hom_A(a₀, b)` of the category model in context `⋄ ▹ b : A` (`homFrom a₀`).
* The paper notes that the context `b : A ▹ f : Hom_A(a₀, b)` of `internal-nat-pi`, an extension
  of the category model, and the context `b : A ▹ᵈ f : Homₐ(ā₀, b)` of Hom-elimination, an
  extension of the displayed model, are both the coslice category `a₀/A`. They are isomorphic over
  `⋄ ▹ b : A` (`cosliceIso`): an object of either is a morphism `f : a₀ ⟶ b`, as an object of
  the discrete category `Hom_A(a₀, b)` or of the twisted Hom-type, and a morphism over `β` is a
  proof of `f ≫ β = f'`. The functors are inverse to each other by `rfl`, and the terms of `F b`
  correspond along the isomorphism (`Tm.pullIsoEquiv`).
* The terms of a type in the empty context are the objects of its value (`emptyCtxTmEquiv`), since
  the only morphism of `⋄` is the identity. The value of `F a₀` is the `AsSmall` category of the
  discrete category on `P a₀` (`appAtValueEquiv`).

`Hom_A(a₀, b)` uses `a₀` as a term of `Aᵒᵖ`, which a term of `A` is only in the empty context, where
it is constant: in a context `Γ`, `b ↦ Hom(a₀ γ, b)` is contravariant in `γ`. So the corollary is
in the empty context, as in the paper.

The lemma before the corollary takes the hypothesis `hE` of uniqueness of empty types
(`yonedaEquiv`), and so does the corollary. Through `Applications/Yoneda`, this file sees the
op-Disc rules of `Shared/OpDisc`, which do not apply to its types.
-/

universe u v

namespace ComprehensionCategory.OverCat

open CategoryTheory Opposite Displayed Displayed.Opfibration.Straightening Displayed.Discrete
  Displayed.Discrete.Straightening CatModel DiscreteModel

open scoped Displayed

/-! ## Terms along an isomorphism of contexts -/

/-- **Substitution along an isomorphism of contexts is a bijection of terms.** The type `T'` is
the substitution of `T`, by `h`, which can be checked separately. -/
def Tm.pullIsoEquiv {X Y : Cat.{u, u}} (e : Y ≅ X) (T : ICatLax.{u, u}.Ty X)
    (T' : ICatLax.{u, u}.Ty Y) (h : T⦃e.hom⦄ = T') : Tm(X, T) ≃ Tm(Y, T') where
  toFun t := (t⦃e.hom⦄).castTy h
  invFun s := (s⦃e.inv⦄).castTy ((congrArg (fun T'' => T''⦃e.inv⦄) h.symm).trans
    (congrArg (fun σ => T⦃σ⦄) e.inv_hom_id))
  left_inv t := by
    refine eq_of_heq ((Tm.castTy_heq _ _).trans ((Tm.pull_hcongr e.inv h.symm
      (Tm.castTy_heq h _)).trans ?_))
    rw [← Tm.pull_comp]
    exact (congr_arg_heq (fun σ => t⦃σ⦄) e.inv_hom_id).trans (heq_of_eq (Tm.pull_id t))
  right_inv s := by
    subst h
    have h' : T⦃e.hom⦄⦃e.inv⦄ = T := congrArg (fun σ => T⦃σ⦄) e.inv_hom_id
    refine eq_of_heq ((Tm.castTy_heq _ _).trans
      ((Tm.pull_hcongr e.hom h'.symm (Tm.castTy_heq _ s⦃e.inv⦄)).trans ?_))
    rw [← Tm.pull_comp]
    exact (congr_arg_heq (fun σ => s⦃σ⦄) e.hom_inv_id).trans (heq_of_eq (Tm.pull_id s))

/-! ## The empty context -/

/-- **The empty context** `⋄`, at level `v + 1`: the category with one object. -/
abbrev emptyCtx : Cat.{v + 1, v + 1} :=
  discrete' PUnit.{v + 2}

/-- The object of the empty context. -/
abbrev star : emptyCtx.{v} :=
  PUnit.unit

/-- The transports of a type in the empty context are identities: the only morphism of `⋄` is the
identity, and the rule `Functor.map_id` applies to it. -/
theorem emptyCtx_map_obj (X : ICatLax.{v + 1, v + 1}.Ty emptyCtx) {γ γ' : emptyCtx.{v}}
    (f : γ ⟶ γ') (x : X.obj star) : (X.map f).toFunctor.obj x = x := by
  obtain rfl : f = 𝟙 star := discrete'_hom_ext _ _
  rfl

/-- The term of a type in the empty context with value `x`. -/
def emptyCtxTm {X : ICatLax.{v + 1, v + 1}.Ty emptyCtx} (x : X.obj star) : Tm(emptyCtx, X) :=
  tmMk (fun _ => x) (fun f => eqToHom (emptyCtx_map_obj X f x)) (fun _ => eqToHom_refl _ _)
    fun f g => by
      obtain rfl : f = 𝟙 star := discrete'_hom_ext _ _
      obtain rfl : g = 𝟙 star := discrete'_hom_ext _ _
      kernel_rfl'

/-- **The terms of a type in the empty context are the objects of its value**: a term is the term
of its value, since its morphism over the identity of `⋄` is an identity, by the rule
`Functor.map_id`. -/
def emptyCtxTmEquiv (X : ICatLax.{v + 1, v + 1}.Ty emptyCtx) : Tm(emptyCtx, X) ≃ X.obj star where
  toFun t := (t.sec.toFunctor.obj star).2
  invFun := emptyCtxTm
  left_inv t := Tm.ext (Cat.Hom.ext (Functor.hext (fun _ => by kernel_rfl') fun _ _ f => by
    obtain rfl : f = 𝟙 star := discrete'_hom_ext _ _
    kernel_rfl'))
  right_inv _ := rfl

/-! ## The coslice category, twice

For a small category `K`, the type `A` of the corollary is the constant type at `AsSmall K`
(`smallTy K`), in the empty context, and `a₀` the constant term at an object of `K` (`ptTm a₀`).
The context `⋄ ▹ b : A ▹ f : Hom_A(a₀, b)` of the category model (`cosliceCtx a₀`), the extension by
the discrete categories `Hom_K(a₀, b)` (`homFrom a₀`), is the context of Hom-elimination
`homElimCtx (ptTm a₀)`, both being the coslice `a₀/K`, by inverse functors that are identities up
to the `ULift`s and `Discrete`s of the objects, and the forms of the equations `f ≫ β = f'`. -/

variable {K : Cat.{v, v}}

variable (K) in
/-- A small category `K`, as a category of level `v + 1`. -/
abbrev smallTy : Cat.{v + 1, v + 1} :=
  Cat.asSmallFunctor.{v + 1}.obj K

/-- An object of `K`, as an object of `AsSmall K`. -/
abbrev upObj (k : K) : smallTy K :=
  ⟨k⟩

variable (K) in
/-- The context `⋄ ▹ b : A`. -/
abbrev ctxA : Cat.{v + 1, v + 1} :=
  emptyCtx ▹ CatModel.constTy emptyCtx (smallTy K)

/-- **The object `a₀`, as a term of `A` in the empty context**: the constant term. -/
abbrev ptTm (a₀ : K) : Tm(emptyCtx, CatModel.constTy emptyCtx (smallTy K)) :=
  Tm.ofConst ((Functor.const emptyCtx).obj (upObj a₀))

variable (K) in
/-- The projection `(⋆, b) ↦ b` of `⋄ ▹ b : A`. -/
def ctxProj : ctxA K ⥤ smallTy K where
  obj p := p.2
  map F := F.fiber
  map_id _ := rfl
  map_comp _ _ := rfl

variable (a₀ : K)

/-- **`Hom_A(a₀, b)`**, in context `⋄ ▹ b : A`: the discrete categories `Hom_K(a₀, b)`. -/
abbrev homFrom : ctxA K ⥤ Cat.{v, v} :=
  ctxProj K ⋙ AsSmall.down ⋙ coyoneda.obj (op a₀) ⋙ typeToCat

/-- **The context `⋄ ▹ b : A ▹ f : Hom_A(a₀, b)`** of the category model. -/
abbrev cosliceCtx : Cat.{v + 1, v + 1} :=
  ctxA K ▹ CatModel.lift (homFrom a₀)

/-- The functor from `⋄ ▹ b : A ▹ f : Hom_A(a₀, b)` to the context of Hom-elimination: `f` as an
object of the twisted Hom-type, and the equation `f ≫ β = f'` of a morphism over `β` as the
equation of the twisted Hom-type. -/
def toHomElimCtx : cosliceCtx a₀ ⥤ homElimCtx (ptTm a₀) where
  obj p := ⟨p.1, (⟨(ULift.down p.2).as⟩ : upObj a₀ ⟶ p.1.2)⟩
  map F := ⟨F.base, ⟨⟨congrArg ULift.up.{v + 1} F.fiber.down.eq⟩⟩⟩
  map_id _ := homElimCtx_hom_ext _ rfl
  map_comp _ _ := homElimCtx_hom_ext _ rfl

/-- The functor from the context of Hom-elimination to `⋄ ▹ b : A ▹ f : Hom_A(a₀, b)`. -/
def ofHomElimCtx : homElimCtx (ptTm a₀) ⥤ cosliceCtx a₀ where
  obj p := ⟨p.1, ⟨⟨(p.2 : upObj a₀ ⟶ p.1.2).down⟩⟩⟩
  map k := ⟨k.base, ⟨⟨congrArg ULift.down k.fiber.down.down⟩⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The two contexts of the coslice `a₀/A` are isomorphic**, by inverse functors, by `rfl`. -/
def cosliceIso : cosliceCtx a₀ ≅ homElimCtx (ptTm a₀) where
  hom := (toHomElimCtx a₀).toCatHom
  inv := (ofHomElimCtx a₀).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The isomorphism is over `⋄ ▹ b : A`, by `rfl`. -/
theorem cosliceIso_hom_cod :
    (cosliceIso a₀).hom ≫ homElimCod (ptTm a₀) = 𝐩 (CatModel.lift (homFrom a₀)) :=
  rfl

/-! ## The corollary for a copresheaf `P : K ⥤ Type v` -/

/-- `F b`, for a term `F` of `A → U_s` in the empty context: the discrete type of level `v` in
context `⋄ ▹ b : A` decoded from the application of `F`, whose lift is `app F`, by `rfl`. -/
abbrev appDisc (F : Tm(emptyCtx, copresheafTy emptyCtx (smallTy K))) : IDiscOb.{v, v} (ctxA K) :=
  ElDisc (piApp F)

variable (P : K ⥤ Type v)

/-- The copresheaf `P` on `⋄ ▹ b : A`, as a functor into discrete categories. -/
def copresheafDisc : IDiscOb.{v, v} (ctxA K) where
  toFunctor := ctxProj K ⋙ AsSmall.down ⋙ P ⋙ typeToCat
  isDiscrete _ := Discrete.isDiscrete _

/-- **The copresheaf `P` as a term `F : A → U_s` in the empty context**: the abstraction of its
code. -/
def copresheafTm : Tm(emptyCtx, copresheafTy emptyCtx (smallTy K)) :=
  piLam (codeDisc (copresheafDisc P))

/-- Decoding the application of `F` gives back `P`, by `piApp_piLam`. -/
theorem appDisc_copresheafTm : appDisc (copresheafTm P) = copresheafDisc P :=
  (congrArg ElDisc (piApp_piLam _)).trans (ElDisc_codeDisc _)

variable (K) in
/-- The functor `k ↦ (⋆, k)` from `K` to `⋄ ▹ b : A`. -/
def ctxIncl : K ⥤ ctxA K where
  obj k := ⟨star, upObj k⟩
  map g := ⟨𝟙 star, ⟨g⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (K) in
/-- **`⋄ ▹ b : A` is equivalent to `K`**, by `k ↦ (⋆, k)` and the projection, whose composites are
the identities by `rfl`. -/
def ctxEquiv : K ≌ ctxA K :=
  CategoryTheory.Equivalence.mk (ctxIncl K) (ctxProj K ⋙ AsSmall.down)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl)

/-- `typeToCat` is fully faithful: a functor between discrete categories is its function on
objects. Given as data, rather than through Mathlib's `Full` instance, so that it computes. -/
def typeToCatFullyFaithful : typeToCat.{v}.FullyFaithful where
  preimage F := ↾fun x => (F.toFunctor.obj ⟨x⟩).as
  map_preimage _ :=
    Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Discrete.hom_eq)
  preimage_map _ := rfl

/-- **The natural transformations `hom(a₀, -) ⟶ P` are those of `Hom_A(a₀, b) ⟶ P b`**, of the
functors into discrete categories on `⋄ ▹ b : A`: `typeToCat` is fully faithful, and `⋄ ▹ b : A`
is equivalent to `K`. -/
def natTransEquiv : (coyoneda.obj (op a₀) ⟶ P) ≃ (homFrom a₀ ⟶ (copresheafDisc P).toFunctor) :=
  (typeToCatFullyFaithful.whiskeringRight K).homEquiv.trans
    (ctxEquiv K).congrLeft.fullyFaithfulFunctor.homEquiv

/-- **The value of `F a₀` is `P a₀`**: the objects of `AsSmall (P a₀)`, discrete. -/
def appAtValueEquiv : ((appAt (copresheafTm P) (ptTm a₀)).obj star : Type (v + 1)) ≃ P.obj a₀ :=
  Equiv.ulift.trans ((Equiv.cast (congrArg
    (fun G : IDiscOb.{v, v} (ctxA K) => (G.toFunctor.obj ⟨star, upObj a₀⟩ : Type v))
    (appDisc_copresheafTm P))).trans discreteEquiv)

/-- **The paper's Yoneda corollary**: for a small category `K`, a copresheaf `P : K ⥤ Type v` and
an object `a₀`, the natural transformations `hom(a₀, -) ⟶ P` are the elements of `P a₀`. As in the
paper, for the term `F : A → U_s` of `P` and the term `a₀ : A`, by `internal-nat-pi` for
`Hom_A(a₀, b)` and `F b`, and the lemma before the corollary, in the empty context. -/
def yonedaCorollary (hE : EmptyUnique.{v + 1}) : (coyoneda.obj (op a₀) ⟶ P) ≃ P.obj a₀ :=
  calc (coyoneda.obj (op a₀) ⟶ P)
      -- Natural transformations of functors into discrete categories on `⋄ ▹ b : A`.
      ≃ (homFrom a₀ ⟶ (copresheafDisc P).toFunctor) := natTransEquiv a₀ P
    -- `P` is `F b`.
    _ ≃ (homFrom a₀ ⟶ (appDisc (copresheafTm P)).toFunctor) :=
        Equiv.cast (congrArg (fun G : IDiscOb.{v, v} (ctxA K) => homFrom a₀ ⟶ G.toFunctor)
          (appDisc_copresheafTm P).symm)
    -- `internal-nat-pi`: the terms of `F b` in context `⋄ ▹ b : A ▹ f : Hom_A(a₀, b)`.
    _ ≃ Tm(cosliceCtx a₀,
          (CatModel.lift (appDisc (copresheafTm P)).toFunctor)⦃𝐩 (CatModel.lift (homFrom a₀))⦄) :=
        (natPiEquiv (homFrom a₀) (appDisc (copresheafTm P))).symm
    -- The context of Hom-elimination is the same coslice `a₀/A`.
    _ ≃ Tm(homElimCtx (ptTm a₀), (app (copresheafTm P))⦃homElimCod (ptTm a₀)⦄) :=
        (Tm.pullIsoEquiv (cosliceIso a₀) _ _ (by kernel_rfl')).symm
    -- `lem:yoneda`: the terms of `F b` in the context of Hom-elimination are those of `F a₀`.
    _ ≃ Tm(emptyCtx, appAt (copresheafTm P) (ptTm a₀)) := yonedaEquiv _ _ hE
    -- The terms in the empty context are the objects of the value.
    _ ≃ (appAt (copresheafTm P) (ptTm a₀)).obj star := emptyCtxTmEquiv _
    -- The value of `F a₀` is `P a₀`.
    _ ≃ P.obj a₀ := appAtValueEquiv a₀ P

end ComprehensionCategory.OverCat
