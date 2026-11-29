import ComprehensionCategory.Term
import Mathlib.CategoryTheory.Elements

/-!
# Categories with families

A category with families (Dybjer, *Internal type theory*, Definition 1) on a category `C` of
contexts is a presheaf of types `Ty : Cᵒᵖ ⥤ Type`, a presheaf of terms `Tm` on its category of
elements, and a context extension `Γ ▹ A` with a projection `p A : Γ ▹ A ⟶ Γ` and a variable
`var A : Tm(Γ ▹ A, A[p A])` that represent the pairs of a substitution and a term: for `σ : Δ ⟶ Γ`
and `t : Tm(Δ, A[σ])` there is a unique `⟨σ, t⟩ : Δ ⟶ Γ ▹ A` with `p A ∘ ⟨σ, t⟩ = σ` and
`var A[⟨σ, t⟩] = t` (`CwF`). With a terminal object of `C` for the empty context, a CwF models the
structural rules of MLTT: context extension, variables, weakening and substitution.

The category of elements of `Ty` is Mathlib's `Ty.Elements`, whose objects are the pairs of a
context `Γ` and a type `A : Ty(Γ)`, and whose morphisms `(Γ, A) ⟶ (Δ, B)` are the `σ : Δ ⟶ Γ`
with `A[σ] = B`. It is the opposite of the category of elements of the presheaf, so `Tm` is a
functor on it, `Tm : Ty.Elements ⥤ Type`, which substitutes terms along these morphisms.

A split comprehension category `D` over `C` is a CwF (`Displayed.toCwF`), whose types in context
`Γ` are the objects of `D` over `Γ` and whose terms are the sections of their projections, by
`rfl` (`toCwF_ty_obj`, `toCwF_tm_obj`):

* `Ty` substitutes along the chosen pullbacks, `σ ↦ (A ↦ A⦃σ⦄)`, and is a functor by the rules
  `pull_id` and `pull_comp` of the split fibration, by `rfl`;
* `Tm` substitutes terms, transported along the equality `A⦃σ⦄ = B` of the morphism of elements,
  and is a functor by `Tm.pull_id` and `Tm.pull_comp`;
* the context extension is that of `D`, `Γ ▹ A` with the projection `𝐩 A`, the variable is the
  diagonal `Tm.var A : Tm(Γ ▹ A, A⦃𝐩 A⦄)`, the term of `A⦃𝐩 A⦄` of the identity of `Γ ▹ A`
  (`Tm.ofLift`), and the pairing is the extension `consSec σ t`. Every `s : Δ ⟶ Γ ▹ A` is the
  extension of `s ≫ 𝐩 A` by `var A⦃s⦄` (`consSec_var_pull`), from which the other laws follow.

Conversely, CwFs are full split comprehension categories (Ahrens, Lumsdaine, North, *Comparing
semantic frameworks for dependently-sorted algebraic theories*, Propositions 39 and 41), which is
not formalized here.
-/

universe w₁ w₂ v u v₂ u₂

open CategoryTheory Opposite

namespace ComprehensionCategory

/-- **A category with families** on a category `C` of contexts (Dybjer): presheaves of types and
of terms, and a context extension `ext Γ A` with a projection and a variable, such that the
morphisms `Δ ⟶ ext Γ A` are the pairs `⟨σ, t⟩` of a morphism `σ : Δ ⟶ Γ` and a term
`t : Tm(Δ, A[σ])`. Terms form a functor on the category of elements `Ty.Elements`, whose
morphisms `(Γ, A) ⟶ (Δ, B)` are the `σ : Δ ⟶ Γ` with `A[σ] = B`. -/
structure CwF (C : Type u) [Category.{v} C] where
  /-- The presheaf of types: `Ty.obj (op Γ)` is the set of types in context `Γ`, and
  `Ty.map σ.op A` the substitution `A[σ]`. -/
  Ty : Cᵒᵖ ⥤ Type w₁
  /-- The presheaf of terms: `Tm.obj ⟨op Γ, A⟩` is the set of terms of `A` in context `Γ`. -/
  Tm : Ty.Elements ⥤ Type w₂
  /-- The context extension `Γ ▹ A`. -/
  ext (Γ : C) (A : Ty.obj (op Γ)) : C
  /-- The projection `p A : Γ ▹ A ⟶ Γ`. -/
  proj {Γ : C} (A : Ty.obj (op Γ)) : ext Γ A ⟶ Γ
  /-- The variable `var A : Tm(Γ ▹ A, A[p A])`. -/
  var {Γ : C} (A : Ty.obj (op Γ)) : Tm.obj (Ty.elementsMk (op (ext Γ A)) (Ty.map (proj A).op A))
  /-- The pairing `⟨σ, t⟩ : Δ ⟶ Γ ▹ A` of `σ : Δ ⟶ Γ` and a term `t : Tm(Δ, A[σ])`. -/
  pair {Δ Γ : C} (σ : Δ ⟶ Γ) {A : Ty.obj (op Γ)}
    (t : Tm.obj (Ty.elementsMk (op Δ) (Ty.map σ.op A))) : Δ ⟶ ext Γ A
  /-- The pairing lies over `σ`: `p A ∘ ⟨σ, t⟩ = σ`. -/
  pair_proj {Δ Γ : C} (σ : Δ ⟶ Γ) {A : Ty.obj (op Γ)}
    (t : Tm.obj (Ty.elementsMk (op Δ) (Ty.map σ.op A))) : pair σ t ≫ proj A = σ
  /-- The variable substituted along the pairing is the term: `var A[⟨σ, t⟩] = t`. -/
  var_pair {Δ Γ : C} (σ : Δ ⟶ Γ) {A : Ty.obj (op Γ)}
    (t : Tm.obj (Ty.elementsMk (op Δ) (Ty.map σ.op A))) :
    Tm.map (X := Ty.elementsMk _ _) (Y := Ty.elementsMk _ _)
      ⟨(pair σ t).op, by rw [← types_comp_apply, ← Ty.map_comp, ← op_comp, pair_proj]⟩ (var A) = t
  /-- Every morphism into `Γ ▹ A` is a pairing: `⟨p A ∘ s, var A[s]⟩ = s`. -/
  pair_eta {Δ Γ : C} {A : Ty.obj (op Γ)} (s : Δ ⟶ ext Γ A) :
    pair (s ≫ proj A) (Tm.map (X := Ty.elementsMk _ _) (Y := Ty.elementsMk _ _)
      ⟨s.op, by rw [← types_comp_apply, ← Ty.map_comp, ← op_comp]⟩ (var A)) = s

end ComprehensionCategory

namespace Displayed

open scoped Displayed

variable {C : Type u} [Category.{v} C]

/-! ## The variable -/

section Var

variable {D : Displayed.{v₂, u₂} C} [Fib D] [Comprehension D] {Γ : C}

/-- **The variable of `A`**: the term of `A⦃𝐩 A⦄` in context `Γ ▹ A` of the identity of `Γ ▹ A`,
whose section is the diagonal `Γ ▹ A ⟶ Γ ▹ A ▹ A⦃𝐩 A⦄`. -/
def Tm.var (A : D.Ty Γ) : Tm(Γ ▹ A, A⦃𝐩 A⦄) :=
  Tm.ofLift (𝐩 A) (𝟙 (Γ ▹ A)) (Category.id_comp _)

/-- The extension of `𝐩 A` by the variable is the identity of `Γ ▹ A`. -/
theorem consSec_var (A : D.Ty Γ) : consSec (𝐩 A) (Tm.var A) = 𝟙 (Γ ▹ A) :=
  congrArg Subtype.val ((Tm.liftEquiv (𝐩 A) A).right_inv ⟨𝟙 (Γ ▹ A), Category.id_comp _⟩)

end Var

section VarSplit

variable {D : Displayed.{v₂, u₂} C} [SplitComprehension D] {Δ Γ : C}

/-- **Every morphism into `Γ ▹ A` is an extension**: `s : Δ ⟶ Γ ▹ A` is the extension of
`s ≫ 𝐩 A` by the variable substituted along `s`, a term of `A⦃𝐩 A⦄⦃s⦄`, that is of
`A⦃s ≫ 𝐩 A⦄`. -/
theorem consSec_var_pull {A : D.Ty Γ} (s : Δ ⟶ Γ ▹ A) :
    consSec (s ≫ 𝐩 A) (Tm.var A)⦃s⦄ = s :=
  (Tm.pull_sec_q s (Tm.var A) =≫ 𝐪(𝐩 A, A)).trans <|
    (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (consSec_var A)).trans (Category.comp_id s))

/-- Terms of `A` at equal morphisms are heterogeneously equal if their sections are. -/
theorem Tm.heq_of_sec_heq {A : D.Ty Γ} {r r' : Δ ⟶ Γ} (hr : r = r') {x : Tm(Δ, A⦃r⦄)}
    {y : Tm(Δ, A⦃r'⦄)} (h : x.sec ≍ y.sec) : x ≍ y := by
  subst hr
  exact heq_of_eq (Tm.ext (eq_of_heq h))

/-- **The variable substituted along an extension is its term**: for `σ : Δ ⟶ Γ` and
`t : Tm(Δ, A⦃σ⦄)`, `var A⦃consSec σ t⦄`, a term of `A⦃consSec σ t ≫ 𝐩 A⦄`, is `t`, as
`consSec σ t ≫ 𝐩 A = σ`. -/
theorem Tm.var_pull_consSec (σ : Δ ⟶ Γ) {A : D.Ty Γ} (t : Tm(Δ, A⦃σ⦄)) :
    (Tm.var A)⦃consSec σ t⦄ ≍ t :=
  Tm.heq_of_sec_heq (consSec_proj σ t)
    (Tm.sec_heq_of_consSec (consSec_proj σ t) (consSec_var_pull (consSec σ t)))

end VarSplit

/-! ## The CwF of a split comprehension category -/

section CwF

variable (D : Displayed.{v₂, u₂} C) [SplitComprehension D]

/-- **The presheaf of types** of a split comprehension category: the objects over `Γ`, and the
substitution `A ↦ A⦃σ⦄`, functorial by the rules of the split fibration. -/
def tyPresheaf : Cᵒᵖ ⥤ Type u₂ where
  obj Γ := D.Ty Γ.unop
  map σ := TypeCat.ofHom fun A => A⦃σ.unop⦄
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The presheaf of terms** of a split comprehension category, on the category of elements of
its presheaf of types: the terms `Tm(Γ, A)`, and their substitution along `σ`, transported along
`A⦃σ⦄ = B`. -/
def tmPresheaf : D.tyPresheaf.Elements ⥤ Type v where
  obj X := D.Tm (Γ := X.obj.unop) X.val
  map f := TypeCat.ofHom fun t => (t⦃f.hom.unop⦄).castTy f.map_val
  map_id X := by
    refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun t => ?_))
    exact eq_of_heq ((Tm.castTy_heq (Functor.Elements.Hom.map_val (𝟙 X)) _).trans
      (heq_of_eq (Tm.pull_id t)))
  map_comp f g := by
    refine ConcreteCategory.ext (TypeCat.Fun.ext (funext fun t => ?_))
    exact eq_of_heq ((Tm.castTy_heq _ _).trans ((heq_of_eq (Tm.pull_comp _ _ t)).trans
      ((Tm.pull_hcongr _ f.map_val (Tm.castTy_heq _ _).symm).trans (Tm.castTy_heq _ _).symm)))

/-- **The CwF of a split comprehension category**: its presheaves of types and terms, its context
extension, the variable `Tm.var A` and the extension `consSec σ t` as pairing. -/
def toCwF : ComprehensionCategory.CwF.{u₂, v} C where
  Ty := D.tyPresheaf
  Tm := D.tmPresheaf
  ext Γ A := D.ext (a := Γ) A
  proj A := D.proj A
  var A := Tm.var A
  pair σ _ t := consSec σ t
  pair_proj σ _ t := consSec_proj σ t
  var_pair σ _ t := eq_of_heq ((Tm.castTy_heq _ _).trans (Tm.var_pull_consSec σ t))
  pair_eta s := consSec_var_pull s

variable {D}

/-- The types of the CwF of `D` in context `Γ` are the objects of `D` over `Γ`. -/
theorem toCwF_ty_obj (Γ : C) : D.toCwF.Ty.obj (op Γ) = D.Ty Γ :=
  rfl

/-- The substitution of types in the CwF of `D` is that of `D`. -/
theorem toCwF_ty_map {Δ Γ : C} (σ : Δ ⟶ Γ) (A : D.Ty Γ) : D.toCwF.Ty.map σ.op A = A⦃σ⦄ :=
  rfl

/-- The terms of `A` in the CwF of `D` are the sections of its projection, `Tm(Γ, A)`. -/
theorem toCwF_tm_obj {Γ : C} (A : D.Ty Γ) :
    D.toCwF.Tm.obj (D.toCwF.Ty.elementsMk (op Γ) A) = Tm(Γ, A) :=
  rfl

end CwF

end Displayed
