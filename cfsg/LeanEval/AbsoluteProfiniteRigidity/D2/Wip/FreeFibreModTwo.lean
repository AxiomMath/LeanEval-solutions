module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7PowerAbelianizationWitness
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.CategoryTheory.PathCategory.Basic

@[expose] public section

open CategoryTheory Group
open Quiver
open Submission.Section7PowerAbelianizationWitness

namespace Submission.FreeFibreModTwo

noncomputable section

universe u

/-- In an arborescence, two arrows with the same target are equal as total
arrows. -/
theorem arborescence_target_injective
    {V : Type u} [Quiver V] [Arborescence V] :
    Function.Injective (fun e : Quiver.Total V => e.right) := by
  rintro ⟨a, c, e⟩ ⟨b, d, f⟩ htarget
  dsimp only at htarget
  subst d
  let p : Path (root V) a := default
  let q : Path (root V) b := default
  have hpath : p.cons e = q.cons f := Subsingleton.elim _ _
  have hab : a = b := Path.obj_eq_of_cons_eq_cons hpath
  subst b
  have hef : e = f := eq_of_heq (Path.hom_heq_of_cons_eq_cons hpath)
  subst f
  rfl

/-- No arrow of an arborescence points into its root. -/
theorem arborescence_root_not_mem_target_range
    {V : Type u} [Quiver V] [Arborescence V] :
    root V ∉ Set.range (fun e : Quiver.Total V => e.right) := by
  rintro ⟨⟨a, b, e⟩, htarget⟩
  dsimp only at htarget
  subst b
  let p : Path (root V) a := default
  have hpath : p.cons e = (Path.nil : Path (root V) (root V)) :=
    Subsingleton.elim _ _
  exact Path.cons_ne_nil p e hpath

/-- A finite arborescence has strictly fewer total arrows than vertices. -/
theorem arborescence_total_card_lt
    {V : Type u} [Quiver V] [Arborescence V] [Finite V] :
    Nat.card (Quiver.Total V) < Nat.card V := by
  letI : Finite (Quiver.Total V) :=
    Finite.of_injective (fun e : Quiver.Total V => e.right)
      arborescence_target_injective
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype (Quiver.Total V) := Fintype.ofFinite (Quiver.Total V)
  simpa only [Fintype.card_eq_nat_card] using
    Fintype.card_lt_of_injective_of_notMem
      (fun e : Quiver.Total V => e.right)
      arborescence_target_injective
      arborescence_root_not_mem_target_range

abbrev FreeTwo := FreeGroup (Fin 2)

abbrev Cosets (K : Subgroup FreeTwo) := FreeTwo ⧸ K

@[ext]
structure SchreierVertex (K : Subgroup FreeTwo) where
  back : Cosets K

def schreierVertexEquiv (K : Subgroup FreeTwo) :
    SchreierVertex K ≃ Cosets K where
  toFun := SchreierVertex.back
  invFun := SchreierVertex.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rank-two Schreier quiver has one positively oriented edge for each
free generator leaving each coset. -/
instance (K : Subgroup FreeTwo) : Quiver (SchreierVertex K) where
  Hom a b := {i : Fin 2 // FreeGroup.of i • a.back = b.back}

def schreierGeneratorTotalEquiv (K : Subgroup FreeTwo) :
    Quiver.Total (SchreierVertex K) ≃ SchreierVertex K × Fin 2 where
  toFun e := (e.left, e.hom.1)
  invFun p :=
    { left := p.1
      right := ⟨FreeGroup.of p.2 • p.1.back⟩
      hom := ⟨p.2, rfl⟩ }
  left_inv := by
    rintro ⟨a, b, ⟨i, hi⟩⟩
    dsimp only
    have hab : (⟨FreeGroup.of i • a.back⟩ : SchreierVertex K) = b := by
      apply SchreierVertex.ext
      exact hi
    subst b
    rfl
  right_inv := by
    rintro ⟨a, i⟩
    rfl

def schreierRoot (K : Subgroup FreeTwo) : SchreierVertex K :=
  ⟨(↑(1 : FreeTwo) : Cosets K)⟩

/-- Every word gives a path from any vertex to its translate in the
symmetrized Schreier quiver. -/
theorem nonempty_schreierPath_smul (K : Subgroup FreeTwo)
    (g : FreeTwo) (a : SchreierVertex K) :
    Nonempty (@Path (Symmetrify (SchreierVertex K)) _ a
      ⟨g • a.back⟩) := by
  induction g using FreeGroup.induction_on generalizing a with
  | one =>
      simpa using
        (show Nonempty (@Path (Symmetrify (SchreierVertex K)) _ a a) from
          ⟨Path.nil⟩)
  | of i =>
      exact ⟨Path.nil.cons (Sum.inl ⟨i, rfl⟩)⟩
  | inv_of i _ =>
      let b : SchreierVertex K := ⟨(FreeGroup.of i)⁻¹ • a.back⟩
      have e : @Quiver.Hom (SchreierVertex K) _ b a := by
        refine ⟨i, ?_⟩
        simp [b, smul_smul]
      exact ⟨Path.nil.cons (Sum.inr e)⟩
  | mul x y hx hy =>
      obtain ⟨py⟩ := hy a
      obtain ⟨px⟩ := hx (⟨y • a.back⟩ : SchreierVertex K)
      simpa only [mul_smul] using (show Nonempty _ from ⟨py.comp px⟩)

noncomputable instance schreierRootedConnected (K : Subgroup FreeTwo) :
    RootedConnected
      (show Symmetrify (SchreierVertex K) from schreierRoot K) := by
  constructor
  intro b
  obtain ⟨g, hg⟩ :=
    MulAction.IsPretransitive.exists_smul_eq
      (M := FreeTwo) (α := Cosets K)
      (schreierRoot K).back b.back
  have hb : (⟨g • (schreierRoot K).back⟩ : SchreierVertex K) = b := by
    apply SchreierVertex.ext
    exact hg
  rw [← hb]
  exact nonempty_schreierPath_smul K g (schreierRoot K)

/-- A canonical spanning arborescence in the symmetrized Schreier graph. -/
def schreierTree (K : Subgroup FreeTwo) :
    WideSubquiver (Symmetrify (SchreierVertex K)) :=
  geodesicSubtree
    (show Symmetrify (SchreierVertex K) from schreierRoot K)

abbrev SchreierMarkedEdges (K : Subgroup FreeTwo) :
    Set (Quiver.Total (SchreierVertex K)) :=
  wideSubquiverEquivSetTotal
    (wideSubquiverSymmetrify (schreierTree K))

abbrev SchreierFreeEdges (K : Subgroup FreeTwo) :
    Set (Quiver.Total (SchreierVertex K)) :=
  (SchreierMarkedEdges K)ᶜ

/-- Forget the orientation of an arrow in the symmetrized spanning tree. -/
def treeArrowToMarked (K : Subgroup FreeTwo) :
    Quiver.Total (schreierTree K) → SchreierMarkedEdges K := by
  rintro ⟨a, b, ⟨hpos | hneg, he⟩⟩
  · exact ⟨⟨a, b, hpos⟩, Or.inl he⟩
  · exact ⟨⟨b, a, hneg⟩, Or.inr he⟩

theorem treeArrowToMarked_surjective (K : Subgroup FreeTwo) :
    Function.Surjective (treeArrowToMarked K) := by
  rintro ⟨⟨a, b, e⟩, he⟩
  rcases he with he | he
  · refine ⟨⟨a, b, ⟨Sum.inl e, he⟩⟩, ?_⟩
    rfl
  · refine ⟨⟨b, a, ⟨Sum.inr e, he⟩⟩, ?_⟩
    rfl

/-- A proper finite-index subgroup of the rank-two free group has at least
three independent non-tree Schreier edges. -/
theorem three_le_schreierFreeEdges_card (K : Subgroup FreeTwo)
    [K.FiniteIndex] (hproper : K ≠ ⊤) :
    3 ≤ Nat.card (SchreierFreeEdges K) := by
  letI : Finite (Cosets K) := inferInstance
  letI : Finite (SchreierVertex K) :=
    Finite.of_injective (schreierVertexEquiv K)
      (schreierVertexEquiv K).injective
  letI : Finite (Quiver.Total (SchreierVertex K)) :=
    Finite.of_injective (schreierGeneratorTotalEquiv K)
      (schreierGeneratorTotalEquiv K).injective
  letI : Arborescence (schreierTree K) := by
    unfold schreierTree
    infer_instance
  letI : Finite (schreierTree K) := by
    change Finite (SchreierVertex K)
    infer_instance
  letI : Finite (Quiver.Total (schreierTree K)) :=
    Finite.of_injective
      (fun e : Quiver.Total (schreierTree K) => e.right)
      arborescence_target_injective
  have hmarked_le_tree :
      Nat.card (SchreierMarkedEdges K) ≤
        Nat.card (Quiver.Total (schreierTree K)) :=
    Nat.card_le_card_of_surjective (treeArrowToMarked K)
      (treeArrowToMarked_surjective K)
  have htree_lt :
      Nat.card (Quiver.Total (schreierTree K)) <
        Nat.card (SchreierVertex K) := by
    have h := arborescence_total_card_lt (V := schreierTree K)
    let eVertex : schreierTree K ≃ SchreierVertex K :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rwa [Nat.card_congr eVertex] at h
  have hvertex : Nat.card (SchreierVertex K) = K.index := by
    calc
      Nat.card (SchreierVertex K) = Nat.card (Cosets K) :=
        Nat.card_congr (schreierVertexEquiv K)
      _ = K.index := K.index_eq_card.symm
  have hmarked_lt : Nat.card (SchreierMarkedEdges K) < K.index := by
    rw [← hvertex]
    exact lt_of_le_of_lt hmarked_le_tree htree_lt
  have htotal :
      Nat.card (Quiver.Total (SchreierVertex K)) = K.index * 2 := by
    calc
      Nat.card (Quiver.Total (SchreierVertex K)) =
          Nat.card (SchreierVertex K × Fin 2) :=
        Nat.card_congr (schreierGeneratorTotalEquiv K)
      _ = Nat.card (SchreierVertex K) * Nat.card (Fin 2) :=
        Nat.card_prod _ _
      _ = K.index * 2 := by rw [hvertex, Nat.card_fin]
  have hpartition :=
    Set.ncard_add_ncard_compl (SchreierMarkedEdges K)
  have hsum :
      Nat.card (SchreierMarkedEdges K) +
          Nat.card (SchreierFreeEdges K) = K.index * 2 := by
    simpa only [Nat.card_coe_set_eq, htotal] using hpartition
  have hindex : 2 ≤ K.index := by
    exact Subgroup.one_lt_index_of_ne_top hproper
  omega

/-! The same Schreier graph, now expressed as Mathlib's action groupoid.  This
form lets us use the explicit Nielsen--Schreier basis indexed by non-tree
edges. -/

open IsFreeGroupoid

abbrev SchreierAction (K : Subgroup FreeTwo) :=
  ActionCategory FreeTwo (Cosets K)

abbrev SchreierActionGenerators (K : Subgroup FreeTwo) :=
  IsFreeGroupoid.Generators (SchreierAction K)

abbrev schreierActionRoot (K : Subgroup FreeTwo) :
    SchreierActionGenerators K :=
  show SchreierAction K from
    (ActionCategory.objEquiv FreeTwo (Cosets K))
      (↑(1 : FreeTwo) : Cosets K)

noncomputable instance schreierActionRootedConnected
    (K : Subgroup FreeTwo) :
    RootedConnected
      (show Symmetrify (SchreierActionGenerators K) from
        schreierActionRoot K) := by
  constructor
  intro b
  apply IsFreeGroupoid.path_nonempty_of_hom
  obtain ⟨g, hg⟩ :=
    MulAction.IsPretransitive.exists_smul_eq
      (M := FreeTwo) (α := Cosets K)
      (schreierActionRoot K).back
      (show SchreierAction K from b).back
  exact ⟨⟨g, hg⟩⟩

def schreierActionTree (K : Subgroup FreeTwo) :
    WideSubquiver (Symmetrify (SchreierActionGenerators K)) :=
  geodesicSubtree (schreierActionRoot K)

noncomputable instance schreierActionTreeArborescence
    (K : Subgroup FreeTwo) : Arborescence (schreierActionTree K) := by
  unfold schreierActionTree
  exact geodesicArborescence
    (show Symmetrify (SchreierActionGenerators K) from
      schreierActionRoot K)

def schreierActionTarget (K : Subgroup FreeTwo)
    (a : SchreierActionGenerators K)
    (i : IsFreeGroup.Generators FreeTwo) :
    SchreierActionGenerators K :=
  show SchreierAction K from
    (ActionCategory.objEquiv FreeTwo (Cosets K))
      (IsFreeGroup.of i • (show SchreierAction K from a).back)

def schreierActionTotalEquiv (K : Subgroup FreeTwo) :
    Quiver.Total (SchreierActionGenerators K) ≃
      SchreierActionGenerators K × IsFreeGroup.Generators FreeTwo where
  toFun e := (e.left, e.hom.1)
  invFun p :=
    { left := p.1
      right := schreierActionTarget K p.1 p.2
      hom := ⟨p.2, rfl⟩ }
  left_inv := by
    rintro ⟨a, b, ⟨i, hi⟩⟩
    dsimp only
    have hab : schreierActionTarget K a i = b := by
      apply (ActionCategory.objEquiv FreeTwo (Cosets K)).symm.injective
      exact hi
    subst b
    rfl
  right_inv := by
    rintro ⟨a, i⟩
    rfl

abbrev SchreierActionMarkedEdges (K : Subgroup FreeTwo) :
    Set (Quiver.Total (SchreierActionGenerators K)) :=
  wideSubquiverEquivSetTotal
    (wideSubquiverSymmetrify (schreierActionTree K))

abbrev SchreierActionFreeEdges (K : Subgroup FreeTwo) :
    Set (Quiver.Total (SchreierActionGenerators K)) :=
  (SchreierActionMarkedEdges K)ᶜ

def actionTreeArrowToMarked (K : Subgroup FreeTwo) :
    Quiver.Total (schreierActionTree K) →
      SchreierActionMarkedEdges K := by
  rintro ⟨a, b, ⟨hpos | hneg, he⟩⟩
  · exact ⟨⟨a, b, hpos⟩, Or.inl he⟩
  · exact ⟨⟨b, a, hneg⟩, Or.inr he⟩

theorem actionTreeArrowToMarked_surjective (K : Subgroup FreeTwo) :
    Function.Surjective (actionTreeArrowToMarked K) := by
  rintro ⟨⟨a, b, e⟩, he⟩
  rcases he with he | he
  · refine ⟨⟨a, b, ⟨Sum.inl e, he⟩⟩, ?_⟩
    rfl
  · refine ⟨⟨b, a, ⟨Sum.inr e, he⟩⟩, ?_⟩
    rfl

def freeTwoGeneratorEquiv :
    IsFreeGroup.Generators FreeTwo ≃ Fin 2 :=
  Equiv.ofFreeGroupEquiv (IsFreeGroup.toFreeGroup FreeTwo).symm

theorem three_le_schreierActionFreeEdges_card
    (K : Subgroup FreeTwo) [K.FiniteIndex] (hproper : K ≠ ⊤) :
    3 ≤ Nat.card (SchreierActionFreeEdges K) := by
  letI : Finite (Cosets K) := inferInstance
  letI : Finite (SchreierAction K) :=
    Finite.of_injective
      (ActionCategory.objEquiv FreeTwo (Cosets K)).symm
      (ActionCategory.objEquiv FreeTwo (Cosets K)).symm.injective
  letI : Finite (SchreierActionGenerators K) := by
    change Finite (SchreierAction K)
    infer_instance
  letI : Finite (IsFreeGroup.Generators FreeTwo) :=
    Finite.of_injective freeTwoGeneratorEquiv
      freeTwoGeneratorEquiv.injective
  letI : Finite (Quiver.Total (SchreierActionGenerators K)) :=
    Finite.of_injective (schreierActionTotalEquiv K)
      (schreierActionTotalEquiv K).injective
  letI : Arborescence (schreierActionTree K) := by
    unfold schreierActionTree
    exact geodesicArborescence
      (show Symmetrify (SchreierActionGenerators K) from
        schreierActionRoot K)
  letI : Finite (schreierActionTree K) := by
    change Finite (SchreierActionGenerators K)
    infer_instance
  letI : Finite (Quiver.Total (schreierActionTree K)) :=
    Finite.of_injective
      (fun e : Quiver.Total (schreierActionTree K) => e.right)
      arborescence_target_injective
  have hmarked_le_tree :
      Nat.card (SchreierActionMarkedEdges K) ≤
        Nat.card (Quiver.Total (schreierActionTree K)) :=
    Nat.card_le_card_of_surjective (actionTreeArrowToMarked K)
      (actionTreeArrowToMarked_surjective K)
  have htree_lt :
      Nat.card (Quiver.Total (schreierActionTree K)) <
        Nat.card (SchreierActionGenerators K) := by
    have h := arborescence_total_card_lt
      (V := schreierActionTree K)
    let eVertex : schreierActionTree K ≃ SchreierActionGenerators K :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rwa [Nat.card_congr eVertex] at h
  have hvertex : Nat.card (SchreierActionGenerators K) = K.index := by
    calc
      Nat.card (SchreierActionGenerators K) =
          Nat.card (SchreierAction K) := rfl
      _ = Nat.card (Cosets K) :=
        Nat.card_congr
          (ActionCategory.objEquiv FreeTwo (Cosets K)).symm
      _ = K.index := K.index_eq_card.symm
  have hmarked_lt : Nat.card (SchreierActionMarkedEdges K) < K.index := by
    rw [← hvertex]
    exact lt_of_le_of_lt hmarked_le_tree htree_lt
  have htotal :
      Nat.card (Quiver.Total (SchreierActionGenerators K)) =
        K.index * 2 := by
    calc
      Nat.card (Quiver.Total (SchreierActionGenerators K)) =
          Nat.card
            (SchreierActionGenerators K ×
              IsFreeGroup.Generators FreeTwo) :=
        Nat.card_congr (schreierActionTotalEquiv K)
      _ = Nat.card (SchreierActionGenerators K) *
          Nat.card (IsFreeGroup.Generators FreeTwo) :=
        Nat.card_prod _ _
      _ = K.index * 2 := by
        rw [hvertex, Nat.card_congr freeTwoGeneratorEquiv, Nat.card_fin]
  have hpartition :=
    Set.ncard_add_ncard_compl (SchreierActionMarkedEdges K)
  have hsum :
      Nat.card (SchreierActionMarkedEdges K) +
          Nat.card (SchreierActionFreeEdges K) = K.index * 2 := by
    simpa only [Nat.card_coe_set_eq, htotal] using hpartition
  have hindex : 2 ≤ K.index :=
    Subgroup.one_lt_index_of_ne_top hproper
  omega

abbrev SchreierActionRootEnd (K : Subgroup FreeTwo) :=
  End ((ActionCategory.objEquiv FreeTwo (Cosets K))
    (↑(1 : FreeTwo) : Cosets K))

instance schreierActionRootEndGroup (K : Subgroup FreeTwo) :
    Group (SchreierActionRootEnd K) :=
  CategoryTheory.End.group _

def schreierActionRootEndEquivSubgroup (K : Subgroup FreeTwo) :
    SchreierActionRootEnd K ≃* K :=
  ActionCategory.endMulEquivSubgroup K

def schreierActionInverse (K : Subgroup FreeTwo)
    {a b : SchreierAction K} (f : a ⟶ b) : b ⟶ a :=
  Groupoid.inv f

theorem schreierAction_comp_inverse (K : Subgroup FreeTwo)
    {a b : SchreierAction K} (f : a ⟶ b) :
    f ≫ schreierActionInverse K f = 𝟙 a :=
  Groupoid.comp_inv f

/-- The generating symmetrized quiver maps canonically into its action
groupoid. -/
def schreierGeneratorInclusion (K : Subgroup FreeTwo) :
    Symmetrify (SchreierActionGenerators K) ⥤q SchreierAction K where
  obj a := show SchreierAction K from a
  map := fun e => Sum.recOn e
    (fun f => IsFreeGroupoid.of f)
    (fun f => schreierActionInverse K (IsFreeGroupoid.of f))

def schreierTreeInclusion (K : Subgroup FreeTwo) :
    schreierActionTree K ⥤q
      Symmetrify (SchreierActionGenerators K) where
  obj a := a
  map e := e.val

theorem schreierActionTree_root (K : Subgroup FreeTwo) :
    (show SchreierActionGenerators K from
      root (schreierActionTree K)) = schreierActionRoot K := by
  rfl

/-- The canonical tree path, evaluated in the action groupoid. -/
noncomputable def schreierTreeHom (K : Subgroup FreeTwo)
    (a : SchreierActionGenerators K) :
    (show SchreierAction K from schreierActionRoot K) ⟶
      (show SchreierAction K from a) :=
  CategoryTheory.composePath
    ((schreierTreeInclusion K ⋙q
      schreierGeneratorInclusion K).mapPath
      (default : Path (root (schreierActionTree K))
        (show schreierActionTree K from a)))

/-- A non-tree edge closes up to a loop at the base coset. -/
noncomputable def schreierFreeEdgeLoop (K : Subgroup FreeTwo)
    (e : SchreierActionFreeEdges K) : SchreierActionRootEnd K :=
  .of ((schreierTreeHom K e.val.left ≫
    IsFreeGroupoid.of e.val.hom) ≫
      schreierActionInverse K (schreierTreeHom K e.val.right))

abbrev ModTwoBit := Multiplicative (ZMod 2)

abbrev ModTwoCube := Fin 3 → ModTwoBit

def modTwoBitGenerator : ModTwoBit :=
  Multiplicative.ofAdd 1

def modTwoCubeBasis (i : Fin 3) : ModTwoCube :=
  Pi.mulSingle i modTwoBitGenerator

theorem modTwoBitGenerator_pow_val (q : ModTwoBit) :
    modTwoBitGenerator ^ q.toAdd.val = q := by
  apply Multiplicative.toAdd.injective
  simpa [modTwoBitGenerator] using ZMod.natCast_zmod_val q.toAdd

theorem prod_modTwoCubeBasis_pow_eq (v : ModTwoCube) :
    (∏ i : Fin 3, modTwoCubeBasis i ^ (v i).toAdd.val) = v := by
  classical
  ext r
  change (∏ i : Fin 3,
    (modTwoCubeBasis i r) ^ (v i).toAdd.val) = v r
  rw [Fintype.prod_eq_single r]
  · simpa [modTwoCubeBasis] using modTwoBitGenerator_pow_val (v r)
  · intro i hir
    simp [modTwoCubeBasis, hir]

theorem modTwoCube_card : Nat.card ModTwoCube = 8 := by
  rw [Nat.card_fun]
  have hbit : Nat.card ModTwoBit = 2 := by
    calc
      Nat.card ModTwoBit = Nat.card (ZMod 2) :=
        Nat.card_congr Multiplicative.toAdd
      _ = 2 := Nat.card_zmod 2
  rw [hbit, Nat.card_fin]
  norm_num

noncomputable def selectThree {X : Type} [Fintype X]
    (h : 3 ≤ Fintype.card X) : Fin 3 ↪ X :=
  (Fin.castLEEmb h).trans (Fintype.equivFin X).symm.toEmbedding

noncomputable def selectedEdgeLabel {X : Type}
    (sel : Fin 3 ↪ X) (x : X) : ModTwoCube := by
  classical
  exact if h : ∃ i, sel i = x then
      modTwoCubeBasis (Classical.choose h)
    else
      1

theorem selectedEdgeLabel_selected {X : Type}
    (sel : Fin 3 ↪ X) (i : Fin 3) :
    selectedEdgeLabel sel (sel i) = modTwoCubeBasis i := by
  classical
  unfold selectedEdgeLabel
  split_ifs with h
  · congr 1
    exact sel.injective (Classical.choose_spec h)
  · exact (h ⟨i, rfl⟩).elim

noncomputable def schreierEdgeLabelling (K : Subgroup FreeTwo)
    (sel : Fin 3 ↪ SchreierActionFreeEdges K) :
    Labelling (SchreierActionGenerators K) ModTwoCube := by
  classical
  exact fun a b e =>
    if h : e ∈ wideSubquiverSymmetrify (schreierActionTree K) a b then
        1
      else
        selectedEdgeLabel sel ⟨⟨a, b, e⟩, h⟩

noncomputable def schreierLabelFunctor (K : Subgroup FreeTwo)
    (sel : Fin 3 ↪ SchreierActionFreeEdges K) :
    SchreierAction K ⥤ CategoryTheory.SingleObj ModTwoCube :=
  Classical.choose
    (IsFreeGroupoid.unique_lift (schreierEdgeLabelling K sel))

theorem schreierLabelFunctor_map_of (K : Subgroup FreeTwo)
    (sel : Fin 3 ↪ SchreierActionFreeEdges K)
    {a b : SchreierActionGenerators K} (e : a ⟶ b) :
    (schreierLabelFunctor K sel).map (IsFreeGroupoid.of e) =
      schreierEdgeLabelling K sel e := by
  exact (Classical.choose_spec
    (IsFreeGroupoid.unique_lift (schreierEdgeLabelling K sel))).1 a b e

/-- Forget the (necessarily unique) objects of a single-object category. -/
def singleObjHomVal {M : Type} [Monoid M]
    {a b : CategoryTheory.SingleObj M} (f : a ⟶ b) : M := by
  cases a
  cases b
  exact f

@[simp] theorem singleObjHomVal_of {M : Type} [Monoid M]
    {a b : CategoryTheory.SingleObj M} (x : M) :
    singleObjHomVal (show a ⟶ b from x) = x := by
  cases a
  cases b
  rfl

@[simp] theorem singleObjHomVal_id {M : Type} [Monoid M]
    (a : CategoryTheory.SingleObj M) :
    singleObjHomVal (𝟙 a) = 1 := by
  cases a
  rfl

@[simp] theorem singleObjHomVal_comp {M : Type} [Monoid M]
    {a b c : CategoryTheory.SingleObj M} (f : a ⟶ b) (g : b ⟶ c) :
    singleObjHomVal (f ≫ g) = singleObjHomVal g * singleObjHomVal f := by
  cases a
  cases b
  cases c
  rfl

theorem schreierLabelFunctor_map_of_val (K : Subgroup FreeTwo)
    (sel : Fin 3 ↪ SchreierActionFreeEdges K)
    {a b : SchreierActionGenerators K} (e : a ⟶ b) :
    singleObjHomVal
        ((schreierLabelFunctor K sel).map (IsFreeGroupoid.of e)) =
      schreierEdgeLabelling K sel e := by
  have h := schreierLabelFunctor_map_of K sel e
  exact congrArg singleObjHomVal h

theorem singleObjHomVal_functor_map_groupoid_inv
    {C : Type} [Groupoid C] {M : Type} [Group M]
    (F : C ⥤ CategoryTheory.SingleObj M) {a b : C} (f : a ⟶ b) :
    singleObjHomVal (F.map (Groupoid.inv f)) =
      (singleObjHomVal (F.map f))⁻¹ := by
  rw [Groupoid.inv_eq_inv, F.map_inv,
    CategoryTheory.SingleObj.inv_as_inv]
  rfl

theorem singleObjHomVal_functor_map_comp
    {C : Type} [Category C] {M : Type} [Monoid M]
    (F : C ⥤ CategoryTheory.SingleObj M)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    singleObjHomVal (F.map (f ≫ g)) =
      singleObjHomVal (F.map g) * singleObjHomVal (F.map f) := by
  rw [F.map_comp, singleObjHomVal_comp]

theorem singleObjHomVal_functor_map_schreierActionInverse
    (K : Subgroup FreeTwo) {M : Type} [Group M]
    (F : SchreierAction K ⥤ CategoryTheory.SingleObj M)
    {a b : SchreierAction K} (f : a ⟶ b) :
    singleObjHomVal (F.map (schreierActionInverse K f)) =
      (singleObjHomVal (F.map f))⁻¹ := by
  have h := congrArg (fun q => singleObjHomVal (F.map q))
    (schreierAction_comp_inverse K f)
  rw [F.map_comp, singleObjHomVal_comp, F.map_id,
    singleObjHomVal_id] at h
  exact eq_inv_of_mul_eq_one_left h

theorem schreierLabelFunctor_map_treePath (K : Subgroup FreeTwo)
    (sel : Fin 3 ↪ SchreierActionFreeEdges K)
    {a : schreierActionTree K}
    (p : Path (root (schreierActionTree K)) a) :
    singleObjHomVal ((schreierLabelFunctor K sel).map
        (CategoryTheory.composePath
          ((schreierTreeInclusion K ⋙q
            schreierGeneratorInclusion K).mapPath p))) = 1 := by
  classical
  induction p with
  | nil =>
      rw [Prefunctor.mapPath_nil, CategoryTheory.composePath_nil,
        (schreierLabelFunctor K sel).map_id, singleObjHomVal_id]
  | cons p e ih =>
      rw [Prefunctor.mapPath_cons, CategoryTheory.composePath_cons,
        (schreierLabelFunctor K sel).map_comp,
        singleObjHomVal_comp, ih, mul_one]
      rcases e with ⟨e | e, eT⟩
      · change singleObjHomVal ((schreierLabelFunctor K sel).map
          (IsFreeGroupoid.of e)) = 1
        calc
          singleObjHomVal ((schreierLabelFunctor K sel).map
              (IsFreeGroupoid.of e)) =
              schreierEdgeLabelling K sel e :=
            schreierLabelFunctor_map_of_val K sel
              (a := show SchreierActionGenerators K from _) (b :=
                show SchreierActionGenerators K from _) e
          _ = 1 := dif_pos (Or.inl eT)
      · change singleObjHomVal ((schreierLabelFunctor K sel).map
          (schreierActionInverse K (IsFreeGroupoid.of e))) = 1
        have hmap :
            singleObjHomVal ((schreierLabelFunctor K sel).map
              (IsFreeGroupoid.of e)) =
                schreierEdgeLabelling K sel e :=
          schreierLabelFunctor_map_of_val K sel
            (a := show SchreierActionGenerators K from _) (b :=
              show SchreierActionGenerators K from _) e
        have hone : schreierEdgeLabelling K sel e = 1 :=
          dif_pos (Or.inr eT)
        calc
          singleObjHomVal ((schreierLabelFunctor K sel).map
              (schreierActionInverse K (IsFreeGroupoid.of e))) =
              (singleObjHomVal ((schreierLabelFunctor K sel).map
                (IsFreeGroupoid.of e)))⁻¹ :=
            singleObjHomVal_functor_map_schreierActionInverse K _ _
          _ = (schreierEdgeLabelling K sel e)⁻¹ :=
            congrArg Inv.inv hmap
          _ = 1 := by rw [hone, inv_one]

theorem schreierLabelFunctor_map_treeHom (K : Subgroup FreeTwo)
    (sel : Fin 3 ↪ SchreierActionFreeEdges K)
    (a : SchreierActionGenerators K) :
    singleObjHomVal ((schreierLabelFunctor K sel).map
      (schreierTreeHom K a)) = 1 := by
  exact schreierLabelFunctor_map_treePath K sel
    (default : Path (root (schreierActionTree K))
      (show schreierActionTree K from a))

theorem schreierLabelFunctor_map_freeEdgeLoop
    (K : Subgroup FreeTwo)
    (sel : Fin 3 ↪ SchreierActionFreeEdges K)
    (e : SchreierActionFreeEdges K) :
    singleObjHomVal ((schreierLabelFunctor K sel).map
      (schreierFreeEdgeLoop K e).asHom) = selectedEdgeLabel sel e := by
  classical
  have hnot : ¬e.val.hom ∈
      wideSubquiverSymmetrify (schreierActionTree K)
        e.val.left e.val.right := e.property
  let r : SchreierAction K :=
    (ActionCategory.objEquiv FreeTwo (Cosets K))
      (↑(1 : FreeTwo) : Cosets K)
  let a : SchreierAction K :=
    show SchreierActionGenerators K from e.val.left
  let b : SchreierAction K :=
    show SchreierActionGenerators K from e.val.right
  let ta : r ⟶ a := schreierTreeHom K e.val.left
  let tb : r ⟶ b := schreierTreeHom K e.val.right
  let edge : a ⟶ b := IsFreeGroupoid.of e.val.hom
  let F := schreierLabelFunctor K sel
  have hta : singleObjHomVal (F.map ta) = 1 :=
    schreierLabelFunctor_map_treeHom K sel e.val.left
  have htb : singleObjHomVal (F.map tb) = 1 :=
    schreierLabelFunctor_map_treeHom K sel e.val.right
  have hedge : singleObjHomVal (F.map edge) = selectedEdgeLabel sel e := by
    calc
      singleObjHomVal (F.map edge) =
          schreierEdgeLabelling K sel e.val.hom :=
        schreierLabelFunctor_map_of_val K sel
          (a := show SchreierActionGenerators K from e.val.left)
          (b := show SchreierActionGenerators K from e.val.right)
          e.val.hom
      _ = selectedEdgeLabel sel e := by
        rw [schreierEdgeLabelling, dif_neg hnot]
  have htbinv :
      singleObjHomVal (F.map (schreierActionInverse K tb)) = 1 := by
    rw [singleObjHomVal_functor_map_schreierActionInverse, htb, inv_one]
  unfold schreierFreeEdgeLoop
  change singleObjHomVal (F.map
    ((ta ≫ edge) ≫ schreierActionInverse K tb)) = selectedEdgeLabel sel e
  calc
    singleObjHomVal (F.map ((ta ≫ edge) ≫ schreierActionInverse K tb)) =
        singleObjHomVal (F.map (schreierActionInverse K tb)) *
          singleObjHomVal (F.map (ta ≫ edge)) :=
      singleObjHomVal_functor_map_comp F (ta ≫ edge)
        (schreierActionInverse K tb)
    _ = singleObjHomVal (F.map (schreierActionInverse K tb)) *
        (singleObjHomVal (F.map edge) * singleObjHomVal (F.map ta)) := by
      rw [singleObjHomVal_functor_map_comp F ta edge]
    _ = selectedEdgeLabel sel e := by
      rw [htbinv, hedge, hta, one_mul, mul_one]

noncomputable def schreierEndToCube
    (K : Subgroup FreeTwo)
    (sel : Fin 3 ↪ SchreierActionFreeEdges K) :
    SchreierActionRootEnd K →* ModTwoCube where
  toFun x := singleObjHomVal ((schreierLabelFunctor K sel).map x.asHom)
  map_one' := by
    change singleObjHomVal ((schreierLabelFunctor K sel).map
      (𝟙 ((ActionCategory.objEquiv FreeTwo (Cosets K))
        (↑(1 : FreeTwo) : Cosets K)))) = 1
    rw [(schreierLabelFunctor K sel).map_id, singleObjHomVal_id]
  map_mul' x y := by
    change singleObjHomVal ((schreierLabelFunctor K sel).map (y.asHom ≫ x.asHom)) =
      singleObjHomVal ((schreierLabelFunctor K sel).map x.asHom) *
        singleObjHomVal ((schreierLabelFunctor K sel).map y.asHom)
    rw [(schreierLabelFunctor K sel).map_comp, singleObjHomVal_comp]

noncomputable def schreierSubgroupToCube
    (K : Subgroup FreeTwo)
    (sel : Fin 3 ↪ SchreierActionFreeEdges K) : K →* ModTwoCube :=
  (schreierEndToCube K sel).comp
    (schreierActionRootEndEquivSubgroup K).symm.toMonoidHom

theorem schreierSubgroupToCube_selected
    (K : Subgroup FreeTwo)
    (sel : Fin 3 ↪ SchreierActionFreeEdges K) (i : Fin 3) :
    schreierSubgroupToCube K sel
        (schreierActionRootEndEquivSubgroup K
          (schreierFreeEdgeLoop K (sel i))) = modTwoCubeBasis i := by
  rw [schreierSubgroupToCube, MonoidHom.comp_apply]
  change (schreierEndToCube K sel)
    ((schreierActionRootEndEquivSubgroup K).symm
      ((schreierActionRootEndEquivSubgroup K)
        (schreierFreeEdgeLoop K (sel i)))) = modTwoCubeBasis i
  rw [MulEquiv.symm_apply_apply]
  change singleObjHomVal ((schreierLabelFunctor K sel).map
    (schreierFreeEdgeLoop K (sel i)).asHom) = modTwoCubeBasis i
  rw [schreierLabelFunctor_map_freeEdgeLoop,
    selectedEdgeLabel_selected]

theorem schreierSubgroupToCube_surjective
    (K : Subgroup FreeTwo)
    (sel : Fin 3 ↪ SchreierActionFreeEdges K) :
    Function.Surjective (schreierSubgroupToCube K sel) := by
  intro v
  let x (i : Fin 3) : K :=
    (schreierActionRootEndEquivSubgroup K
      (schreierFreeEdgeLoop K (sel i))) ^ (v i).toAdd.val
  refine ⟨(x 0 * x 1) * x 2, ?_⟩
  simp only [map_mul, x, map_pow, schreierSubgroupToCube_selected]
  simpa [Fin.prod_univ_succ, mul_assoc] using
    prod_modTwoCubeBasis_pow_eq v

theorem modTwoCube_pow_two (v : ModTwoCube) : v ^ 2 = 1 := by
  ext i
  apply Multiplicative.toAdd.injective
  change 2 • (v i).toAdd = 0
  exact ZModModule.char_nsmul_eq_zero 2 (v i).toAdd

/-- Every proper finite-index subgroup of the rank-two free group has at
least three independent mod-two Schreier directions. -/
theorem eight_le_modPowerAbelianization_two
    (K : Subgroup FreeTwo) [K.FiniteIndex] (hproper : K ≠ ⊤) :
    8 ≤ Nat.card (ModPowerAbelianization K 2) := by
  letI : Finite (Cosets K) := inferInstance
  letI : Finite (SchreierAction K) :=
    Finite.of_injective
      (ActionCategory.objEquiv FreeTwo (Cosets K)).symm
      (ActionCategory.objEquiv FreeTwo (Cosets K)).symm.injective
  letI : Finite (SchreierActionGenerators K) := by
    change Finite (SchreierAction K)
    infer_instance
  letI : Finite (IsFreeGroup.Generators FreeTwo) :=
    Finite.of_injective freeTwoGeneratorEquiv
      freeTwoGeneratorEquiv.injective
  letI : Finite (Quiver.Total (SchreierActionGenerators K)) :=
    Finite.of_injective (schreierActionTotalEquiv K)
      (schreierActionTotalEquiv K).injective
  letI : Finite (SchreierActionFreeEdges K) := inferInstance
  letI : Fintype (SchreierActionFreeEdges K) :=
    Fintype.ofFinite (SchreierActionFreeEdges K)
  have hthree : 3 ≤ Fintype.card (SchreierActionFreeEdges K) := by
    simpa only [Fintype.card_eq_nat_card] using
      three_le_schreierActionFreeEdges_card K hproper
  let sel : Fin 3 ↪ SchreierActionFreeEdges K := selectThree hthree
  let q : K →* ModTwoCube := schreierSubgroupToCube K sel
  have hq : Function.Surjective q :=
    schreierSubgroupToCube_surjective K sel
  have hqAb : Function.Surjective (Abelianization.lift q) := by
    intro v
    obtain ⟨x, hx⟩ := hq v
    refine ⟨Abelianization.of x, ?_⟩
    simpa only [Abelianization.lift_apply_of] using hx
  letI : Group.FG K := Subgroup.fg_of_index_ne_zero K
  letI : Finite (ModPowerAbelianization K 2) :=
    modPowerAbelianization_finite K (by norm_num)
  obtain ⟨qbar, hqbar⟩ :=
    exists_surjective_modPowerAbelianization_lift modTwoCube_pow_two
      (Abelianization.lift q) hqAb
  rw [← modTwoCube_card]
  exact Nat.card_le_card_of_surjective qbar hqbar

end

end Submission.FreeFibreModTwo
