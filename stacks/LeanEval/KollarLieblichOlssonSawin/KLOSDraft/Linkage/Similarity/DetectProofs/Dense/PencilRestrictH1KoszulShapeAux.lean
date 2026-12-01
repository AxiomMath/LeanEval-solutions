module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulE
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow
public import StacksFrontier.AlgebraicGeometry.Chow.SubbundleTopChern.RankOneInputs
public import StacksFrontier.AlgebraicGeometry.DeRham.KunnethDegreewise
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.LambdaOperations
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.ChernClasses.SplittingPrinciple
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafTensorZero
public import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Sheaf
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TensorTotalComplex
public import StacksFrontier.AlgebraicGeometry.Chow.ChernWhitney.FiltrationChowCohomology
public import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFreeOfRank

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaves E1, E2 (auxiliary): the exterior powers of a direct sum of duals of invertible sheaves

Induction over a finite family of invertible sheaves (`Fintype.induction_empty_option`) using the
Künneth decomposition of `⋀^p (F ⊞ D)` for `D` of rank one.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits ZeroObject MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
universe u
namespace KLOS.Lsim.Dense.ShapeAux

/-- A coproduct with only two nonzero summands. -/
def twoIso {C : Type*} [Category C] [HasZeroMorphisms C] [HasBinaryBiproducts C] {ι : Type*}
    [DecidableEq ι] (S : ι → C) [HasCoproduct S] (i j : ι) (hij : i ≠ j)
    (hz : ∀ k, k ≠ i → k ≠ j → IsZero (S k)) : (∐ S) ≅ S i ⊞ S j where
  hom := Sigma.desc fun k => if h : k = i then eqToHom (by rw [h]) ≫ biprod.inl
    else if h' : k = j then eqToHom (by rw [h']) ≫ biprod.inr else 0
  inv := biprod.desc (Sigma.ι S i) (Sigma.ι S j)
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun k => ?_
    by_cases h : k = i
    · subst h; simp
    · by_cases h' : k = j
      · subst h'; simp [h]
      · exact (hz k h h').eq_of_src _ _
  inv_hom_id := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · simp [hij]
    · simp [hij.symm]

/-- biproduct over `Option α`. -/
def optionIso {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {α : Type}
    (f : Option α → C) [HasBiproduct f] [HasBiproduct fun a => f (some a)] :
    (⨁ f) ≅ (⨁ fun a => f (some a)) ⊞ f none where
  hom := biproduct.desc fun o => match o with
    | none => (biprod.inr : f none ⟶ _)
    | some a => biproduct.ι (fun a => f (some a)) a ≫ biprod.inl
  inv := biprod.desc (biproduct.desc fun a => biproduct.ι f (some a)) (biproduct.ι f none)
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun o => ?_
    cases o <;> simp
  inv_hom_id := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · refine biproduct.hom_ext' _ _ fun a => ?_
      simp
    · simp

/-- biproduct over a unique index. -/
def uniqueBiproductIso {C : Type*} [Category C] [HasZeroMorphisms C] {ι : Type*} [Unique ι]
    (f : ι → C) [HasBiproduct f] : (⨁ f) ≅ f default where
  hom := biproduct.π f default
  inv := biproduct.ι f default
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    obtain rfl : i = default := Subsingleton.elim _ _
    simp
  inv_hom_id := by simp

/-- biproduct over a sum index. -/
def sumBiproductIso {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {α β : Type}
    (f : α ⊕ β → C) [HasBiproduct f] [HasBiproduct fun a => f (Sum.inl a)]
    [HasBiproduct fun b => f (Sum.inr b)] :
    (⨁ f) ≅ (⨁ fun a => f (Sum.inl a)) ⊞ (⨁ fun b => f (Sum.inr b)) where
  hom := biproduct.desc fun o => match o with
    | Sum.inl a => biproduct.ι (fun a => f (Sum.inl a)) a ≫ biprod.inl
    | Sum.inr b => biproduct.ι (fun b => f (Sum.inr b)) b ≫ biprod.inr
  inv := biprod.desc (biproduct.desc fun a => biproduct.ι f (Sum.inl a))
    (biproduct.desc fun b => biproduct.ι f (Sum.inr b))
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun o => ?_
    cases o <;> simp
  inv_hom_id := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · refine biproduct.hom_ext' _ _ fun a => ?_
      simp
    · refine biproduct.hom_ext' _ _ fun a => ?_
      simp

/-- generic -/
def cancelIso {C : Type*} [Category C] [MonoidalCategory C] (M D P Q N : C) (e : D ⊗ P ≅ 𝟙_ C)
    (h : N ≅ P ⊗ Q) : (M ⊗ D) ⊗ N ≅ M ⊗ Q :=
  (whiskerLeftIso (M ⊗ D) h) ≪≫ (α_ (M ⊗ D) P Q).symm ≪≫
    whiskerRightIso (α_ M D P) Q ≪≫ whiskerRightIso (whiskerLeftIso M e) Q ≪≫
    whiskerRightIso (ρ_ M) Q


section
variable {X : Scheme.{u}} (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

noncomputable local instance schemeMon (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance schemeSym (X : Scheme.{u}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

/-- The canonical isomorphism `A^(a+b) ≅ A^a ⊗ A^b` for the tensor powers of an invertible module. -/
def tpowAdd (a b : ℕ) : tpow X A (a + b) ≅ tpow X A a ⊗ tpow X A b :=
  KLOS.Gen.tpowIso A (a + b) ≪≫ eqToIso (by rw [Nat.cast_add]) ≪≫
    (Stacks.Ample.tensorPowModuleAddIso X A (a : ℤ) (b : ℤ)).symm ≪≫
    ((KLOS.Gen.tpowIso A a).symm ⊗ᵢ (KLOS.Gen.tpowIso A b).symm)


attribute [local instance] AlgebraicGeometry.hasColimits_sheafOfModules_toRingCat

/-- The binary biproduct `F ⊞ D` of two modules (short notation). -/
abbrev bs (F D : X.Modules) : X.Modules := F ⊞ D

/-- Künneth decomposition of the exterior power of a biproduct: `⋀ⁿ(F ⊞ D) ≅ ∐_{p+q=n} ⋀ᵖF ⊗ ⋀ᑫD`. -/
def kunneth (F D : X.Modules) (n : ℕ) :
    (∐ SheafOfModules.exteriorPowerProdSummand (SheafOfModules.algebras _ F)
        (SheafOfModules.algebras _ D) n) ≅ exteriorPower (bs F D) (n : ℤ) :=
  @SheafOfModules.exteriorPowerBiprodIso _ _ _ _
      (hasBinaryBiproduct_sheafOfModules_toRingCat X _ _)
      (SheafOfModules.algebras _ F) (SheafOfModules.algebras _ D) (SheafOfModules.algebras _ (bs F D)) n

theorem isZero_tensor_right (M Z : X.Modules) (hZ : IsZero Z) : IsZero (M ⊗ Z) :=
  have e : M ⊗ Z ≅ Z ⊗ M := β_ M Z
  have h : IsZero (Z ⊗ M) := Stacks.SheafOfModules.isZero_sheafTensor_of_isZero_left Z M hZ
  h.of_iso e

theorem isZero_extPower_line (D : X.Modules)
    [hD : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} D 1] (n : ℕ) (hn : 2 ≤ n) :
    IsZero (exteriorPower D (n : ℤ)) := by
  have h := Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower D 1 n
  rw [Nat.choose_eq_zero_of_lt (by omega)] at h
  exact Stacks.WeilCohomology.isZero_of_isFiniteLocallyFreeOfRank_zero _ h

/-- The family of summands `⋀ᵖ F ⊗ ⋀ᑫ D`, indexed by pairs `(p, q)` with `p + q = n`, in the Künneth decomposition. -/
abbrev Sfam (F D : X.Modules) (n : ℕ) : ULift.{u} {pq : ℕ × ℕ // pq.1 + pq.2 = n} → X.Modules :=
  fun l => SheafOfModules.exteriorPowerProdSummand (SheafOfModules.algebras _ F)
    (SheafOfModules.algebras _ D) n l

theorem Sfam_zero (F D : X.Modules)
    [hD : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} D 1] (k : ℕ)
    (l : ULift.{u} {pq : ℕ × ℕ // pq.1 + pq.2 = k + 1})
    (h1 : l ≠ ULift.up ⟨(k + 1, 0), rfl⟩) (h2 : l ≠ ULift.up ⟨(k, 1), rfl⟩) :
    IsZero (Sfam F D (k + 1) l) := by
  obtain ⟨⟨⟨p, q⟩, hpq⟩⟩ := l
  have hq : 2 ≤ q := by
    by_contra hq
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl
    · apply h1; simp at hpq ⊢; omega
    · apply h2; simp at hpq ⊢; omega
  exact isZero_tensor_right _ _ (isZero_extPower_line D q hq)

/-- The summand `(k+1, 0)` of `Sfam F D (k+1)` is `⋀^{k+1} F`, since `⋀⁰ D` is the unit. -/
def Sfam_i (F D : X.Modules) (k : ℕ) :
    Sfam F D (k + 1) (ULift.up ⟨(k + 1, 0), rfl⟩) ≅ exteriorPower F ((k + 1 : ℕ) : ℤ) :=
  whiskerLeftIso (exteriorPower F ((k + 1 : ℕ) : ℤ))
    (VectorBundleKZero.exteriorPowerZeroIsoUnit X D) ≪≫ ρ_ _

/-- The summand `(k, 1)` of `Sfam F D (k+1)` is `⋀ᵏ F ⊗ D`, since `⋀¹ D ≅ D`. -/
def Sfam_j (F D : X.Modules) (k : ℕ) :
    Sfam F D (k + 1) (ULift.up ⟨(k, 1), rfl⟩) ≅ exteriorPower F (k : ℤ) ⊗ D :=
  whiskerLeftIso (exteriorPower F (k : ℤ)) (exteriorPowerOneIsoSelf D)

/-- For `D` locally free of rank one, `⋀^{k+1}(F ⊞ D) ≅ ⋀^{k+1} F ⊞ (⋀ᵏ F ⊗ D)`, because the other Künneth summands vanish. -/
def extSucc (F D : X.Modules)
    [hD : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} D 1] (k : ℕ) :
    exteriorPower (bs F D) ((k + 1 : ℕ) : ℤ) ≅
      bs (exteriorPower F ((k + 1 : ℕ) : ℤ)) (exteriorPower F (k : ℤ) ⊗ D) :=
  (kunneth F D (k + 1)).symm ≪≫
    twoIso (Sfam F D (k + 1)) (ULift.up ⟨(k + 1, 0), rfl⟩) (ULift.up ⟨(k, 1), rfl⟩)
      (by intro h; have := congrArg (fun l => l.down.1.2) h; simp at this)
      (Sfam_zero F D k) ≪≫
    biprod.mapIso (Sfam_i F D k) (Sfam_j F D k)

/-- The dual `(A^a)^∨` of the `a`-th tensor power of `A`. -/
abbrev dualT (a : ℕ) : X.Modules := Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (tpow X A a)

theorem instInvTpow (a : ℕ) : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tpow X A a) := by
  haveI : Stacks.Ample.IsInvertibleModule X (tpow X A a) :=
    Stacks.SheafOfModules.TensorPower.isInvertible_tensorPower _ _ _ _
  exact this

attribute [local instance] instInvTpow

theorem rankTpow (a : ℕ) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (tpow X A a) 1 :=
  (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X _).mp
    (instInvTpow A a)

attribute [local instance] rankTpow

theorem rank_kE' {ι : Type} [Fintype ι] (m' : ι → ℕ) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (⨁ fun j : ι => dualT A (m' j) : X.Modules) (Fintype.card ι) := by
  have := Stacks.Chow.isFiniteLocallyFreeOfRank_biproduct (T := X) (Fintype.card ι) rfl
    (fun j : ι => dualT A (m' j)) (fun _ => 1) (fun j => inferInstance)
  simpa using this

theorem twF_additive (m : ℕ) : (twF X A m).Additive := by
  obtain ⟨h1, h2⟩ := (exactFunctor_iff _).1 (twF_exact X A m)
  exact Functor.additive_of_preserves_binary_products _

/-- The direct sum `⨁_j (A^{m' j})^∨` of duals of tensor powers, the Koszul bundle. -/
abbrev kE' {ι : Type} [Fintype ι] (m' : ι → ℕ) : X.Modules := ⨁ fun j : ι => dualT A (m' j)

/-- The target `⨁_{|J| = p} A^{n - ∑_{j ∈ J} m' j}` of the isomorphism computing `⋀ᵖ(kE') ⊗ Aⁿ`. -/
abbrev Tgt {ι : Type} [Fintype ι] (m' : ι → ℕ) (p n : ℕ) : X.Modules :=
  ⨁ fun J : {J : Finset ι // J.card = p} =>
    twT X A (SheafOfModules.unit X.ringCatSheaf) (n - ∑ j ∈ J.1, m' j)

theorem q0 {ι : Type} [Fintype ι] (m' : ι → ℕ) (n : ℕ) :
    Nonempty (twT X A (exteriorPower (kE' A m') ((0 : ℕ) : ℤ)) n ≅ Tgt A m' 0 n) := by
  haveI : Unique {J : Finset ι // J.card = 0} :=
    ⟨⟨⟨∅, rfl⟩⟩, fun J => Subtype.ext (Finset.card_eq_zero.1 J.2)⟩
  have e1 : twT X A (exteriorPower (kE' A m') ((0 : ℕ) : ℤ)) n ≅
      twT X A (SheafOfModules.unit X.ringCatSheaf) n :=
    (twF X A n).mapIso (VectorBundleKZero.exteriorPowerZeroIsoUnit X _)
  have e2 : (Tgt A m' 0 n) ≅ twT X A (SheafOfModules.unit X.ringCatSheaf)
      (n - ∑ j ∈ (default : {J : Finset ι // J.card = 0}).1, m' j) :=
    uniqueBiproductIso _
  have e3 : n - ∑ j ∈ (default : {J : Finset ι // J.card = 0}).1, m' j = n := by
    rw [Finset.card_eq_zero.1 (default : {J : Finset ι // J.card = 0}).2]
    simp
  rw [e3] at e2
  exact ⟨e1 ≪≫ e2.symm⟩

theorem isZero_biproduct_empty {C : Type*} [Category C] [HasZeroMorphisms C] {J : Type}
    [IsEmpty J] (f : J → C) [HasBiproduct f] : IsZero (⨁ f) := by
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun j => isEmptyElim j

theorem isZero_extPower_kE' {ι : Type} [Fintype ι] (m' : ι → ℕ) (p : ℕ) (hp : Fintype.card ι < p) :
    IsZero (exteriorPower (kE' A m') (p : ℤ)) := by
  have h := rank_kE' A m'
  have h2 := Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower
    (kE' A m') (Fintype.card ι) p
  rw [Nat.choose_eq_zero_of_lt hp] at h2
  exact Stacks.WeilCohomology.isZero_of_isFiniteLocallyFreeOfRank_zero _ h2

theorem iso_of_card_lt {ι : Type} [Fintype ι] (m' : ι → ℕ) (p n : ℕ) (hp : Fintype.card ι < p) :
    Nonempty (twT X A (exteriorPower (kE' A m') (p : ℤ)) n ≅ Tgt A m' p n) := by
  haveI : IsEmpty {J : Finset ι // J.card = p} := ⟨fun J => by
    have := Finset.card_le_univ J.1
    omega⟩
  have h1 : IsZero (twT X A (exteriorPower (kE' A m') (p : ℤ)) n) :=
    Stacks.SheafOfModules.isZero_sheafTensor_of_isZero_left _ _ (isZero_extPower_kE' A m' p hp)
  exact ⟨h1.iso (isZero_biproduct_empty _)⟩

/-- The equivalence step. -/
theorem Q_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (h : ∀ (m' : α → ℕ) (p n : ℕ), ∑ j, m' j ≤ n →
      Nonempty (twT X A (exteriorPower (kE' A m') (p : ℤ)) n ≅ Tgt A m' p n))
    (m' : β → ℕ) (p n : ℕ) (hn : ∑ j, m' j ≤ n) :
    Nonempty (twT X A (exteriorPower (kE' A m') (p : ℤ)) n ≅ Tgt A m' p n) := by
  obtain ⟨i⟩ := h (m' ∘ e) p n (by simpa only [Function.comp, Equiv.sum_comp e m'] using hn)
  have eA : kE' A (m' ∘ e) ≅ kE' A m' :=
    biproduct.whiskerEquiv (f := fun j => dualT A ((m' ∘ e) j)) (g := fun k => dualT A (m' k)) e
      (fun j => Iso.refl _)
  have eB : Tgt A (m' ∘ e) p n ≅ Tgt A m' p n :=
    biproduct.whiskerEquiv (Equiv.subtypeEquiv (Equiv.finsetCongr e)
        (fun J => by simp [Finset.card_map]))
      (fun J => eqToIso (by
        simp only [Equiv.subtypeEquiv_apply, Equiv.finsetCongr_apply, Finset.sum_map,
          Equiv.coe_toEmbedding, Function.comp]))
  exact ⟨((twF X A n).mapIso ((Scheme.Modules.exteriorPowerFunctor X (p : ℤ)).mapIso eA)).symm ≪≫
    i ≪≫ eB⟩

section
open Classical
theorem card_eraseNone_of_mem {α : Type} (J : Finset (Option α)) (h : none ∈ J) :
    J.eraseNone.card + 1 = J.card := by
  have := Finset.map_some_eraseNone J
  have h2 := Finset.card_erase_add_one h
  have h3 := congrArg Finset.card this
  rw [Finset.card_map] at h3
  omega

theorem card_eraseNone_of_not_mem {α : Type} (J : Finset (Option α)) (h : none ∉ J) :
    J.eraseNone.card = J.card := by
  have := Finset.map_some_eraseNone J
  rw [Finset.erase_eq_of_notMem h] at this
  have h3 := congrArg Finset.card this
  rwa [Finset.card_map] at h3

/-- Subsets of `Option α` of size `k+1` correspond to subsets of `α` of size `k+1` (not containing `none`) or of size `k` (with `none` adjoined). -/
def optEquiv (α : Type) (k : ℕ) : {J : Finset (Option α) // J.card = k + 1} ≃
    {J : Finset α // J.card = k + 1} ⊕ {J : Finset α // J.card = k} where
  toFun J := if h : none ∈ J.1 then Sum.inr ⟨J.1.eraseNone, by
      have := card_eraseNone_of_mem J.1 h; omega⟩
    else Sum.inl ⟨J.1.eraseNone, by rw [card_eraseNone_of_not_mem J.1 h]; exact J.2⟩
  invFun
    | Sum.inl J => ⟨J.1.map Function.Embedding.some, by rw [Finset.card_map]; exact J.2⟩
    | Sum.inr J => ⟨Finset.insertNone J.1, by rw [Finset.card_insertNone]; exact congrArg (· + 1) J.2⟩
  left_inv J := by
    by_cases h : none ∈ J.1
    · simp only [h, dif_pos]
      apply Subtype.ext
      simp [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem h]
    · simp only [h, dif_neg, not_false_eq_true]
      apply Subtype.ext
      simp [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem h]
  right_inv
    | Sum.inl J => by
      have h : none ∉ J.1.map Function.Embedding.some := by simp
      simp [h, Finset.eraseNone_map_some]
    | Sum.inr J => by
      simp [Finset.eraseNone_insertNone]


end

/-- The functor `M ↦ M ⊗ A^m` preserves binary biproducts. -/
def twF_biprod (m : ℕ) (M N : X.Modules) : twT X A (bs M N) m ≅ bs (twT X A M m) (twT X A N m) := by
  obtain ⟨h1, h2⟩ := (exactFunctor_iff _).1 (twF_exact X A m)
  haveI : PreservesBinaryBiproduct M N (twF X A m) :=
    preservesBinaryBiproduct_of_preservesBinaryProduct _
  exact (twF X A m).mapBiprod M N

theorem twT_dual (M : X.Modules) (a b : ℕ) :
    Nonempty (twT X A (M ⊗ dualT A a) (a + b) ≅ twT X A M b) :=
  ⟨cancelIso M (dualT A a) (tpow X A a) (tpow X A b) (tpow X A (a + b))
    (Stacks.Chow.tensorObjDualSheafIso (tpow X A a)) (tpowAdd A a b)⟩

open Classical in
theorem Q_option {α : Type} [Fintype α]
    (h : ∀ (m' : α → ℕ) (p n : ℕ), ∑ j, m' j ≤ n →
      Nonempty (twT X A (exteriorPower (kE' A m') (p : ℤ)) n ≅ Tgt A m' p n))
    (m' : Option α → ℕ) (p n : ℕ) (hn : ∑ j, m' j ≤ n) :
    Nonempty (twT X A (exteriorPower (kE' A m') (p : ℤ)) n ≅ Tgt A m' p n) := by
  cases p with
  | zero => exact q0 A m' n
  | succ k =>
    rw [Fintype.sum_option] at hn
    obtain ⟨b, rfl⟩ : ∃ b, n = m' none + b := ⟨n - m' none, by omega⟩
    obtain ⟨i1⟩ := h (fun a => m' (some a)) (k + 1) (m' none + b) (by omega)
    obtain ⟨i2⟩ := h (fun a => m' (some a)) k b (by omega)
    haveI := twF_additive A (m' none + b)
    have e0 : kE' A m' ≅ bs (kE' A (fun a => m' (some a))) (dualT A (m' none)) := optionIso _
    obtain ⟨i3⟩ := twT_dual A (exteriorPower (kE' A (fun a => m' (some a))) (k : ℤ)) (m' none) b
    let c1 := (twF X A (m' none + b)).mapIso ((Scheme.Modules.exteriorPowerFunctor X ((k + 1 : ℕ) : ℤ)).mapIso e0)
    let c2 := (twF X A (m' none + b)).mapIso
      (extSucc (kE' A (fun a => m' (some a))) (dualT A (m' none)) k)
    let c3 := twF_biprod A (m' none + b)
      (exteriorPower (kE' A (fun a => m' (some a))) ((k + 1 : ℕ) : ℤ))
      (exteriorPower (kE' A (fun a => m' (some a))) (k : ℤ) ⊗ dualT A (m' none))
    let c4 := biprod.mapIso i1 (i3 ≪≫ i2)
    let f₁ : {J : Finset α // J.card = k + 1} → X.Modules := fun J =>
      twT X A (SheafOfModules.unit X.ringCatSheaf) (m' none + b - ∑ j ∈ J.1, m' (some j))
    let f₂ : {J : Finset α // J.card = k} → X.Modules := fun J =>
      twT X A (SheafOfModules.unit X.ringCatSheaf) (b - ∑ j ∈ J.1, m' (some j))
    have c5 : (⨁ Sum.elim f₁ f₂ : X.Modules) ≅
        bs (Tgt A (fun a => m' (some a)) (k + 1) (m' none + b))
          (Tgt A (fun a => m' (some a)) k b) := sumBiproductIso _
    have c6 : (⨁ Sum.elim f₁ f₂ : X.Modules) ≅ Tgt A m' (k + 1) (m' none + b) :=
      biproduct.whiskerEquiv (optEquiv α k).symm (fun j => match j with
        | Sum.inl J => eqToIso (by
            show twT X A _ (m' none + b - ∑ j ∈ J.1.map Function.Embedding.some, m' j) = _
            simp [f₁, Finset.sum_map])
        | Sum.inr J => eqToIso (by
            show twT X A _ (m' none + b - ∑ j ∈ Finset.insertNone J.1, m' j) = _
            simp [f₂, Finset.sum_insertNone, Nat.add_sub_add_left]))
    exact ⟨c1 ≪≫ c2 ≪≫ c3 ≪≫ c4 ≪≫ c5.symm ≪≫ c6⟩

theorem shape_all (ι : Type) [Fintype ι] : ∀ (m' : ι → ℕ) (p n : ℕ), ∑ j, m' j ≤ n →
      Nonempty (twT X A (exteriorPower (kE' A m') (p : ℤ)) n ≅ Tgt A m' p n) := by
  refine Fintype.induction_empty_option
    (P := fun (ι : Type) [Fintype ι] => ∀ (m' : ι → ℕ) (p n : ℕ), ∑ j, m' j ≤ n →
      Nonempty (twT X A (exteriorPower (kE' A m') (p : ℤ)) n ≅ Tgt A m' p n))
    ?_ ?_ ?_ ι
  · intro α β _ e h
    letI : Fintype α := Fintype.ofEquiv β e.symm
    exact Q_equiv A e h
  · intro m' p n _
    cases p with
    | zero => exact q0 A m' n
    | succ k => exact iso_of_card_lt A m' (k + 1) n (by simp)
  · intro α _ h
    exact Q_option A h

end
end KLOS.Lsim.Dense.ShapeAux
end
