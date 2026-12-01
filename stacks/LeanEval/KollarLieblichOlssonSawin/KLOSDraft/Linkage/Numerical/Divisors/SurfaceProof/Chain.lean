module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.PackageGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.GeomReduced
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.DimGe
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.IrredLiftAux
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection

set_option maxSynthPendingDepth 3

/-!
# Iterated Bertini for integral (not necessarily geometrically irreducible) varieties

`step_uniform`: for `n ≫ 0` *uniformly in `Z`*, a general section `s` of `L^n` cuts an integral
`Z` of dimension `m ≥ 1` in a closed subscheme of dimension `m - 1`, integral if `m ≥ 2`.
The uniformity in `Z` (it comes from `Irreducible.lean`: the bound depends only on `W = ∅`) makes
density — rather than genericity — of good tuples an inductive statement (no spreading out).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Chain

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

theorem isIso_opens_ι_of_eq_top {Y : Scheme.{u}} (U : Y.Opens) (h : U = ⊤) : IsIso U.ι := by
  subst h
  exact (inferInstance : IsIso (Scheme.topIso Y).hom)

/-- The empty closed subscheme (`W = ⊤` ideal sheaf). -/
abbrev W0 : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (⟨closure (∅ : Set X), isClosed_closure⟩ : TopologicalSpace.Closeds X)

theorem support_W0 : ((W0 (X := X)).support : Set X) = ∅ := by
  simp [W0, Scheme.IdealSheafData.coe_support_vanishingIdeal]

theorem step_uniform [CharZero k] [IsProper f] (hL : Scheme.Modules.IsAmple X L) :
    ∃ n₀ : ℤ, 1 ≤ n₀ ∧ ∀ n : ℤ, n₀ ≤ n → ∀ (Z : X.IdealSheafData) (m : ℕ),
      IsIntegral Z.subscheme → topologicalKrullDim Z.subscheme = (m : WithBot ℕ∞) → 1 ≤ m →
      ∀ [FiniteDimensional k (vanishingSections k f (W0 (X := X)) L n)],
      IsGeneral (k := k) (V := vanishingSections k f (W0 (X := X)) L n) (fun s =>
        topologicalKrullDim (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme =
          ((m - 1 : ℕ) : WithBot ℕ∞) ∧
        (2 ≤ m → IsIntegral (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme)) := by
  haveI : Infinite k := CharZero.infinite k
  have hA : Stacks.Ample.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL
  obtain ⟨a, ha⟩ := S16.irreducible_general_uniform f hL (W0 (X := X))
  obtain ⟨b, hb⟩ := exists_bound_generatesOffSupport_and_isImmersion k f (W0 (X := X)) hA
  obtain ⟨M₀, hM₀⟩ := GProofs.IrredLift.exists_vanishing_generated_pow (f := f) L hA (W0 (X := X))
  refine ⟨max (max (max a b) (M₀ : ℤ)) 1, le_max_right _ _, fun n hn Z m hZint hZdim hm _ => ?_⟩
  have hna : a ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hn
  have hnb : b ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hn
  have hnM : (M₀ : ℤ) ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨h, himm⟩ := hb n hnb
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d := Int.eq_ofNat_of_zero_le (by omega)
  set T := tensorPowModule X L (d : ℤ) with hT
  set V := vanishingSections k f (W0 (X := X)) L (d : ℤ) with hV
  have hTamp : Scheme.Modules.IsAmple X T := by
    have h1 := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).mp hL
    have h2 := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple L d (by omega) h1
    exact (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).mpr h2
  have hZsupp : IsIrreducible (Z.support : Set X) := by
    haveI := hZint
    have := (IrreducibleSpace.isIrreducible_univ Z.subscheme).image _
      Z.subschemeι.continuous.continuousOn
    rw [Set.image_univ, Scheme.IdealSheafData.range_subschemeι] at this
    exact this
  have hZd : topologicalKrullDim (Z.support : Set X) = (m : WithBot ℕ∞) := by
    rw [← Bertini.Tuple.topologicalKrullDim_support_subscheme]; exact hZdim
  -- a point of `Z` and non-vanishing
  set x := Stacks.Chow.genericPointOf Z hZint with hx
  have hxZ : x ∈ (Z.support : Set X) := by
    rw [Stacks.Chow.support_eq_closure_genericPointOf Z hZint]; exact subset_closure rfl
  have hxW : x ∉ ((W0 (X := X)).support : Set X) := by rw [support_W0]; exact id
  obtain ⟨t, ht, htx⟩ := hM₀ d (by omega) x hxW
  have hGnv : IsGeneral (k := k) (V := V) (fun s => x ∉ KLOS.Bertini.zeroLocus T (sec s)) :=
    GProofs.IrredLift.isGeneral_notMem_zeroLocus (f := f) (N := T) V ⟨t, ht⟩ x htx
  have hsupp : ∀ s : V, (((Z ⊔ zeroSchemeOfSection X T (sec s)).support : Set X)) =
      (Z.support : Set X) ∩ KLOS.Bertini.zeroLocus T (sec s) := by
    intro s
    rw [Scheme.IdealSheafData.support_sup]; rfl
  have hdimS : ∀ s : V, x ∉ KLOS.Bertini.zeroLocus T (sec s) →
      topologicalKrullDim (Z ⊔ zeroSchemeOfSection X T (sec s)).subscheme =
        ((m - 1 : ℕ) : WithBot ℕ∞) := by
    intro s hs
    have hne : ¬ (Z.support : Set X) ⊆ KLOS.Bertini.zeroLocus T (sec s) := fun hsub => hs (hsub hxZ)
    rw [Bertini.Tuple.topologicalKrullDim_support_subscheme, hsupp]
    apply le_antisymm
    · exact Bertini.Tuple.topologicalKrullDim_inter_le Z.support.isClosed hZsupp
        (zeroSchemeOfSection X T (sec s)).support.isClosed hne hm hZd
    · exact Bertini.Tuple.Proved.dim_inter_zeroLocus_ge f hTamp Z hZsupp m hm hZd (sec s)
  by_cases hm2 : 2 ≤ m
  · have hZdim2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Z.subscheme := by
      rw [hZdim]; exact_mod_cast hm2
    have hZW : ¬ ((Z.support : Set X) ⊆ (W0 (X := X)).support) := fun hsub =>
      hxW (hsub hxZ)
    have hirr := ha d hna Z hZint hZdim2 hZW
    haveI : GeometricallyReduced (Z.subschemeι ≫ f) := by
      haveI := hZint
      exact geometricallyReduced_of_isReduced _
    have hred := S16.geomReduced_general_at f (W0 (X := X)) Z inferInstance (d : ℤ) h
      (fun N b => (himm N b).1)
    refine ((hGnv.and hirr).and hred).mono fun s ⟨⟨hs1, hs2⟩, hs3⟩ => ⟨hdimS s hs1, fun _ => ?_⟩
    have hsub : IsIrreducible ((Z ⊔ zeroSchemeOfSection X T (sec s)).support : Set X) := by
      rw [hsupp]
      have := hs2
      rw [support_W0] at this
      simpa using this
    haveI := Stacks.Chow.irreducibleSpace_subscheme_of_isIrreducible _ hsub
    haveI : IsReduced (Z ⊔ zeroSchemeOfSection X T (sec s)).subscheme := by
      set I := Z ⊔ zeroSchemeOfSection X T (sec s) with hI
      haveI : GeometricallyReduced (offBaseHom f I (W0 (X := X))) := hs3
      haveI : IsReduced (offBase I (W0 (X := X))) :=
        isReduced_of_geometricallyReduced (offBaseHom f I (W0 (X := X)))
      have hU : ((W0 (X := X)).support.compl : X.Opens) = ⊤ := by
        ext y
        have : y ∉ (((W0 (X := X)).support : Set X)) := by rw [support_W0]; exact id
        simpa using this
      have hU' : I.subschemeι ⁻¹ᵁ ((W0 (X := X)).support.compl : X.Opens) = ⊤ := by
        rw [hU]; simp
      haveI : IsIso (I.subschemeι ⁻¹ᵁ ((W0 (X := X)).support.compl : X.Opens)).ι := by
        exact isIso_opens_ι_of_eq_top _ hU'
      exact isReduced_of_isOpenImmersion
        (inv (I.subschemeι ⁻¹ᵁ ((W0 (X := X)).support.compl : X.Opens)).ι)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · exact hGnv.mono fun s hs => ⟨hdimS s hs, fun h2 => absurd h2 hm2⟩


/-! ### Density formalism and the induction -/

section Dense

open MvPolynomial Bertini.Tuple

variable {k : Type*} [Field k]

/-- Zariski density: meets the nonvanishing locus of every nonzero polynomial function. -/
def IsDense {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (P : V → Prop) :
    Prop :=
  ∀ φ : V → k, IsPolyFn φ → (∃ s, φ s ≠ 0) → ∃ s, φ s ≠ 0 ∧ P s

/-- `t ↦ snoc t 0` and `y ↦ snoc 0 y` as linear maps. -/
def snocLeft (V : Type*) [AddCommGroup V] [Module k V] (c : ℕ) :
    (Fin c → V) →ₗ[k] (Fin (c + 1) → V) where
  toFun t := Fin.snoc t 0
  map_add' a b := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' a b := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- The linear inclusion `V →ₗ[k] (Fin (c + 1) → V)` of `V` as the last coordinate, `y ↦ (0, …, 0, y)`. -/
def snocRight (V : Type*) [AddCommGroup V] [Module k V] (c : ℕ) :
    V →ₗ[k] (Fin (c + 1) → V) where
  toFun y := Fin.snoc 0 y
  map_add' a b := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' a b := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- **Fubini for density, appending the last section.** -/
theorem isDense_snoc [Infinite k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {c : ℕ} (Q₁ : (Fin c → V) → Prop) (h₁ : IsDense (k := k) Q₁)
    (Q : (Fin c → V) → V → Prop) (h₂ : ∀ t, Q₁ t → Bertini.IsGeneral (k := k) (Q t)) :
    IsDense (k := k) (fun s : Fin (c + 1) → V => Q₁ (Fin.init s) ∧ Q (Fin.init s) (s (Fin.last c))) := by
  intro φ hφ ⟨s₁, hs₁⟩
  have hs₁' : s₁ = Fin.snoc (Fin.init s₁) (s₁ (Fin.last c)) := (Fin.snoc_init_self s₁).symm
  set y₁ := s₁ (Fin.last c)
  set t₁ := Fin.init s₁
  have hψ : IsPolyFn (k := k) (fun t : Fin c → V => φ (Fin.snoc t y₁)) := by
    have := hφ.comp_affine (snocLeft (k := k) V c) (Fin.snoc 0 y₁)
    refine this.imp fun F hF t => ?_
    have e : (Fin.snoc t y₁ : Fin (c + 1) → V) = snocLeft (k := k) V c t + Fin.snoc 0 y₁ := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocLeft]
    show φ (Fin.snoc t y₁) = _
    rw [e]; exact hF t
  obtain ⟨t₀, ht₀, hQ₁⟩ := h₁ _ hψ ⟨t₁, by rw [← hs₁']; exact hs₁⟩
  have hχ : IsPolyFn (k := k) (fun y : V => φ (Fin.snoc t₀ y)) := by
    have := hφ.comp_affine (snocRight (k := k) V c) (Fin.snoc t₀ 0)
    refine this.imp fun F hF y => ?_
    have e : (Fin.snoc t₀ y : Fin (c + 1) → V) = snocRight (k := k) V c y + Fin.snoc t₀ 0 := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocRight]
    show φ (Fin.snoc t₀ y) = _
    rw [e]; exact hF y
  obtain ⟨y₀, hy₀, hQ⟩ := (h₂ t₀ hQ₁).exists_polyFn_ne_zero hχ ⟨y₁, ht₀⟩
  refine ⟨Fin.snoc t₀ y₀, hy₀, ?_, ?_⟩
  · simpa using hQ₁
  · simpa using hQ

end Dense


/-! ### Chains of cuts -/

section Cuts

variable (T : X.Modules)

/-- `Z ∩ Z(σ 0) ∩ ⋯ ∩ Z(σ (j-1))`. -/
def cutN (Z : X.IdealSheafData) (σ : ℕ → Γ(T, ⊤)) (j : ℕ) : X.IdealSheafData :=
  Z ⊔ ⨆ (l : ℕ) (_ : l < j), zeroSchemeOfSection X T (σ l)

theorem cutN_zero (Z : X.IdealSheafData) (σ : ℕ → Γ(T, ⊤)) : cutN T Z σ 0 = Z := by
  simp [cutN]

theorem cutN_succ (Z : X.IdealSheafData) (σ : ℕ → Γ(T, ⊤)) (j : ℕ) :
    cutN T Z σ (j + 1) = cutN T Z σ j ⊔ zeroSchemeOfSection X T (σ j) := by
  unfold cutN
  apply le_antisymm
  · refine sup_le (le_sup_left.trans le_sup_left) (iSup₂_le fun l hl => ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
    · exact le_sup_of_le_left (le_sup_of_le_right (le_iSup₂ (f := fun (l : ℕ) (_ : l < j) =>
        zeroSchemeOfSection X T (σ l)) l h))
    · subst h; exact le_sup_right
  · refine sup_le (sup_le le_sup_left ?_) ?_
    · exact le_sup_of_le_right (iSup₂_le fun l hl =>
        le_iSup₂ (f := fun (l : ℕ) (_ : l < j + 1) => zeroSchemeOfSection X T (σ l)) l
          (Nat.lt_succ_of_lt hl))
    · exact le_sup_of_le_right (le_iSup₂ (f := fun (l : ℕ) (_ : l < j + 1) =>
        zeroSchemeOfSection X T (σ l)) j (Nat.lt_succ_self j))

theorem cutN_congr (Z : X.IdealSheafData) {σ σ' : ℕ → Γ(T, ⊤)} (j : ℕ)
    (h : ∀ l, l < j → σ l = σ' l) : cutN T Z σ j = cutN T Z σ' j := by
  unfold cutN
  congr 1
  apply le_antisymm <;> refine iSup₂_le fun l hl => ?_
  · rw [h l hl]; exact le_iSup₂ (f := fun (l : ℕ) (_ : l < j) =>
      zeroSchemeOfSection X T (σ' l)) l hl
  · rw [← h l hl]; exact le_iSup₂ (f := fun (l : ℕ) (_ : l < j) =>
      zeroSchemeOfSection X T (σ l)) l hl

/-- Extension of a finite tuple by zeros. -/
def extSec {c : ℕ} (s : Fin c → Γ(T, ⊤)) : ℕ → Γ(T, ⊤) :=
  fun l => if h : l < c then s ⟨l, h⟩ else 0

theorem extSec_snoc_lt {c : ℕ} (t : Fin c → Γ(T, ⊤)) (y : Γ(T, ⊤)) (l : ℕ) (hl : l < c) :
    extSec T (Fin.snoc t y : Fin (c + 1) → Γ(T, ⊤)) l = extSec T t l := by
  have h1 : l < c + 1 := Nat.lt_succ_of_lt hl
  simp only [extSec, dif_pos hl, dif_pos h1]
  have : (⟨l, h1⟩ : Fin (c + 1)) = Fin.castSucc ⟨l, hl⟩ := rfl
  rw [this, Fin.snoc_castSucc]

theorem extSec_snoc_eq {c : ℕ} (t : Fin c → Γ(T, ⊤)) (y : Γ(T, ⊤)) :
    extSec T (Fin.snoc t y : Fin (c + 1) → Γ(T, ⊤)) c = y := by
  simp only [extSec, lt_add_iff_pos_right, Nat.lt_one_iff, pos_iff_ne_zero, ne_eq, one_ne_zero,
    not_false_eq_true, dite_true]
  have : (⟨c, Nat.lt_succ_self c⟩ : Fin (c + 1)) = Fin.last c := rfl
  rw [this, Fin.snoc_last]

/-- Stage `j ≤ min c d` of the chain of cuts of an integral `Z` of dimension `d`: dimension
`d - j`, integral while `j < d`. -/
def GoodAt (Z : X.IdealSheafData) (d c : ℕ) (s : Fin c → Γ(T, ⊤)) : Prop :=
  ∀ j, j ≤ c → j ≤ d →
    topologicalKrullDim (cutN T Z (extSec T s) j).subscheme = ((d - j : ℕ) : WithBot ℕ∞) ∧
    (j < d → IsIntegral (cutN T Z (extSec T s) j).subscheme)

theorem goodAt_zero (Z : X.IdealSheafData) (d : ℕ) (hZ : IsIntegral Z.subscheme)
    (hdim : topologicalKrullDim Z.subscheme = (d : WithBot ℕ∞)) (s : Fin 0 → Γ(T, ⊤)) :
    GoodAt T Z d 0 s := by
  intro j hj _
  obtain rfl : j = 0 := by omega
  rw [cutN_zero]
  exact ⟨by simpa using hdim, fun _ => hZ⟩

theorem goodAt_snoc (Z : X.IdealSheafData) (d c : ℕ) (t : Fin c → Γ(T, ⊤)) (y : Γ(T, ⊤))
    (ht : GoodAt T Z d c t)
    (hy : c + 1 ≤ d →
      topologicalKrullDim (cutN T Z (extSec T t) c ⊔ zeroSchemeOfSection X T y).subscheme =
        ((d - (c + 1) : ℕ) : WithBot ℕ∞) ∧
      (c + 1 < d → IsIntegral (cutN T Z (extSec T t) c ⊔ zeroSchemeOfSection X T y).subscheme)) :
    GoodAt T Z d (c + 1) (Fin.snoc t y : Fin (c + 1) → Γ(T, ⊤)) := by
  intro j hj hjd
  rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with h | h
  · rw [cutN_congr T Z j (σ' := extSec T t) (fun l hl => extSec_snoc_lt T t y l (by omega))]
    exact ht j (by omega) hjd
  · subst h
    rw [cutN_succ, cutN_congr T Z c (σ' := extSec T t) (fun l hl => extSec_snoc_lt T t y l hl),
      extSec_snoc_eq]
    exact hy hjd

end Cuts


theorem chain_dense [CharZero k] [IsProper f] (hL : Scheme.Modules.IsAmple X L) :
    ∃ n₀ : ℤ, 1 ≤ n₀ ∧ ∀ n : ℤ, n₀ ≤ n → ∀ {ι : Type u} [Finite ι] (Z : ι → X.IdealSheafData)
      (d : ι → ℕ), (∀ a, IsIntegral (Z a).subscheme) →
      (∀ a, topologicalKrullDim (Z a).subscheme = (d a : WithBot ℕ∞)) → ∀ (e : ℕ)
      [FiniteDimensional k (vanishingSections k f (W0 (X := X)) L n)],
      IsDense (k := k) (V := Fin e → vanishingSections k f (W0 (X := X)) L n) (fun s =>
        ∀ a, GoodAt (tensorPowModule X L n) (Z a) (d a) e (fun i => sec (s i))) := by
  haveI : Infinite k := CharZero.infinite k
  obtain ⟨n₀, hn₀1, hn₀⟩ := step_uniform f hL
  refine ⟨n₀, hn₀1, fun n hn ι _ Z d hint hdim e _ => ?_⟩
  induction e with
  | zero =>
    intro φ hφ ⟨s, hs⟩
    exact ⟨s, hs, fun a => goodAt_zero _ (Z a) (d a) (hint a) (hdim a) _⟩
  | succ c ih =>
    have hdense := isDense_snoc (k := k)
      (V := vanishingSections k f (W0 (X := X)) L n) (c := c)
      (fun t => ∀ a, GoodAt (tensorPowModule X L n) (Z a) (d a) c (fun i => sec (t i))) ih
      (fun t y => ∀ a, c + 1 ≤ d a →
        topologicalKrullDim (cutN (tensorPowModule X L n) (Z a) (extSec _ (fun i => sec (t i))) c ⊔
          zeroSchemeOfSection X (tensorPowModule X L n) (sec y)).subscheme =
          ((d a - (c + 1) : ℕ) : WithBot ℕ∞) ∧
        (c + 1 < d a → IsIntegral (cutN (tensorPowModule X L n) (Z a) (extSec _ (fun i => sec (t i))) c ⊔
          zeroSchemeOfSection X (tensorPowModule X L n) (sec y)).subscheme))
      (fun t ht => by
        refine Bertini.IsGeneral.forall_finite fun a => ?_
        by_cases hca : c + 1 ≤ d a
        · have hg := ht a c le_rfl (by omega)
          have := hn₀ n hn (cutN (tensorPowModule X L n) (Z a) (extSec _ (fun i => sec (t i))) c)
            (d a - c) (hg.2 (by omega)) (by rw [hg.1]) (by omega)
          refine this.mono fun y hy hc => ?_
          refine ⟨?_, fun hlt => hy.2 (by omega)⟩
          have e1 : d a - c - 1 = d a - (c + 1) := by omega
          rw [← e1]; exact hy.1
        · exact Bertini.isGeneral_true _ fun y h => absurd h hca)
    intro φ hφ hne
    obtain ⟨s, hs, h1, h2⟩ := hdense φ hφ hne
    refine ⟨s, hs, fun a => ?_⟩
    have hs' : s = Fin.snoc (Fin.init s) (s (Fin.last c)) := (Fin.snoc_init_self s).symm
    have : (fun i => sec (s i)) =
        (Fin.snoc (fun i => sec (Fin.init s i)) (sec (s (Fin.last c))) :
          Fin (c + 1) → Γ(tensorPowModule X L n, ⊤)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.init]
    rw [this]
    exact goodAt_snoc _ (Z a) (d a) c _ _ (h1 a) (h2 a)


section Transport

open Bertini.Tuple

variable {k : Type*} [Field k]

theorem isDense_of_linearEquiv [Infinite k] {V W : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (E : V ≃ₗ[k] W) {P : W → Prop} (h : IsDense (k := k) P) :
    IsDense (k := k) (fun v => P (E v)) := by
  intro φ hφ ⟨v, hv⟩
  have hψ : IsPolyFn (k := k) (fun w : W => φ (E.symm w)) := by
    have := hφ.comp_affine (E.symm : W →ₗ[k] V) 0
    simpa using this
  obtain ⟨w, hw, hPw⟩ := h _ hψ ⟨E v, by simpa using hv⟩
  exact ⟨E.symm w, hw, by simpa using hPw⟩

theorem cutN_iso {M N : X.Modules} (θ : M ≅ N) (Z : X.IdealSheafData) (σ : ℕ → Γ(M, ⊤))
    (j : ℕ) : cutN N Z (fun l => θ.hom.app ⊤ (σ l)) j = cutN M Z σ j := by
  unfold cutN
  congr 1
  apply le_antisymm <;> refine iSup₂_le fun l hl => ?_
  · rw [GProofs.zeroSchemeOfSection_iso θ (σ l)]
    exact le_iSup₂ (f := fun (l : ℕ) (_ : l < j) => zeroSchemeOfSection X M (σ l)) l hl
  · rw [← GProofs.zeroSchemeOfSection_iso θ (σ l)]
    exact le_iSup₂ (f := fun (l : ℕ) (_ : l < j) =>
      zeroSchemeOfSection X N (θ.hom.app ⊤ (σ l))) l hl

theorem cutUpTo_eq_cutN (M : X.Modules) (Z : X.IdealSheafData) {e : ℕ} (s : Fin e → Γ(M, ⊤))
    (j : ℕ) (hj : j ≤ e) : cutUpTo Z (fun _ : Fin e => M) s j = cutN M Z (extSec M s) j := by
  unfold cutUpTo cutN
  congr 1
  apply le_antisymm
  · refine iSup₂_le fun l hl => ?_
    have h1 : extSec M s l = s l := by simp [extSec, l.isLt]
    have := le_iSup₂ (f := fun (l : ℕ) (_ : l < j) => zeroSchemeOfSection X M (extSec M s l))
      (l : ℕ) hl
    rwa [h1] at this
  · refine iSup₂_le fun l hl => ?_
    have hle : l < e := lt_of_lt_of_le hl hj
    have h1 : extSec M s l = s ⟨l, hle⟩ := by simp [extSec, hle]
    rw [h1]
    exact le_iSup₂ (f := fun (l : Fin e) (_ : (l : ℕ) < j) => zeroSchemeOfSection X M (s l))
      ⟨l, hle⟩ hl

end Transport

end KLOS.Chain

end
