module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.FiniteOrbits
public import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjRatios

set_option maxSynthPendingDepth 3

/-!
# Order-vector differences of sections along the codimension-one points of `B` (Y-level)

For an invertible `M` on a locally Noetherian `Y` and sections `σ₁ σ₂` of `M`, the integer
`dOrd M b σ₁ σ₂ = ord_b(coef σ₂) - ord_b(coef σ₁)` (`ord_b` the discrete valuation of the DVR stalk
at a regular codimension-one point `b`) is the order at `b` of the rational function `σ₂/σ₁`.  It is
additive for the product `mulSections` of sections of tensor powers (via the *cross-multiplied*
local ratio relations, so no trivialization of the powers has to be compared), and vanishes
for all `b ∈ Jset B` exactly when `σ₁, σ₂` (with zero sets in `B`, `B ∩ Σ = ∅`) differ by a unit.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.ZO

variable {Y : Scheme.{u}}

open Classical in
/-- The discrete valuation (as an integer) on the stalk at `b`, `0` unless `b` is a regular
codimension-one point. -/
def stalkOrd [IsLocallyNoetherian Y] (b : Y) (c : Y.presheaf.stalk b) : ℤ :=
  if h : ringKrullDim (Y.presheaf.stalk b) = 1 ∧ IsRegularLocalRing (Y.presheaf.stalk b) then
    haveI := h.2
    haveI : IsDomain (Y.presheaf.stalk b) := IsRegularLocalRing.isDomain _
    haveI : IsDiscreteValuationRing (Y.presheaf.stalk b) :=
      ((isDiscreteValuationRing_tfae_of_ringKrullDim_eq_one _ h.1).out 1 3).1 h.2
    ((IsDiscreteValuationRing.addVal (Y.presheaf.stalk b) c).toNat : ℤ)
  else 0

/-- Multiplicativity of `stalkOrd` on nonzero elements. -/
theorem stalkOrd_mul [IsLocallyNoetherian Y] {b : Y}
    (h : ringKrullDim (Y.presheaf.stalk b) = 1 ∧ IsRegularLocalRing (Y.presheaf.stalk b))
    {c c' : Y.presheaf.stalk b} (hc : c ≠ 0) (hc' : c' ≠ 0) :
    stalkOrd b (c * c') = stalkOrd b c + stalkOrd b c' := by
  haveI := h.2
  haveI : IsDomain (Y.presheaf.stalk b) := IsRegularLocalRing.isDomain _
  haveI : IsDiscreteValuationRing (Y.presheaf.stalk b) :=
    ((isDiscreteValuationRing_tfae_of_ringKrullDim_eq_one _ h.1).out 1 3).1 h.2
  unfold stalkOrd
  rw [dif_pos h, dif_pos h, dif_pos h]
  have h1 : IsDiscreteValuationRing.addVal (Y.presheaf.stalk b) c ≠ ⊤ := by
    simpa [IsDiscreteValuationRing.addVal_eq_top_iff] using hc
  have h2 : IsDiscreteValuationRing.addVal (Y.presheaf.stalk b) c' ≠ ⊤ := by
    simpa [IsDiscreteValuationRing.addVal_eq_top_iff] using hc'
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h2
  rw [(IsDiscreteValuationRing.addVal (Y.presheaf.stalk b)).map_mul, ← hm, ← hn]
  rw [← Nat.cast_add (R := ℕ∞), ENat.toNat_coe, ENat.toNat_coe, ENat.toNat_coe]
  push_cast
  rfl

/-- Comparison of orders gives divisibility. -/
theorem dvd_of_stalkOrd_le [IsLocallyNoetherian Y] {b : Y}
    (h : ringKrullDim (Y.presheaf.stalk b) = 1 ∧ IsRegularLocalRing (Y.presheaf.stalk b))
    {c c' : Y.presheaf.stalk b} (hc : c ≠ 0) (hc' : c' ≠ 0) (hle : stalkOrd b c ≤ stalkOrd b c') :
    c ∣ c' := by
  haveI := h.2
  haveI : IsDomain (Y.presheaf.stalk b) := IsRegularLocalRing.isDomain _
  haveI : IsDiscreteValuationRing (Y.presheaf.stalk b) :=
    ((isDiscreteValuationRing_tfae_of_ringKrullDim_eq_one _ h.1).out 1 3).1 h.2
  unfold stalkOrd at hle
  rw [dif_pos h, dif_pos h] at hle
  have h1 : IsDiscreteValuationRing.addVal (Y.presheaf.stalk b) c ≠ ⊤ := by
    simpa [IsDiscreteValuationRing.addVal_eq_top_iff] using hc
  have h2 : IsDiscreteValuationRing.addVal (Y.presheaf.stalk b) c' ≠ ⊤ := by
    simpa [IsDiscreteValuationRing.addVal_eq_top_iff] using hc'
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h2
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, ← hm, ← hn]
  rw [← hm, ← hn] at hle
  simp only [ENat.toNat_coe] at hle
  exact_mod_cast hle

variable (M : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]

/-- The order at `b` of the rational function `σ₂ / σ₁`. -/
def dOrd [IsLocallyNoetherian Y] (b : Y) (σ₁ σ₂ : Γ(M, ⊤)) : ℤ :=
  stalkOrd b (coef M b σ₂) - stalkOrd b (coef M b σ₁)

theorem dOrd_swap [IsLocallyNoetherian Y] (b : Y) (σ₁ σ₂ : Γ(M, ⊤)) :
    dOrd M b σ₂ σ₁ = - dOrd M b σ₁ σ₂ := by
  unfold dOrd; ring

/-- **Existence of a ratio witness.** -/
theorem exists_ratio (b : Y) (σ₁ σ₂ : Γ(M, ⊤)) :
    ∃ (V : Y.Opens) (hb : b ∈ V) (p q : Γ(Y, V)),
      q • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ₂ =
        p • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ₁ ∧
      Y.presheaf.germ V b hb p = coef M b σ₂ ∧ Y.presheaf.germ V b hb q = coef M b σ₁ := by
  have e1 := res_eq_coef_smul M b σ₁
  have e2 := res_eq_coef_smul M b σ₂
  set T := locTriv M b
  set a₁ := T.e (M.presheaf.map (homOfLE (le_top : T.V ≤ ⊤)).op σ₁) with ha₁
  set a₂ := T.e (M.presheaf.map (homOfLE (le_top : T.V ≤ ⊤)).op σ₂) with ha₂
  refine ⟨T.V, T.hb, a₂, a₁, ?_, rfl, rfl⟩
  rw [e1, e2, smul_smul, smul_smul, mul_comm]

/-- **Local ratio relations transfer to the stalk coefficients** (cross-multiplied form).  The
cancellation uses `eq_zero_of_smul_res_eq_zero` for the global section `σ₁`, whose zero set avoids
`Σ(Y)`. -/
theorem germ_relation [IsReduced Y] [IsLocallyNoetherian Y] (b : Y) {σ₁ σ₂ : Γ(M, ⊤)}
    (hσ₁ : Disjoint (zeroSetOf M σ₁) (Sigma Y))
    (V : Y.Opens) (hb : b ∈ V) (p q : Γ(Y, V))
    (hpq : q • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ₂ =
      p • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ₁) :
    Y.presheaf.germ V b hb q * coef M b σ₂ = Y.presheaf.germ V b hb p * coef M b σ₁ := by
  set T := locTriv M b with hT
  set W' : Y.Opens := V ⊓ T.V with hW'
  have hbW' : b ∈ W' := ⟨hb, T.hb⟩
  have hWV : W' ≤ T.V := inf_le_right
  have hWV' : W' ≤ V := inf_le_left
  set a₁ := T.e (M.presheaf.map (homOfLE (le_top : T.V ≤ ⊤)).op σ₁) with ha₁
  set a₂ := T.e (M.presheaf.map (homOfLE (le_top : T.V ≤ ⊤)).op σ₂) with ha₂
  set g' := M.presheaf.map (homOfLE hWV).op (T.e.symm 1) with hg'
  have k₁ := res_eq_smul_gen M b σ₁ hWV
  have k₂ := res_eq_smul_gen M b σ₂ hWV
  have hpq' := congrArg (M.presheaf.map (homOfLE hWV').op) hpq
  rw [map_smul_res M hWV', map_smul_res M hWV', Scheme.Modules.map_map_le_top M σ₁ hWV',
    Scheme.Modules.map_map_le_top M σ₂ hWV', k₁, k₂, smul_smul, smul_smul] at hpq'
  set Q := Y.presheaf.map (homOfLE hWV').op q
  set P := Y.presheaf.map (homOfLE hWV').op p
  set A₁ := Y.presheaf.map (homOfLE hWV).op a₁
  set A₂ := Y.presheaf.map (homOfLE hWV).op a₂
  have hr : (Q * A₂ - P * A₁) • M.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op σ₁ = 0 := by
    rw [k₁, smul_smul, mul_comm (Q * A₂ - P * A₁) A₁, mul_smul, sub_smul, hpq', sub_self,
      smul_zero]
  have hr0 := eq_zero_of_smul_res_eq_zero M σ₁ hσ₁ W' _ hr
  have h2 : Q * A₂ = P * A₁ := sub_eq_zero.1 hr0
  have g1 : ∀ (x : Γ(Y, V)), Y.presheaf.germ W' b hbW' (Y.presheaf.map (homOfLE hWV').op x) =
      Y.presheaf.germ V b hb x := fun x => TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hWV') b hbW' x
  have g2 : ∀ (x : Γ(Y, T.V)), Y.presheaf.germ W' b hbW' (Y.presheaf.map (homOfLE hWV).op x) =
      Y.presheaf.germ T.V b T.hb x := fun x => TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hWV) b hbW' x
  have := congrArg (Y.presheaf.germ W' b hbW') h2
  rw [map_mul, map_mul, g1, g1, g2, g2] at this
  exact this

/-- **Local ratio relations determine `dOrd`.** -/
theorem dOrd_eq_of_ratio [IsReduced Y] [IsLocallyNoetherian Y] {b : Y}
    (h : ringKrullDim (Y.presheaf.stalk b) = 1 ∧ IsRegularLocalRing (Y.presheaf.stalk b))
    {σ₁ σ₂ : Γ(M, ⊤)} (hσ₁ : Disjoint (zeroSetOf M σ₁) (Sigma Y))
    (hσ₂ : Disjoint (zeroSetOf M σ₂) (Sigma Y))
    (V : Y.Opens) (hb : b ∈ V) (p q : Γ(Y, V))
    (hpq : q • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ₂ =
      p • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ₁)
    (hp : Y.presheaf.germ V b hb p ≠ 0) (hq : Y.presheaf.germ V b hb q ≠ 0) :
    dOrd M b σ₁ σ₂ = stalkOrd b (Y.presheaf.germ V b hb p) - stalkOrd b (Y.presheaf.germ V b hb q) := by
  have hrel := germ_relation M b hσ₁ V hb p q hpq
  have c₁ := coef_ne_zero M b σ₁ hσ₁
  have c₂ := coef_ne_zero M b σ₂ hσ₂
  have := congrArg (stalkOrd b) hrel
  rw [stalkOrd_mul h hq c₂, stalkOrd_mul h hp c₁] at this
  unfold dOrd
  linarith

/-- **Vanishing of all order differences along `Jset B` gives a unit multiple.** -/
theorem assoc_of_dOrd_eq_zero {k : Type u} [Field k] [IsReduced Y] [IsLocallyNoetherian Y]
    (g : Y ⟶ Spec (.of k)) [IsProper g] (B : Set Y) (hB : IsClosed B)
    (hSig : Disjoint B (Sigma Y)) (σ₁ σ₂ : Γ(M, ⊤)) (hs₁ : zeroSetOf M σ₁ ⊆ B)
    (hs₂ : zeroSetOf M σ₂ ⊆ B) (hzero : ∀ b ∈ Jset B, dOrd M b σ₁ σ₂ = 0) :
    AssocSec M σ₁ σ₂ := by
  have hd : Disjoint (zeroSetOf M σ₁) (Sigma Y) := hSig.mono_left hs₁
  have hd' : Disjoint (zeroSetOf M σ₂) (Sigma Y) := hSig.mono_left hs₂
  obtain ⟨r, hr⟩ := exists_global_coeff M σ₁ σ₂ hd fun b hb => by
    have hbJ := minPt_mem_Jset M B hB hSig σ₁ hs₁ hb
    obtain ⟨h1, h2⟩ := minPt_dim_one_regular M σ₁ hd b hb
    refine locDvd_of_dvd_coef M (dvd_of_stalkOrd_le ⟨h1, h2⟩ (coef_ne_zero M b σ₁ hd)
      (coef_ne_zero M b σ₂ hd') ?_)
    have := hzero b hbJ
    unfold dOrd at this
    linarith
  exact ⟨(isUnit_of_smul_eq' M g hd' r hr).unit, hr.symm⟩

end KLOS.Lsim.ZO

end
