module

public import CFSG.RankThree.PartOne.KS.LyFiveY
public import CFSG.RankThree.PartOne.KS.LyFiveCheck
public import CFSG.RankThree.PartOne.KS.LyFiveCore

/-!
# Ly 5B: `C(y)` has no element of order `25`
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.RankThree.PartOne.LyFive CFSG.RankThree.Native
  Subgroup

theorem no25_y_aux
    (hcomm : lyYCommOK = true)
    (hle : Nat.card (Subgroup.centralizer ({lyFiveVJ 0 * lyFiveVJ 1} : Set J)) ≤ 3750) :
    ∀ h ∈ Subgroup.centralizer ({lyFiveVJ 0 * lyFiveVJ 1} : Set J), orderOf h ≠ 25 := by
  obtain ⟨-, -, -, -, h5, h6, -, -, -, h10, -, -, -, -, -, -, -, -, -⟩ :=
    lyFiveMRelJ.local_structure lyFiveCertJ
  obtain ⟨φ, hφ, -, -, -, ρ, hρ, hρA, hρB, hρker, -⟩ := h10
  obtain ⟨hc1, hc2⟩ := lyYComm_facts hcomm
  have ha : lyFiveAJ ∈ Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hb : lyFiveBJ ∈ Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  obtain ⟨hCM, hcard, -⟩ := y_core (G := J) lyFiveQRelJ (Subgroup.closure ({lyFiveAJ, lyFiveBJ} : Set J)) ha hb h5 h6
    φ hφ ρ lyFiveAbar lyFiveBbar hρ hρA hρB hρker hc1 hc2 dLifts_let dLifts_card dLifts_dist
    dLifts_fix hle
  set y : J := lyFiveVJ 0 * lyFiveVJ 1 with hy
  set C := Subgroup.centralizer ({y} : Set J) with hC
  set Q := fiveQ lyFiveXJ lyFiveVJ with hQ
  have hyQ : y ∈ Q :=
    Subgroup.mul_mem _ (FiveQRel.v_mem (x := lyFiveXJ) (v := lyFiveVJ) 0)
      (FiveQRel.v_mem (x := lyFiveXJ) (v := lyFiveVJ) 1)
  have h625 := card_centralizer_fiveQ_ge lyFiveQRelJ hyQ
  -- N = C ⊓ Q inside C
  let N : Subgroup C := (C ⊓ Q).subgroupOf C
  have hNn : N.Normal := by
    constructor
    intro n hn g
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf] at hn ⊢
    refine ⟨C.mul_mem (C.mul_mem g.2 hn.1) (C.inv_mem g.2), ?_⟩
    have := (h6.conj_mem ⟨(n : J), hCM n.2⟩ ?_ ⟨(g : J), hCM g.2⟩)
    · simpa [Subgroup.mem_subgroupOf] using this
    · exact (Subgroup.mem_subgroupOf).2 hn.2
  have hNcard : Nat.card N = Nat.card (C ⊓ Q : Subgroup J) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  have hNp : ∀ n : N, (n : C) ^ 5 = 1 := by
    intro n
    apply Subtype.ext
    have := (Subgroup.mem_inf.1 n.2).2
    exact lyFiveQRelJ.pow_five_of_mem this
  have hNP : IsPGroup 5 N := by
    intro n
    exact ⟨1, by rw [pow_one]; exact Subtype.ext (hNp n)⟩
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨k, hk⟩ := hNP.exists_card_eq
  have hmul := N.card_mul_index
  rw [hk, hcard] at hmul
  have h625' : 625 ≤ 5 ^ k := hk ▸ hNcard ▸ h625
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have : 5 ^ k ≤ 5 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    omega
  have hk5 : ¬ 5 ≤ k := by
    intro h5k
    have : 5 ^ 5 ∣ 5 ^ k := pow_dvd_pow 5 h5k
    have : 3125 ∣ 3750 := hmul ▸ Dvd.dvd.mul_right this _
    omega
  have hk' : k = 4 := by omega
  subst hk'
  have hidx : N.index = 6 := by omega
  intro h hh hord
  have h6' : (⟨h, hh⟩ : C) ^ N.index ∈ N := Subgroup.pow_index_mem N _
  rw [hidx] at h6'
  have h30 : h ^ 30 = 1 := by
    have h5' := hNp ⟨_, h6'⟩
    have e := congrArg (fun z : C => (z : J)) h5'
    simp only [OneMemClass.coe_one] at e
    rw [← e, ← pow_mul]
    rfl
  have := orderOf_dvd_of_pow_eq_one h30
  rw [hord] at this
  omega

theorem no25_y : ∀ h ∈ Subgroup.centralizer ({lyFiveVJ 0 * lyFiveVJ 1} : Set J), orderOf h ≠ 25 :=
  no25_y_aux lyFive_check_class.2.2 (lyFive_card_y ▸ le_refl _)

end CFSG.LeanEval.Ore.LyR3
