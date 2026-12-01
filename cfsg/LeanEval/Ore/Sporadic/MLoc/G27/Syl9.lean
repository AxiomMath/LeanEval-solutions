module

public import LeanEval.Ore.Sporadic.MLoc.G27.Orbit
public import CFSG.Certificates.Kernel.M3BSyl.Syl
public import Certificates.Kernel.M3BSyl.Sylow

/-!
# H_27b: order-9 elements of the Sylow 3-subgroup of `rhoL.range` are conjugate to `ρ(h)`

`sylFact9_of_checks` is `sylFact_of_checks` (corpus `Certificates/Kernel/M3BSyl/Syl.lean`) with the
conclusion changed: besides the class forest of the Sylow subgroup `S = clo Us` (16 classes of
elements of order 9), it uses the conjugators `cp9` of the 16 roots to the matrix of `h`.
-/

public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.KC.M3BS

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.KC.M3BF (vz GoodRow Ins slpNodes slpWT)
open Timmesfeld.M3B (WT sigW tMats)

@[expose] noncomputable def r9cChk (gs : List MatK) (ph cp : List Ins) (r9c : List (ℕ × ℕ))
    (r9 : List ℕ) : Bool :=
  (fun ns => r9.all (fun r => r9c.any (fun q => q.1 == r)) &&
    r9c.all (fun q => Nat.blt q.1 2187 && Nat.blt q.2 ns.length &&
      (fun X => mmK (nfK gs (digs q.1)) X == mmK X (matSLP letK ph)) (ns.getD q.2 idK)))
    (nodesK letK cp)

theorem r9cChk_spec {gs : List MatK} {ph cp : List Ins} {r9c : List (ℕ × ℕ)} {r9 : List ℕ}
    (h : r9cChk gs ph cp r9c r9 = true) :
    ∀ r ∈ r9, ∃ q ∈ r9c, q.1 = r ∧ q.1 < 2187 ∧ q.2 < (nodesK letK cp).length ∧
      mmK (nfK gs (digs r)) ((nodesK letK cp).getD q.2 idK) =
        mmK ((nodesK letK cp).getD q.2 idK) (matSLP letK ph) := by
  unfold r9cChk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, Nat.blt_eq] at h
  obtain ⟨hcov, hall⟩ := h
  intro r hr
  obtain ⟨q, hq, hqr⟩ := hcov r hr
  obtain ⟨⟨h1, h2⟩, h3⟩ := hall q hq
  refine ⟨q, hq, hqr, h1, h2, ?_⟩
  rw [← hqr]
  exact h3

theorem cube_of_conj {R X T : Matrix (Fin 12) (Fin 12) (ZMod 3)} (h : R * X = X * T)
    (hT : T ^ 3 = 1) : R ^ 3 * X = X := by
  have h2 : R * (X * T) = X * T * T := by rw [← Matrix.mul_assoc, h]
  have h3 : R * (X * T * T) = X * T * T * T := by rw [← Matrix.mul_assoc, h2]
  calc R ^ 3 * X = R * (R * (R * X)) := by
        simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    _ = R * (R * (X * T)) := by rw [h]
    _ = R * (X * T * T) := by rw [h2]
    _ = X * T * T * T := h3
    _ = X * T ^ 3 := by simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
    _ = X := by rw [hT, Matrix.mul_one]

theorem conj_step {G : Type*} [Group G] (s y R X H : G) (hsr : s⁻¹ * y * s = R)
    (hm : R * X = X * H) : (s * X)⁻¹ * y * (s * X) = H := by
  calc (s * X)⁻¹ * y * (s * X) = X⁻¹ * (s⁻¹ * y * s) * X := by group
    _ = X⁻¹ * (R * X) := by rw [hsr]; group
    _ = H := by rw [hm]; group

theorem conj_finish {G H : Type*} [Group G] [Group H] (ρ : G →* H) (a b : G) (s y R X Hh : H)
    (ha : ρ a = s) (hb : ρ b = X) (hsr : s⁻¹ * y * s = R) (hm : R * X = X * Hh) :
    (ρ (a * b))⁻¹ * y * ρ (a * b) = Hh := by
  rw [map_mul, ha, hb]
  exact conj_step s y R X Hh hsr hm

theorem sylFact9_of_checks {gp : List Ins} {gi : List ℕ} {gs : List MatK} {tp : List (List Ins)}
    {tk : List MatK} {pc : List (ℕ × ℕ × List ℕ)} {v : ℕ} {us : List ℕ} {wv : List (List ℕ)}
    {wu : List (List (List ℕ))} {ko : List ℕ} {cp : List Ins} {r3 : List (ℕ × ℕ × ℕ)}
    {r9 : List ℕ} {fr : List (ℕ × ℕ × ℕ)} {ph cp9 : List Ins} {r9c : List (ℕ × ℕ)}
    (hlet : letChk = true) (hgen : genChk gp gi gs = true) (ht : tChk tp tk = true)
    (htw : tp.map slpWT = sigW.toList) (hpc : pcChk gs pc = true) (hu : uChk v us gs = true)
    (hwv : walkChk gs v wv = true) (hwu : walksChk gs us wu = true) (hko : ordChk wv ko = true)
    (hfor : forestW gs wv wu (r3.map Prod.fst ++ r9) fr = true)
    (hr3 : r3Chk gs tk cp r3 = true) (hr9 : r9Chk gs v r9 = true)
    (hr9c : r9cChk gs ph cp9 r9c r9 = true)
    (hT3 : ∀ j < 3, (toMatrix (tMats ())[j]!) ^ 3 = 1) :
    ∃ S : Subgroup (GL (Fin 12) (ZMod 3)), S ≤ rhoL.range ∧ Nat.card S = 3 ^ 7 ∧
      ∀ y ∈ S, y ^ 3 ≠ 1 → ∃ g : tbL, (rhoL g)⁻¹ * y * rhoL g =
        rhoL ⟨evalG letterG (slpWT ph), tbL_mem_evalG _⟩ := by
  classical
  obtain ⟨hgl, hgw⟩ := genChk_spec hlet hgen
  obtain ⟨Us, hU, hUr⟩ := exists_units hgw
  have hUl : Us.length = 7 := by rw [← hU.length_eq, hgl]
  have hUk : ∀ k < 7, RepU (gs.getD k idK) (Us.getD k 1) := fun k hk =>
    forall2_getD hU idK 1 k (by omega)
  have hSr : clo Us ≤ rhoL.range := by
    rw [clo, Subgroup.closure_le]
    exact fun u hu => hUr u hu
  have hUS : ∀ k < 7, Us.getD k 1 ∈ clo Us := fun k hk => Subgroup.subset_closure (by
    change Us.getD k 1 ∈ Us
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _)
  have hNS : ∀ n, nfL Us (digs n) ∈ clo Us := fun n => nfL_mem_clo Us (digs n)
  have hrel : ∀ i (hi : i < Us.length), Us[i] ^ 3 ∈ clo (Us.drop (i + 1)) ∧
      ∀ w ∈ Us.drop (i + 1), Us[i]⁻¹ * w * Us[i] ∈ clo (Us.drop (i + 1)) := by
    intro i hi
    have hi7 : i < 7 := by omega
    have hUi := hUk i hi7
    have eUi : Us[i] = Us.getD i 1 := (List.getD_eq_getElem _ _ hi).symm
    rw [eUi]
    constructor
    · obtain ⟨es, -, hz, h3, -⟩ := pcChk_spec hpc (le_refl i) hi7
      have hm := congrArg toMatK (h3 rfl)
      rw [toMatK_mmK (goodMat_mmK _ hUi.1.1).1 hUi.1, toMatK_mmK hUi.1.1 hUi.1, (nfK_rep hU es).2,
        hUi.2] at hm
      have e : Us.getD i 1 ^ 3 = nfL Us es :=
        Units.ext (by rw [Units.val_pow_eq_pow_val, ← hm, pow_three, Matrix.mul_assoc])
      rw [e, nfL_drop (i + 1) Us es hz]
      exact nfL_mem_clo _ _
    · intro w hw
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hw
      rw [List.getElem_drop]
      have hj : i + 1 + k < Us.length := by simp at hk; omega
      rw [← List.getD_eq_getElem _ 1 hj]
      obtain ⟨es, -, hz, -, hr⟩ := pcChk_spec hpc (by omega : i ≤ i + 1 + k) (by omega)
      have hm := congrArg toMatK (hr (by omega))
      have hUj := hUk (i + 1 + k) (by omega)
      rw [toMatK_mmK hUj.1.1 hUi.1, toMatK_mmK hUi.1.1 (nfK_rep hU es).1, (nfK_rep hU es).2,
        hUi.2, hUj.2] at hm
      have e : Us.getD (i + 1 + k) 1 * Us.getD i 1 = Us.getD i 1 * nfL Us es :=
        Units.ext (by rw [Units.val_mul, Units.val_mul, hm])
      have e2 : (Us.getD i 1)⁻¹ * Us.getD (i + 1 + k) 1 * Us.getD i 1 = nfL Us es := by
        rw [mul_assoc, e, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [e2, nfL_drop (i + 1) Us es hz]
      exact nfL_mem_clo _ _
  have hsurj : ∀ x ∈ clo Us, ∃ n < 2187, x = nfL Us (digs n) := by
    intro x hx
    obtain ⟨es, hl, hlt, rfl⟩ := pc_nf Us hrel x hx
    obtain ⟨n, hn, hd⟩ := digs_surj es (by omega) hlt
    exact ⟨n, hn, by rw [hd]⟩
  obtain ⟨hvg, hus⟩ := uChk_spec hu
  have hwv' := walk_spec hU hUl hvg hwv
  obtain ⟨-, -, hwk⟩ := walksChk_spec hwu
  have huk : ∀ k < 3, GoodRow (us.getD k 0) ∧ vz (us.getD k 0) =
      Matrix.vecMul (vz v) ((Us.getD k 1 : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
    intro k hk
    have e : us.getD k 0 = vmK v (gs.getD k idK) := by
      rw [hus, M3BF.getD_map_lt (d := idK) (by simp [hgl]; omega),
        List.getD_eq_getElem _ _ (by simp [hgl]; omega), List.getElem_take,
        List.getD_eq_getElem _ _ (by omega)]
    rw [e, vz_vmK (hUk k (by omega)).1, (hUk k (by omega)).2]
    exact ⟨goodRow_vmK _ _, rfl⟩
  have hwu' : ∀ k < 3, ∀ p < 2187, vz (getW (wu.getD k []) p) =
      Matrix.vecMul (vz v) ((Us.getD k 1 * nfL Us (digs p) : GL (Fin 12) (ZMod 3)) :
        Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
    intro k hk p hp
    rw [(walk_spec hU hUl (huk k hk).1 (hwk k hk) p hp).2, (huk k hk).2, Matrix.vecMul_vecMul,
      ← Units.val_mul]
  have hinjN : ∀ n < 2187, ∀ m < 2187,
      Matrix.vecMul (vz v) ((nfL Us (digs n) : GL (Fin 12) (ZMod 3)) :
        Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      Matrix.vecMul (vz v) ((nfL Us (digs m) : GL (Fin 12) (ZMod 3)) :
        Matrix (Fin 12) (Fin 12) (ZMod 3)) → n = m := by
    intro n hn m hm h
    rw [← (hwv' n hn).2, ← (hwv' m hm).2] at h
    exact ordChk_spec hko hn hm (goodRow_inj (hwv' n hn).1 (hwv' m hm).1 h)
  have hinj : ∀ x ∈ clo Us, ∀ y ∈ clo Us,
      Matrix.vecMul (vz v) ((x : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      Matrix.vecMul (vz v) ((y : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) →
      x = y := by
    intro x hx y hy h
    obtain ⟨n, hn, rfl⟩ := hsurj x hx
    obtain ⟨m, hm, rfl⟩ := hsurj y hy
    rw [hinjN n hn m hm h]
  have hcard : Nat.card (clo Us) = 3 ^ 7 := by
    have hbij : Function.Bijective (fun n : Fin 2187 => (⟨nfL Us (digs n), hNS n⟩ : clo Us)) := by
      refine ⟨fun a b hab => Fin.ext (hinjN a a.isLt b b.isLt ?_), fun x => ?_⟩
      · have := congrArg (fun z : clo Us => Matrix.vecMul (vz v)
          (((z : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))) hab
        simpa using this
      · obtain ⟨n, hn, hx⟩ := hsurj x x.2
        exact ⟨⟨n, hn⟩, Subtype.ext hx.symm⟩
    rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num
  have hreach : ∀ n, 0 < n → n < 2187 → n < 2187 ∧ ∃ s ∈ clo Us, ∃ r ∈ r3.map Prod.fst ++ r9,
      s⁻¹ * nfL Us (digs n) * s = nfL Us (digs r) := by
    refine forestW_spec hfor _ ?_ ?_
    · intro r hr
      refine ⟨?_, 1, one_mem _, r, hr, by simp⟩
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
        exact (r3Chk_spec hr3 q hq).1
      · exact (r9Chk_spec hr9 r hr).1
    · rintro n p k hn hk he ⟨hp, s, hs, r, hr, hsr⟩
      have hUk' := hUk k (by omega)
      refine ⟨hn, Us.getD k 1 * s, mul_mem (hUS k (by omega)) hs, r, hr, ?_⟩
      have hv := congrArg vz he
      rw [vz_vmK hUk'.1, (hwv' n hn).2, hUk'.2, Matrix.vecMul_vecMul, ← Units.val_mul,
        hwu' k hk p hp] at hv
      have e := hinj _ (mul_mem (hNS n) (hUS k (by omega))) _ (mul_mem (hUS k (by omega)) (hNS p)) hv
      rw [← hsr]
      calc (Us.getD k 1 * s)⁻¹ * nfL Us (digs n) * (Us.getD k 1 * s)
          = s⁻¹ * ((Us.getD k 1)⁻¹ * (nfL Us (digs n) * Us.getD k 1)) * s := by group
        _ = s⁻¹ * nfL Us (digs p) * s := by
          rw [e]
          group
  refine ⟨clo Us, hSr, hcard, fun y hy hy3 => ?_⟩
  obtain ⟨n, hn, rfl⟩ := hsurj y hy
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by rw [digs_zero, nfL_replicate, one_pow]) hy3
    · exact h
  obtain ⟨-, s, hs, r, hr, hsr⟩ := hreach n hn0 hn
  rcases List.mem_append.1 hr with hr | hr
  · exfalso
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    obtain ⟨-, hj3, hi, hmm⟩ := r3Chk_spec hr3 q hq
    have hX := node_rep (rep_letter hlet) cp hi
    have hX' := coe_rhoL_word ((slpNodes cp).getD q.2.2 (.gen 0))
    rw [← hX.2] at hX'
    have ht' := tChk_spec hlet ht htw q.2.1 hj3
    have hm := congrArg toMatK hmm
    rw [toMatK_mmK (nfK_rep hU _).1.1 hX.1, toMatK_mmK hX.1.1 ht'.1, (nfK_rep hU _).2, ht'.2,
      ← hX'] at hm
    set Xg := rhoL ⟨evalG letterG ((slpNodes cp).getD q.2.2 (.gen 0)), tbL_mem_evalG _⟩ with hXg
    have hc := cube_of_conj hm (hT3 q.2.1 hj3)
    have hR3 : nfL Us (digs q.1) ^ 3 = 1 := by
      have : nfL Us (digs q.1) ^ 3 * Xg = 1 * Xg := by
        apply Units.ext
        rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, hc, Units.val_one,
          Matrix.one_mul]
      exact mul_right_cancel this
    apply hy3
    have e : nfL Us (digs n) = s * nfL Us (digs q.1) * s⁻¹ := by
      rw [← hsr]; group
    rw [e, conj_pow, hR3]; group
  · obtain ⟨q, hq, rfl, hq1, hq2, hmm⟩ := r9cChk_spec hr9c r hr
    have hX := node_rep (rep_letter hlet) cp9 hq2
    have hX' := coe_rhoL_word ((slpNodes cp9).getD q.2 (.gen 0))
    rw [← hX.2] at hX'
    have hH := matSLP_rep (rep_letter hlet) ph
    obtain ⟨a, ha⟩ := hSr hs
    refine ⟨a * ⟨_, tbL_mem_evalG ((slpNodes cp9).getD q.2 (.gen 0))⟩, ?_⟩
    have hm := congrArg toMatK hmm
    rw [toMatK_mmK (nfK_rep hU _).1.1 hX.1, toMatK_mmK hX.1.1 hH.1, (nfK_rep hU _).2, hH.2,
      ← hX'] at hm
    set Xg := rhoL ⟨evalG letterG ((slpNodes cp9).getD q.2 (.gen 0)), tbL_mem_evalG _⟩ with hXg
    set Hg := rhoL ⟨evalG letterG (slpWT ph), tbL_mem_evalG _⟩ with hHg
    have hHc : ((Hg : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
        toMatrix (Timmesfeld.M3B.matOf Timmesfeld.M3B.LM (slpWT ph)) := coe_rhoL_word (slpWT ph)
    have hmU : nfL Us (digs q.1) * Xg = Xg * Hg := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hm, hHc]
    exact conj_finish rhoL a _ s _ _ Xg Hg ha rfl hsr hmU

end CFSG.KC.M3BS
