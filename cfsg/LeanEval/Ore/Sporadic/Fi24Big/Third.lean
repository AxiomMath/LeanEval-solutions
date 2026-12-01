module

public import LeanEval.Ore.Sporadic.Fi24Big.T0Tab
public import LeanEval.Ore.Sporadic.Fi24Big.Orb1
public import LeanEval.Ore.Sporadic.Fi24Big.Label
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.All
public import LeanEval.Ore.Sporadic.Fi24Big.Final

/-!
# Fi24' third point: `tPerm` in relabelled coordinates

`Tr r = π (tNat (π r))` is the corpus involution `tPerm` (conjugation of the transposition points by the root
transposition `tR`) in relabelled coordinates.  `cl_Tr`: `cl (π (Tr r)) = tR * cl (π r) * tR`; `Tr_comm`: `Tr`
commutes with every relabelled letter fixing `0`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.KC.Enum CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th
  CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native CFSG.Sporadic.Fi24.Native

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem piI_zero : piI 0 = 0 :=
  piI_gen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- `tPerm` in relabelled coordinates -/
@[expose] def Tr (r : ℕ) : ℕ := piI (tNat (piI r))

theorem tNat_lt {k : ℕ} (hk : k < 306936) : tNat k < 306936 := by
  unfold tNat; rw [dif_pos hk]; exact (tPerm ⟨k, hk⟩).isLt

theorem tNat_tNat {k : ℕ} (hk : k < 306936) : tNat (tNat k) = k := by
  unfold tNat
  rw [dif_pos hk, dif_pos (tPerm ⟨k, hk⟩).isLt]
  exact congrArg Fin.val (tPerm_tPerm ⟨k, hk⟩)

theorem cl_tNat {k : ℕ} (hk : k < 306936) : cl (tNat k) = tR * cl k * tR := by
  have h1 : tNat k < 306936 := tNat_lt hk
  unfold cl
  rw [dif_pos h1, dif_pos hk]
  have : (⟨tNat k, h1⟩ : Fin 306936) = tPerm ⟨k, hk⟩ :=
    Fin.ext (by show tNat k = (tPerm ⟨k, hk⟩).val; unfold tNat; rw [dif_pos hk])
  rw [this]
  exact cls_tPerm ⟨k, hk⟩

theorem Tr_lt {r : ℕ} (hr : r < 306936) : Tr r < 306936 :=
  piI_lt (tNat_lt (piI_lt hr))

theorem Tr_Tr {r : ℕ} (hr : r < 306936) : Tr (Tr r) = r := by
  unfold Tr
  rw [piI_invol, tNat_tNat (piI_lt hr), piI_invol]

theorem cl_Tr {r : ℕ} (hr : r < 306936) : cl (piI (Tr r)) = tR * cl (piI r) * tR := by
  unfold Tr
  rw [piI_invol]
  exact cl_tNat (piI_lt hr)

theorem tNat_zero : tNat 0 = 0 := by
  unfold tNat; rw [dif_pos (by norm_num)]
  exact congrArg Fin.val tPerm_root

/-- the relabelled letter as an index map -/
theorem Lt_eq' {l : ℕ} (hl : l < 26) {y : ℕ} (hy : y < 306936) :
    fi24T0.Lt l y = piI (idx 306936 (letG l) (piI y)) := by
  have h := Fi24Tables.Lt_eq fi24T0 hl hy
  have e1 : app fi24T0.π⁻¹ y = piI y := by
    show app piP⁻¹ y = piI y
    rw [piP_inv]; exact app_piP hy
  rw [h, e1]
  have := idx_lt (letG l) (piI_lt hy)
  exact app_piP this

theorem tNat_idx (h : J) (hh : h ∈ MulAction.stabilizer J root) {k : ℕ} (hk : k < 306936) :
    tNat (idx 306936 h k) = idx 306936 h (tNat k) := by
  have h1 : idx 306936 h k < 306936 := Fi24Tables.idx_lt h hk
  have e : (⟨idx 306936 h k, h1⟩ : Fin 306936) = h • (⟨k, hk⟩ : Fin 306936) :=
    Fin.ext (idx_of_lt h hk)
  unfold tNat
  rw [dif_pos h1, dif_pos hk, e, tPerm_smul_of_mem hh]
  exact (idx_of_lt h (tPerm ⟨k, hk⟩).isLt).symm

/-- `Tr` commutes with every relabelled letter fixing `0` -/
theorem Tr_comm {l : ℕ} (hl : l < 26) (h0 : fi24T0.Lt l 0 = 0) {x : ℕ} (hx : x < 306936) :
    Tr (fi24T0.Lt l x) = fi24T0.Lt l (Tr x) := by
  have hh : letG l ∈ MulAction.stabilizer J root := by
    rw [MulAction.mem_stabilizer_iff]
    apply Fin.ext
    rw [← idx_of_lt (letG l) (show (0 : ℕ) < 306936 by norm_num)]
    have := Lt_eq' hl (show (0:ℕ) < 306936 by norm_num)
    rw [h0, piI_zero] at this
    have h2 := congrArg piI this
    rw [piI_invol, piI_zero] at h2
    exact h2.symm
  have hxi : piI x < 306936 := piI_lt hx
  have hy : idx 306936 (letG l) (piI x) < 306936 := Fi24Tables.idx_lt _ hxi
  have hty : tNat (piI x) < 306936 := tNat_lt hxi
  have e1 : fi24T0.Lt l x = piI (idx 306936 (letG l) (piI x)) := Lt_eq' hl hx
  calc Tr (fi24T0.Lt l x) = piI (tNat (idx 306936 (letG l) (piI x))) := by
        unfold Tr; rw [e1, piI_invol]
    _ = piI (idx 306936 (letG l) (tNat (piI x))) := by rw [tNat_idx _ hh hxi]
    _ = fi24T0.Lt l (Tr x) := by
        rw [Lt_eq' hl (Tr_lt hx)]; unfold Tr; rw [piI_invol]

/-! ### the table `T0r` is `Tr`, from three kernel checks -/

/-- membership in the level-1 tree (kernel form) -/
@[expose] def inO1b (r : Nat) : Bool := Nat.blt (POSf 1 r) 275264 && Nat.beq (PTf 1 (POSf 1 r)) r

/-- the letters fixing the relabelled points `0` and `1` -/
@[expose] def L2 : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

theorem inO1b_iff {r : ℕ} : inO1b r = true ↔ fi24T0.inO1 r := by
  unfold inO1b Fi24Tables.inO1
  have hc : fi24T0.cnt 1 = 275264 := by simpa using fi24T0.hcnt 1 (by norm_num)
  rw [hc]
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    exact (fi24T0_PT 1 (by norm_num) (POSf 1 r) (by have : cntF 1 = 275264 := rfl; omega)).trans h2
  · rintro ⟨h1, h2⟩
    have h1' : POSf 1 r < 275264 := h1
    refine ⟨h1, ?_⟩
    exact ((fi24T0_PT 1 (by norm_num) (POSf 1 r) (by have : cntF 1 = 275264 := rfl; omega)).symm).trans h2

/-- the three kernel checks -/
structure ThirdChk : Prop where
  nodes : ∀ k < 275264, 0 < k →
    T0r (PTf 1 k) = Ltf (Nat.land (PLf 1 k) 31) (T0r (PTf 1 (Nat.shiftRight (PLf 1 k) 5)))
  out : ∀ r < 306936, inO1b r = true ∨ T0r r = r
  fix : ∀ p < 306936, p = 0 ∨ p = 1 ∨ p = T0r 1 ∨ ∃ l ∈ L2, Ltf l p ≠ p

section
variable (H : ThirdChk)
include H

theorem T0r_one : T0r 1 = Tr 1 := by
  have hL2 : ∀ l ∈ L2, l < 26 ∧ Ltf l 0 = 0 ∧ Ltf l 1 = 1 := by decide +kernel
  have h1 : (1 : ℕ) < 306936 := by norm_num
  have hq : Tr 1 < 306936 := Tr_lt h1
  have hfix := H.fix (Tr 1) hq
  have hnot : ¬ ∃ l ∈ L2, Ltf l (Tr 1) ≠ Tr 1 := by
    rintro ⟨l, hl, hne⟩
    obtain ⟨hl26, h0, h1'⟩ := hL2 l hl
    apply hne
    have := Tr_comm (l := l) hl26 h0 h1
    have e : fi24T0.Lt l 1 = 1 := h1'
    rw [e] at this
    exact this.symm
  have hT0 : T0r 1 < 306936 ∧ T0r 1 ≠ 0 ∧ T0r 1 ≠ 1 := by decide +kernel
  have hO1 : inO1b 1 = true := by decide +kernel
  rcases hfix with h | h | h | h
  · -- Tr 1 = 0 contradicts Tr 0 = 0
    exfalso
    have h0 : Tr 0 = 0 := by unfold Tr; rw [piI_zero, tNat_zero, piI_zero]
    have := Tr_Tr h1
    rw [h, h0] at this
    exact absurd this (by norm_num)
  · exfalso
    -- Tr 1 = 1 forces `1` out of `O1`
    have hc : cl (app fi24T0.π⁻¹ 1) * tR = tR * cl (app fi24T0.π⁻¹ 1) := by
      have e : app fi24T0.π⁻¹ 1 = piI 1 := by
        show app piP⁻¹ 1 = piI 1
        rw [piP_inv]; exact app_piP h1
      rw [e]
      refine (Fi24Tables.tNat_iff (piI_lt h1)).2 ?_
      have : piI (tNat (piI 1)) = 1 := by
        have h' := h
        unfold Tr at h'
        exact h'
      have h2 := congrArg piI this
      rwa [piI_invol] at h2
    have := (Fi24Tables.comm_iff_cm fi24_checks0 h1).1 hc
    rcases this with h' | h'
    · exact absurd h' (by norm_num)
    · exact h' (inO1b_iff.1 hO1)
  · exact h.symm
  · exact absurd h hnot

theorem T0r_node : ∀ k, k < fi24T0.cnt 1 → T0r (fi24T0.PT 1 k) = Tr (fi24T0.PT 1 k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [fi24_checks0.ptRoot 1 (by norm_num)]
      exact T0r_one H
    · obtain ⟨hp, hl⟩ := fi24_checks0.shape 1 (by norm_num) k hk (by omega)
      have hc : fi24T0.cnt 1 = 275264 := by simpa using fi24T0.hcnt 1 (by norm_num)
      have hk' : k < 275264 := hc ▸ hk
      have hpk : fi24T0.par 1 k < fi24T0.cnt 1 := by omega
      have hih := ih _ hp hpk
      have hn := H.nodes k hk' (by omega)
      have hpt : fi24T0.PT 1 (fi24T0.par 1 k) < 306936 := Fi24Tables.pt_lt fi24_checks0 (by norm_num) _ hpk
      have hstep := fi24_checks0.ptStep 1 (by norm_num) k hk (by omega)
      have hfx := fi24_checks0.fixl 1 (by norm_num) k hk (by omega) 0 (by norm_num)
      have hn' : T0r (fi24T0.PT 1 k) =
          fi24T0.Lt (fi24T0.lab 1 k) (T0r (fi24T0.PT 1 (fi24T0.par 1 k))) := by
        have hcF : fi24T0.cnt 1 = cntF 1 := rfl
        have hc' : cntF 1 = 275264 := rfl
        rw [fi24T0_PT 1 (by norm_num) k (by omega),
          fi24T0_PT 1 (by norm_num) (fi24T0.par 1 k) (by omega)]
        exact hn
      calc T0r (fi24T0.PT 1 k) = fi24T0.Lt (fi24T0.lab 1 k) (T0r (fi24T0.PT 1 (fi24T0.par 1 k))) := hn'
        _ = fi24T0.Lt (fi24T0.lab 1 k) (Tr (fi24T0.PT 1 (fi24T0.par 1 k))) := by rw [hih]
        _ = Tr (fi24T0.Lt (fi24T0.lab 1 k) (fi24T0.PT 1 (fi24T0.par 1 k))) :=
            (Tr_comm hl hfx hpt).symm
        _ = Tr (fi24T0.PT 1 k) := by rw [hstep]

theorem T0r_eq_Tr {r : ℕ} (hr : r < 306936) : T0r r = Tr r := by
  by_cases hin : fi24T0.inO1 r
  · obtain ⟨hpos, hpt⟩ := hin
    have := T0r_node H _ hpos
    rwa [hpt] at this
  · have h1 : T0r r = r := by
      rcases H.out r hr with h | h
      · exact absurd (inO1b_iff.1 h) hin
      · exact h
    have h2 : Tr r = r := by
      have hc := (Fi24Tables.comm_iff_cm fi24_checks0 hr).2 (Or.inr hin)
      have e : app fi24T0.π⁻¹ r = piI r := by
        show app piP⁻¹ r = piI r
        rw [piP_inv]; exact app_piP hr
      rw [e] at hc
      have ht := (Fi24Tables.tNat_iff (piI_lt hr)).1 hc
      unfold Tr
      rw [ht, piI_invol]
    rw [h1, h2]

theorem cl_T0r {r : ℕ} (hr : r < 306936) : cl (piI (T0r r)) = tR * cl (piI r) * tR := by
  rw [T0r_eq_Tr H hr]; exact cl_Tr hr

theorem T0r_lt {r : ℕ} (hr : r < 306936) : T0r r < 306936 := by
  rw [T0r_eq_Tr H hr]; exact Tr_lt hr

end

/-! ### the third point `thirdC` -/

/-- `τ_p T0 τ_p⁻¹ (q)`, with `τ_p` the level-0 transversal sending `0` to `p` -/
@[expose] def thirdC (p q : ℕ) : ℕ :=
  (Fi24Tables.pathR fi24_checks0).tev 0 (fi24T0.pos 0 p)
    (T0r ((Fi24Tables.pathR fi24_checks0).tinv 0 (fi24T0.pos 0 p) q))

theorem tau_of_point {p : ℕ} (hp : p < 306936) :
    ∃ τ ∈ GpR fi24T0.π, app τ 0 = p ∧ ∀ x < 306936,
      (Fi24Tables.pathR fi24_checks0).tev 0 (fi24T0.pos 0 p) x = app τ x ∧
      (Fi24Tables.pathR fi24_checks0).tinv 0 (fi24T0.pos 0 p) x = app τ⁻¹ x := by
  obtain ⟨k, hk, hkp⟩ := Fi24Tables.tev_surj fi24_checks0 p hp
  have hpos : fi24T0.pos 0 p = k := by rw [← hkp]; exact fi24_checks0.posC 0 (by norm_num) k hk
  set D := Fi24Tables.pathR fi24_checks0 with hD
  refine ⟨D.τ 0 k, D.τ_mem 0 (by norm_num) k hk, ?_, fun x hx => ?_⟩
  · rw [← D.tev_eq 0 (by norm_num) k hk 0 (by norm_num)]; exact hkp
  · rw [hpos]
    exact ⟨D.tev_eq 0 (by norm_num) k hk x hx, D.tinv_eq 0 (by norm_num) k hk x hx⟩

theorem app_sigma {σ : Perm (Fin 306936)} (hσ : σ ∈ GpR fi24T0.π) :
    ∃ g : J, ∀ y < 306936, app σ y = piI (idx 306936 g (piI y)) := by
  obtain ⟨g, rfl⟩ := (mem_GpR_iff fi24T0.π σ).1 hσ
  refine ⟨g, fun y hy => ?_⟩
  have h := fi24T0.app_img g hy
  have e1 : app fi24T0.π⁻¹ y = piI y := by
    show app piP⁻¹ y = piI y
    rw [piP_inv]; exact app_piP hy
  have hl := Fi24Tables.idx_lt g (piI_lt hy)
  have e2 : app fi24T0.π (idx 306936 g (piI y)) = piI (idx 306936 g (piI y)) := app_piP hl
  show app (fi24T0.img g) y = _
  rw [h, e1, e2]

theorem cl_sigma {σ : Perm (Fin 306936)} (hσ : σ ∈ GpR fi24T0.π) :
    ∃ g : J, ∀ y < 306936, app σ y < 306936 ∧
      cl (piI (app σ y)) = jR g * cl (piI y) * (jR g)⁻¹ := by
  obtain ⟨g, hg⟩ := app_sigma hσ
  refine ⟨g, fun y hy => ⟨app_lt σ hy, ?_⟩⟩
  rw [hg y hy, piI_invol]
  exact cl_idx g (piI_lt hy)

theorem cl_zero' : cl (piI 0) = tR := by rw [piI_zero]; exact cl_zero

/-- **the third point**: `cl (thirdC p q) = cl p * cl q * cl p` -/
theorem cl_thirdC (H : ThirdChk) {p q : ℕ} (hp : p < 306936) (hq : q < 306936) :
    cl (piI (thirdC p q)) = cl (piI p) * cl (piI q) * cl (piI p) := by
  obtain ⟨τ, hτG, hτ0, hτ⟩ := tau_of_point hp
  subst hτ0
  obtain ⟨g, hg⟩ := cl_sigma hτG
  obtain ⟨hτi, hτiG⟩ : ∃ _ : τ⁻¹ ∈ GpR fi24T0.π, True := ⟨(GpR fi24T0.π).inv_mem hτG, trivial⟩
  set x := app τ⁻¹ q with hx
  have hxN : x < 306936 := app_lt _ hq
  have hτx : app τ x = q := app_app_inv τ q
  have h3 : thirdC (app τ 0) q = app τ (T0r x) := by
    unfold thirdC
    rw [(hτ q hq).2, (hτ _ (T0r_lt H hxN)).1]
  obtain ⟨hlt, hcl⟩ := hg (T0r x) (T0r_lt H hxN)
  obtain ⟨_, hclx⟩ := hg x hxN
  obtain ⟨_, hcl0⟩ := hg 0 (by norm_num)
  rw [h3, hcl, cl_T0r H hxN]
  rw [cl_zero'] at hcl0
  rw [hτx] at hclx
  rw [hclx, hcl0]
  group

theorem thirdC_lt (H : ThirdChk) {p q : ℕ} (hp : p < 306936) (hq : q < 306936) : thirdC p q < 306936 := by
  obtain ⟨τ, hτG, hτ0, hτ⟩ := tau_of_point hp
  have hxN : app τ⁻¹ q < 306936 := app_lt _ hq
  have h3 : thirdC p q = app τ (T0r (app τ⁻¹ q)) := by
    unfold thirdC
    rw [(hτ q hq).2, (hτ _ (T0r_lt H hxN)).1]
  rw [h3]; exact app_lt _ (T0r_lt H hxN)

theorem cl_piI_inj {a b : ℕ} (ha : a < 306936) (hb : b < 306936)
    (h : cl (piI a) = cl (piI b)) : a = b := by
  have ha' := piI_lt ha
  have hb' := piI_lt hb
  unfold cl at h
  rw [dif_pos ha', dif_pos hb'] at h
  have := cls_injective h
  have h2 : piI a = piI b := congrArg Fin.val this
  have := congrArg piI h2
  rwa [piI_invol, piI_invol] at this

/-- **equivariance** of the third point under `GpR` -/
theorem thirdC_equiv (H : ThirdChk) {σ : Perm (Fin 306936)} (hσ : σ ∈ GpR fi24T0.π) {p q : ℕ} (hp : p < 306936)
    (hq : q < 306936) : thirdC (app σ p) (app σ q) = app σ (thirdC p q) := by
  obtain ⟨g, hg⟩ := cl_sigma hσ
  obtain ⟨hsp, hclp⟩ := hg p hp
  obtain ⟨hsq, hclq⟩ := hg q hq
  have hT := thirdC_lt H hp hq
  obtain ⟨hsT, hclT⟩ := hg _ hT
  refine cl_piI_inj (thirdC_lt H hsp hsq) hsT ?_
  rw [cl_thirdC H hsp hsq, hclT, cl_thirdC H hp hq, hclp, hclq]
  group


end CFSG.LeanEval.Ore.Fi24S
