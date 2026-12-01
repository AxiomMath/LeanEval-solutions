module

public import LeanEval.Ore.Sporadic.LyR3.Five.F5Chk
public import LeanEval.Ore.Sporadic.LyR3.Five.F5Gen
public import LeanEval.Ore.Sporadic.LyR3.Five.B
public import LeanEval.Ore.Sporadic.Criteria

/-!
# Ly 5A, part (b): every element of `5`-power order in `J` is a commutator (from the kernel checks)
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.F5

open CFSG.KC.Enum CFSG.KS CFSG.KC.Ord CFSG.KS.SporSch.LyM CFSG.KD.OrdLy
open CFSG.Sporadic.LySchreier.Native CFSG.Sporadic.He.Native CFSG.Sporadic.Ly.Native
open CertificateChecks.KernelSporSch CertificateChecks.KernelSporSch.LyBS
open CertificateChecks.KernelSporSch.LyBSF CertificateChecks.KernelSporSch.LySv
open CertificateChecks.KernelSporSch.LySvF CertificateChecks.KernelSporSch.LyFL
open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier
open CFSG.LeanEval.Ore.LyR3.Kit (pk wd pk_rep invW wd_invW)
open CFSG.LeanEval.Ore LyR3

local notation "U" X:max => unpackL 111 12 1332 X

theorem beq_of_rep {X Y : Nat} {x y : J} (hX : RepM (U X) x) (hY : RepM (U Y) y)
    (vX : vld X = true) (vY : vld Y = true) (h : x = y) : Nat.beq X Y = true := by
  by_contra hne
  have h' : Nat.beq X Y = false := Bool.eq_false_iff.2 hne
  have hd := diffMod5_eq consts (hv vX) (hv vY)
  rw [h'] at hd
  simp only [Bool.not_false] at hd
  have hm : toMat 5 111 (U X) = toMat 5 111 (U Y) := by rw [hX, hY, h]
  unfold diffMod5 at hd
  simp only [List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hd
  obtain ⟨r, hr, c, hc, hne⟩ := hd
  have := congrFun (congrFun hm ⟨r, hr⟩) ⟨c, hc⟩
  simp only [toMat_apply] at this
  have h3 := (ZMod.natCast_eq_natCast_iff' _ _ 5).1 this
  exact hne (by simpa using h3)

theorem rep_unique {X : Nat} {x y : J} (hx : RepM (U X) x) (hy : RepM (U X) y) : x = y :=
  hx.unique hy

@[expose] def HC : Prop := ∀ i < 6, ∀ k < 15625,
  Nat.beq (mul (T k) (R i)) (T (nx i k)) = true ∧ nx i k < 15625

@[expose] def HV : Prop := ∀ k < 15625,
  Nat.beq (mul (mul (tau (ci k)) (T (cw k))) (tauI (ci k))) (mul (T k) (T (cw k))) = true ∧
    ci k < 38 ∧ cw k < 15625

@[expose] def HFp : Prop := ∀ k < 15625, fpOf (T k) = fpTab k

@[expose] def HFd : Prop := ∀ k < 15625, ∀ k' < 15625, k ≠ k' → fpTab k ≠ fpTab k'

@[expose] def HP : Prop := ∀ i < 6, Nat.beq (pw (R i) 5) ONE = true

@[expose] def HW : Prop := ∀ i < 38, ∀ l ∈ tWs.getD i [], l ≠ 0

theorem step (hC : HC) (j : ℕ) (hj : j < 6) (k : ℕ) (hk : k < 15625) :
    nx j k < 15625 ∧ Phi k * g j = Phi (nx j k) := by
  obtain ⟨h1, h2⟩ := hC j hj k hk
  obtain ⟨ra, va⟩ := T_rep k
  obtain ⟨rb, vb⟩ := R_rep j
  have := RepM.mul ra rb
  rw [mulE va vb, Nat.eq_of_beq_eq_true h1] at this
  exact ⟨h2, this.unique (T_rep _).1⟩

theorem g_pow5 (hP : HP) (j : ℕ) (hj : j < 6) : g j ^ 5 = 1 := by
  obtain ⟨r, v⟩ := R_rep j
  obtain ⟨a, va⟩ := pw_rep r v 5
  rw [Nat.eq_of_beq_eq_true (hP j hj)] at a
  have h1 : RepM (U ONE) 1 := by rw [← idE]; exact repM_id
  exact a.unique h1

theorem Phi_zero : Phi 0 = 1 := by simp [Phi, LoJ, HiJ]

theorem Phi_mem (k : ℕ) : Phi k ∈ Subgroup.closure (Set.range fun j : Fin 6 => g j.val) := by
  have hg : ∀ j : Fin 6, g j.val ∈ Subgroup.closure (Set.range fun j : Fin 6 => g j.val) :=
    fun j => Subgroup.subset_closure ⟨j, rfl⟩
  have h0 := hg ⟨0, by norm_num⟩
  have h1 := hg ⟨1, by norm_num⟩
  have h2 := hg ⟨2, by norm_num⟩
  have h3 := hg ⟨3, by norm_num⟩
  have h4 := hg ⟨4, by norm_num⟩
  have h5 := hg ⟨5, by norm_num⟩
  unfold Phi LoJ HiJ
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ h0 _) (Subgroup.pow_mem _ h1 _))
      (Subgroup.pow_mem _ h2 _))
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ h3 _) (Subgroup.pow_mem _ h4 _))
      (Subgroup.pow_mem _ h5 _))

theorem Phi_inj (hFp : HFp) (hFd : HFd) {k k' : ℕ} (hk : k < 15625) (hk' : k' < 15625)
    (h : Phi k = Phi k') : k = k' := by
  obtain ⟨ra, va⟩ := T_rep k
  obtain ⟨rb, vb⟩ := T_rep k'
  have h2 := Nat.eq_of_beq_eq_true (beq_of_rep ra rb va vb h)
  have h3 : fpTab k = fpTab k' := by rw [← hFp k hk, ← hFp k' hk', h2]
  by_contra hne
  exact hFd k hk k' hk' hne h3

theorem tau_rep (hW : HW) (i : ℕ) (hi : i < 38) :
    RepM (U (tau i)) (tauJ i) ∧ RepM (U (tauI i)) (tauJ i)⁻¹ ∧ vld (tau i) = true ∧ vld (tauI i) = true := by
  obtain ⟨a, va⟩ := pk_rep (tWs.getD i [])
  obtain ⟨b, vb⟩ := pk_rep (invW (tWs.getD i []))
  rw [wd_invW _ (hW i hi)] at b
  exact ⟨a, b, va, vb⟩

theorem Phi_cover (hV : HV) (hW : HW) (k : ℕ) (hk : k < 15625) :
    Phi k = tauJ (ci k) * Phi (cw k) * (tauJ (ci k))⁻¹ * (Phi (cw k))⁻¹ ∧ cw k < 15625 := by
  obtain ⟨h1, h2, h3⟩ := hV k hk
  obtain ⟨ta, tb, va, vb⟩ := tau_rep hW (ci k) h2
  obtain ⟨wa, vwa⟩ := T_rep (cw k)
  obtain ⟨ka, vka⟩ := T_rep k
  have e1 := RepM.mul ta wa
  rw [mulE va vwa] at e1
  have e2 := RepM.mul e1 tb
  rw [mulE (mulV va vwa) vb] at e2
  have e3 := RepM.mul ka wa
  rw [mulE vka vwa] at e3
  rw [Nat.eq_of_beq_eq_true h1] at e2
  have e4 := e2.unique e3
  refine ⟨?_, h3⟩
  rw [e4]; group

theorem g_card_J : Nat.card J = 5 ^ 6 * 3312971456256 := by
  rw [card_J'_five]; norm_num

theorem five_pow_comm_of_checks (hC : HC) (hV : HV) (hFp : HFp) (hFd : HFd) (hP : HP) (hW : HW) :
    ∀ x : J, (∃ e : ℕ, orderOf x = 5 ^ e) → x ∈ commutatorSet J :=
  @five_pow_comm_generic _ _ _ Phi g tauJ nx ci cw 3312971456256
    (fun j hj k hk => step hC j hj k hk) (fun j hj => g_pow5 hP j hj) Phi_mem Phi_zero
    (fun k hk k' hk' h => Phi_inj hFp hFd hk hk' h) (fun k hk => Phi_cover hV hW k hk)
    g_card_J (by norm_num)

end CFSG.LeanEval.Ore.LyR3.F5
