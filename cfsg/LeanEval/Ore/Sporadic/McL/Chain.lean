module

public import CFSG.Sporadic.McL.Simple
public import LeanEval.Ore.Sporadic.Cert
public import Certificates.Kernel.Sporadic.McLK.Final

/-!
# McL: the permutation group on 275 points and its stabiliser chain

`Gp` is the image of the corpus group `J` in `Perm (Fin 275)`.
-/

public section

namespace CFSG.LeanEval.Ore.McLS

open Equiv CertificateChecks.KernelSpor.McLK CFSG.KS.PEnum CFSG.KS.TBfs CFSG.Sporadic.McL CFSG.Sporadic.McL.Native CFSG.Perm CFSG.Perm.Native CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.LeanEval.Ore.Sporadic

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

noncomputable def ρ : J →* Perm (Fin 275) := MulAction.toPermHom J (Fin 275)

theorem ρ_apply (g : J) (i : Fin 275) : ρ g i = g • i := by simp [ρ]

theorem ρ_injective : Function.Injective ρ := MulAction.toPerm_injective

noncomputable def Gp : Subgroup (Perm (Fin 275)) := ρ.range

theorem ρ_mem_Gp (g : J) : ρ g ∈ Gp := MonoidHom.mem_range.2 ⟨g, rfl⟩

theorem mem_Gp_iff (x : Perm (Fin 275)) : x ∈ Gp ↔ ∃ g, ρ g = x := MonoidHom.mem_range

noncomputable def JequivGp : J ≃* Gp := MonoidHom.ofInjective ρ_injective

theorem card_Gp : Nat.card Gp = 898128000 := by
  have h1 : Nat.card Gp = Nat.card J :=
    Nat.card_congr (MonoidHom.ofInjective ρ_injective).symm.toEquiv
  rw [h1]
  have := card_lvl_zero
  rw [lvl_zero, Subgroup.card_top] at this
  exact this

theorem Gp_closure : Gp = Subgroup.closure {ρ a, ρ b} := by
  unfold Gp
  rw [MonoidHom.range_eq_map, ← closure_ab, MonoidHom.map_closure]
  simp [Set.image_insert_eq]

theorem ρ_val (g : J) (i : ℕ) (hi : i < 275) : (ρ g ⟨i, hi⟩).val = idx 275 g i := by
  rw [ρ_apply, idx_of_lt g hi]

theorem chainBase_get : ∀ i < 6, chainBase[i]! = i := by decide

theorem mem_lvl_of_fix (g : J) : ∀ i ≤ 6, (∀ j < i, idx 275 g j = j) → g ∈ lvl i := by
  intro i
  induction i with
  | zero => intro _ _; exact mem_lvl_zero g
  | succ i ih =>
    intro hi hfix
    have hg : g ∈ lvl i := ih (by omega) fun j hj => hfix j (by omega)
    have := (chain_facts'.2.1 i (by rw [chainBase_size]; omega) g hg).1
    apply this
    rw [chainBase_get i (by omega)]
    exact hfix i (by omega)

theorem lvl_six : lvl 6 = ⊥ := by
  have h := chain_facts'.2.2 6 (le_of_eq chainBase_size.symm)
  rw [chainBase_size, Finset.Ico_self, Finset.prod_empty] at h
  exact Subgroup.eq_bot_of_card_eq _ h

theorem base_eq_one (g : J) (h : ∀ j < 6, idx 275 g j = j) : g = 1 := by
  have := mem_lvl_of_fix g 6 le_rfl h
  rw [lvl_six] at this
  exact this

theorem orbit_mem (g : J) (i : ℕ) (hi : i < 6) (h : ∀ j < i, idx 275 g j = j) :
    ∃ k < trees[i]!.pts.size, ap trees[i]!.pts k = idx 275 g i := by
  have hg : g ∈ lvl i := mem_lvl_of_fix g i hi.le h
  have hT := chain_facts'.1 i (by rw [chainBase_size]; exact hi)
  have hmem := (hT.mem_orbit_iff (g • (⟨chainBase[i]!, hT.r_lt⟩ : Fin 275))).1
    ⟨⟨g, hg⟩, rfl⟩
  have hb : chainBase[i]! = i := chainBase_get i hi
  obtain ⟨k, hk, hkp⟩ := hmem
  refine ⟨k, hk, ?_⟩
  rw [hkp]
  have : (g • (⟨chainBase[i]!, hT.r_lt⟩ : Fin 275)).val = idx 275 g i := by
    rw [smul_val_eq_idx]
    simp only [hb]
  exact this

theorem idx_a (x : ℕ) (hx : x < 275) : idx 275 a x = r32 AL x := by
  rw [← rep_alpha x hx, show orb = OJ from orb_eq.1]
  exact al_get hx

theorem idx_b (x : ℕ) (hx : x < 275) : idx 275 b x = r32 BE x := by
  rw [← rep_beta x hx, show orb = OJ from orb_eq.1]
  exact be_get hx

theorem trees_pts (i : ℕ) (hi : i < 6) :
    trees[i]!.pts = Array.ofFn (n := CNTJ i) (fun k => UInt32.ofNat (r32 (PTSJ i) k.val)) := by
  have e : trees = Array.ofFn (n := 6) (fun i => tbfsRec 275 (CNTJ i.val) (PTSJ i.val)
      (POSJ i.val) (PARJ i.val) (LABJ i.val)) := by
    unfold trees
    rw [show orb = OJ from orb_eq.1]
    exact chain_eq.1
  rw [e, getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]
  rfl

theorem orbit_mem' (g : J) (i : ℕ) (hi : i < 6) (h : ∀ j < i, idx 275 g j = j) :
    ∃ k < CNTJ i, r32 (PTSJ i) k = idx 275 g i := by
  obtain ⟨k, hk, hkp⟩ := orbit_mem g i hi h
  rw [trees_pts i hi] at hk hkp
  have hk' : k < CNTJ i := by simpa using hk
  refine ⟨k, hk', ?_⟩
  rw [← hkp, ap_ofFn _ hk', toNat_r32]

end CFSG.LeanEval.Ore.McLS
