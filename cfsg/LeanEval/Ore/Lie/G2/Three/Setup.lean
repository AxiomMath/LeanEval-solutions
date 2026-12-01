module

public import LeanEval.Ore.Lie.G2.Three.Bridge

/-!
# G2(3): instantiating the search `Setup`
-/

public section

namespace CFSG.LeanEval.Ore.G2S

open Equiv CFSG.RankThree.PartTwo.Census.Carrier.G2Three CFSG.LeanEval.Ore.Sporadic

local notation "GL14" => GL (Fin 14) (ZMod 3)

@[expose] def LP (σ : P702) : Prop :=
  ∀ p q, p < 702 → q < 702 → labf LTabR (app σ p) (app σ q) = labf LTabR p q

theorem LP_one : LP 1 := fun p q _ _ => by simp [app_one]

theorem LP_mul {x y : P702} (hx : LP x) (hy : LP y) : LP (x * y) := by
  intro p q hp hq
  rw [app_mul, app_mul, hx _ _ (app_lt y hp) (app_lt y hq), hy _ _ hp hq]

theorem LP_inv {x : P702} (hx : LP x) : LP x⁻¹ := by
  intro p q hp hq
  have := hx (app x⁻¹ p) (app x⁻¹ q) (app_lt _ hp) (app_lt _ hq)
  rw [app_app_inv, app_app_inv] at this
  exact this.symm

theorem LP_gen (hlab : ∀ k < 4, labInvOK k = true) (k : Fin 4) : LP (ρ (gen4 k)) := by
  intro p q hp hq
  have h := (List.all_eq_true.1 ((List.all_eq_true.1 (hlab k k.2)) p (List.mem_range.2 hp))) q
    (List.mem_range.2 hq)
  rw [beq_iff_eq] at h
  rw [← dg_cd (ρ (gen4 k)) hp, ← dg_cd (ρ (gen4 k)) hq, cd_ρ_gen_k]
  exact h

theorem LP_ρ_aux (hlab : ∀ k < 4, labInvOK k = true) :
    ∀ h ∈ Subgroup.closure ({gX 0, gX 1, gY 0, gY 1} : Set GL14),
      ∃ hr : h ∈ R3, LP (ρ ⟨h, hr⟩) := by
  intro h hh
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    have hx' : x = gX 0 ∨ x = gX 1 ∨ x = gY 0 ∨ x = gY 1 := by simpa using hx
    rcases hx' with rfl | rfl | rfl | rfl
    · exact ⟨gX_mem 0, LP_gen hlab 0⟩
    · exact ⟨gX_mem 1, LP_gen hlab 1⟩
    · exact ⟨gY_mem 0, LP_gen hlab 2⟩
    · exact ⟨gY_mem 1, LP_gen hlab 3⟩
  | one => exact ⟨one_mem _, by
      have : (⟨1, one_mem _⟩ : R3) = 1 := rfl
      rw [this, map_one]; exact LP_one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨hrx, hx⟩ := hx
    obtain ⟨hry, hy⟩ := hy
    refine ⟨mul_mem hrx hry, ?_⟩
    have : (⟨x * y, mul_mem hrx hry⟩ : R3) = ⟨x, hrx⟩ * ⟨y, hry⟩ := rfl
    rw [this, map_mul]; exact LP_mul hx hy
  | inv x _ hx =>
    obtain ⟨hrx, hx⟩ := hx
    refine ⟨inv_mem hrx, ?_⟩
    have : (⟨x⁻¹, inv_mem hrx⟩ : R3) = ⟨x, hrx⟩⁻¹ := rfl
    rw [this, map_inv]; exact LP_inv hx

theorem LP_ρ (hlab : ∀ k < 4, labInvOK k = true) (g : R3) : LP (ρ g) := by
  obtain ⟨hr, h⟩ := LP_ρ_aux hlab g.1 (R3_le_closure g.2)
  exact h

theorem lab_inv_Gp (hlab : ∀ k < 4, labInvOK k = true) :
    ∀ σ ∈ Gp, ∀ p q, p < 702 → q < 702 → labf LTabR (app σ p) (app σ q) = labf LTabR p q := by
  intro σ hσ
  obtain ⟨g, rfl⟩ := (mem_Gp_iff σ).1 hσ
  exact LP_ρ hlab g

@[expose] def mkCfg (GPP : List (ℕ × ℕ)) (cg cg2 : ℕ) : Cfg :=
  ⟨LTabR, fun i => TsLit.getD i [], GPP, cg, cg2⟩

theorem mkCfg_cg (GPP : List (ℕ × ℕ)) (a b : ℕ) : (mkCfg GPP a b).cg = a := rfl
theorem mkCfg_cg2 (GPP : List (ℕ × ℕ)) (a b : ℕ) : (mkCfg GPP a b).cg2 = b := rfl

theorem TsOf_mem (t i : ℕ) (ht : t ∈ TsOf i) : ∃ τ ∈ Gp, cd τ = t := by
  unfold TsOf at ht
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
  exact ⟨eperm k, eperm_mem k, cd_eperm k⟩

theorem mkSetup [Finite Gp] (hlab : ∀ k < 4, labInvOK k = true) (hT : TData Gp Tset)
    (g g2 : P702) (GPP : List (ℕ × ℕ))
    (hGPP : ∀ pr ∈ GPP, ∃ e : ℕ, pr = (cd (g ^ e), cd (g2 ^ e)))
    (hTs : ∀ i < 3, TsLit.getD i [] = TsOf i) : Setup Gp g g2 (mkCfg GPP (cd g) (cd g2)) := by
  refine ⟨hGPP, mkCfg_cg _ _ _, mkCfg_cg2 _ _ _, lab_inv_Gp hlab, ?_, ?_, hT.base⟩
  · intro i hi t ht
    exact TsOf_mem t i (by rw [← hTs i hi]; exact ht)
  · intro i hi x hx hfix
    obtain ⟨τ, hτ, hfix', hτi⟩ := hT.cover i hi x hx hfix
    obtain ⟨k, hk, rfl⟩ := mem_Tset.1 hτ
    refine ⟨eperm k, eperm_mem k, ?_, hfix', hτi⟩
    show cd (eperm k) ∈ TsLit.getD i []
    rw [hTs i hi, cd_eperm]
    exact List.mem_map.2 ⟨k, hk, rfl⟩

end CFSG.LeanEval.Ore.G2S
