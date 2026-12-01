module

public import LeanEval.Ore.Sporadic.HNCls.Bridge4

/-!
# Bridge, part 5: assembling `Bridge kW`
-/

public section

set_option maxRecDepth 8000

namespace CFSG.LeanEval.Ore.HNCls

open CFSG.Sporadic.F5 CFSG.Sporadic.HN.Local CFSG.Sporadic.HN.LocalK
open CFSG.Sporadic.HNSchreier _root_.Ore.HNFix CFSG.LeanEval.Ore.HNA12

/-- the conjugator -/
@[expose] noncomputable def cP : PH := wordPH cL

/-- conjugation by `cP` after `psi` -/
@[expose] noncomputable def conjF (g : J dHN) : PH := cP * psi g * cP⁻¹

theorem conjF_mul (a b : J dHN) : conjF (a * b) = conjF a * conjF b := by
  unfold conjF; rw [map_mul]; group

theorem conjF_one : conjF (1 : J dHN) = 1 := by
  unfold conjF; rw [map_one]; group

theorem conjF_inv (a : J dHN) : conjF a⁻¹ = (conjF a)⁻¹ := by
  unfold conjF; rw [map_inv]; group

theorem conjF_inj : Function.Injective conjF := by
  intro a b h
  unfold conjF at h
  apply psi.injective
  calc psi a = cP⁻¹ * (cP * psi a * cP⁻¹) * cP := by group
    _ = cP⁻¹ * (cP * psi b * cP⁻¹) * cP := by rw [h]
    _ = psi b := by group

theorem conjF_gen2 : conjF (wG 2) = wordPH (cL ++ locW 2 ++ invW cL) := by
  unfold conjF; rw [psi_wG2]; exact wordPH_conj cL _ cL_lt

theorem conjF_gen3 : conjF (wG 3) = wordPH (cL ++ locW 3 ++ invW cL) := by
  unfold conjF; rw [psi_wG3]; exact wordPH_conj cL _ cL_lt

theorem conjF_mem (g : J dHN) (hg : g ∈ stabHN) : conjF g ∈ Kst := by
  have hg' : g ∈ Subgroup.closure ({wG 2, wG 3} : Set (J dHN)) := by
    rw [← (ctuc_hn_point_stabilizer_alternating_twelve).1]; exact hg
  refine Subgroup.closure_induction (p := fun g _ => conjF g ∈ Kst) ?_ ?_ ?_ ?_ hg'
  · intro x hx
    rcases hx with rfl | hx
    · rw [conjF_gen2]; exact gen2_mem
    · rw [Set.mem_singleton_iff] at hx
      subst hx; rw [conjF_gen3]; exact gen3_mem
  · rw [conjF_one]; exact Kst.one_mem
  · intro x y _ _ hx hy; rw [conjF_mul]; exact Kst.mul_mem hx hy
  · intro x _ hx; rw [conjF_inv]; exact Kst.inv_mem hx

@[expose] noncomputable def Fhom : stabHN →* Kst :=
  MonoidHom.mk' (fun g : stabHN => (⟨conjF g.1, conjF_mem g.1 g.2⟩ : Kst))
    (fun a b => Subtype.ext (conjF_mul a.1 b.1))

theorem Fhom_inj : Function.Injective Fhom := by
  intro a b h
  have := congrArg Subtype.val h
  exact Subtype.ext (conjF_inj this)

theorem Fhom_bij : Function.Bijective Fhom := by
  have : Finite Kst := inferInstance
  refine Fhom_inj.bijective_of_nat_card_le ?_
  rw [(ctuc_hn_point_stabilizer_alternating_twelve).2.1, card_Kst_eq]

/-- the isomorphism `A₁₂ ≃* Stab_{PH}(x₀)` -/
@[expose] noncomputable def thetaK : alternatingGroup (Fin 12) ≃* Kst :=
  thetaS.symm.trans (MulEquiv.ofBijective Fhom Fhom_bij)

theorem thetaK_val (a : alternatingGroup (Fin 12)) :
    ((thetaK a : Kst) : PH) = conjF (thetaS.symm a).1 := rfl

/-- letters in `a0, a1` of the generators `gS z` -/
@[expose] def Wl (z : ℤ) : List ℕ :=
  if z = 1 then locW 2 else if z = -1 then invW (locW 2)
  else if z = 2 then locW 3 else if z = -2 then invW (locW 3) else []

theorem Wl_lt (z : ℤ) : ∀ l ∈ Wl z, l < 4 := by
  intro l hl
  unfold Wl at hl
  split_ifs at hl
  · exact locW_lt 2 l hl
  · simp only [invW, List.mem_reverse, List.mem_map] at hl
    obtain ⟨m, hm, rfl⟩ := hl
    have := locW_lt 2 m hm
    unfold invL; split_ifs <;> omega
  · exact locW_lt 3 l hl
  · simp only [invW, List.mem_reverse, List.mem_map] at hl
    obtain ⟨m, hm, rfl⟩ := hl
    have := locW_lt 3 m hm
    unfold invL; split_ifs <;> omega
  · simp at hl

theorem psi_gS (z : ℤ) : psi (gS z).1 = wordPH (Wl z) := by
  unfold gS Wl
  split_ifs
  · exact psi_wG2
  · show psi ((wG 2)⁻¹) = _
    rw [map_inv, psi_wG2, wordPH_invW _ (locW_lt 2)]
  · exact psi_wG3
  · show psi ((wG 3)⁻¹) = _
    rw [map_inv, psi_wG3, wordPH_invW _ (locW_lt 3)]
  · rw [show ((1 : stabHN) : J dHN) = 1 from rfl, map_one, wordPH_nil]

theorem wordPH_flatMap (L : List ℤ) : wordPH (L.flatMap Wl) = (L.map fun z => wordPH (Wl z)).prod := by
  induction L with
  | nil => exact wordPH_nil
  | cons z L ih => rw [List.flatMap_cons, wordPH_append, ih, List.map_cons, List.prod_cons]

theorem conj_list_prod (c : PH) {ι : Type*} (L : List ι) (f : ι → PH) :
    (L.map fun z => c * f z * c⁻¹).prod = c * (L.map f).prod * c⁻¹ := by
  induction L with
  | nil => simp
  | cons z L ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]; group

/-- the word built from the `A₁₂`-word of `repA j` -/
@[expose] def Ej (j : Fin 43) : List ℕ := cL ++ (uvW j).flatMap Wl ++ invW cL

theorem conjF_list_prod (L : List stabHN) :
    conjF (L.prod : stabHN).1 = (L.map fun g => cP * psi g.1 * cP⁻¹).prod := by
  induction L with
  | nil => exact conjF_one
  | cons g L ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    exact conjF_mul g.1 (L.prod : stabHN).1

theorem thetaK_eq_Ej (j : Fin 43) : ((thetaK (repA j) : Kst) : PH) = wordPH (Ej j) := by
  rw [thetaK_val, thetaS_symm_repA, conjF_list_prod, List.map_map]
  have h1 : ((fun g : stabHN => cP * psi g.1 * cP⁻¹) ∘ gS) = fun z => cP * wordPH (Wl z) * cP⁻¹ := by
    funext z; simp only [Function.comp, psi_gS]
  rw [h1, conj_list_prod, ← wordPH_flatMap]
  exact wordPH_conj cL _ cL_lt

end CFSG.LeanEval.Ore.HNCls
