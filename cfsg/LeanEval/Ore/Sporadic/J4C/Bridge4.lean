module

public import LeanEval.Ore.Sporadic.J4C.Bridge3
public import LeanEval.Ore.Sporadic.CertKitBig.Defs
public import Certificates.Certificate12619

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native
open Pointwise Equiv CFSG.LeanEval.Ore.CertKitBig

@[expose] noncomputable def gam1 : Gam := ⟨c1, Subgroup.subset_closure (by simp)⟩
@[expose] noncomputable def gam2 : Gam := ⟨c2, Subgroup.subset_closure (by simp)⟩

theorem tab_inv {F Fi : Nat} (h : tabOK F Fi = true) {i : Nat} (hi : i < 1980) :
    ap11 Fi (ap11 F i) = i := by
  rw [tabOK, List.all_eq_true] at h
  have := h i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this.2

theorem app_rho_of_act (g : Gam) {F : Nat} (h : ∀ i < 1980, (g : J) • ptV i = ptV (ap11 F i))
    (hF : ∀ i < 1980, ap11 F i < 1980) {i : Nat} (hi : i < 1980) : app (rho g) i = ap11 F i := by
  have := ptV_rho g ⟨i, hi⟩
  rw [h i hi] at this
  rw [app, dif_pos hi]
  exact ptV_inj (rho g ⟨i, hi⟩).2 (hF i hi) this

theorem app_rho_gam1 {i : Nat} (hi : i < 1980) : app (rho gam1) i = ap11 F1 i :=
  app_rho_of_act gam1 (fun i hi => c1_act hi) (fun i hi => tab_lt tab_c1 hi) hi

theorem app_rho_gam2 {i : Nat} (hi : i < 1980) : app (rho gam2) i = ap11 F2 i :=
  app_rho_of_act gam2 (fun i hi => c2_act hi) (fun i hi => tab_lt tab_c2 hi) hi

theorem app_rho_gam1_inv {i : Nat} (hi : i < 1980) : app (rho gam1)⁻¹ i = ap11 F1i i := by
  have h1 : ap11 F1i i < 1980 := tab_lt tab_c1' hi
  have h2 : ap11 F1 (ap11 F1i i) = i := tab_inv tab_c1' hi
  have := app_inv_app (rho gam1) (ap11 F1i i)
  rw [app_rho_gam1 h1, h2] at this
  exact this

theorem app_rho_gam2_inv {i : Nat} (hi : i < 1980) : app (rho gam2)⁻¹ i = ap11 F2i i := by
  have h1 : ap11 F2i i < 1980 := tab_lt tab_c2' hi
  have h2 : ap11 F2 (ap11 F2i i) = i := tab_inv tab_c2' hi
  have := app_inv_app (rho gam2) (ap11 F2i i)
  rw [app_rho_gam2 h1, h2] at this
  exact this

theorem Gam_le_cent : Gam ≤ Subgroup.centralizer ({CFSG.Quasithin.J4M2.cE} : Set J) := by
  unfold Gam
  rw [Subgroup.closure_le]
  rintro x (rfl | rfl)
  · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    exact c1_comm.symm
  · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    exact c2_comm.symm

theorem card_Gam_le : Nat.card Gam ≤ 2661120 :=
  le_trans (Nat.card_mono (Set.toFinite _) Gam_le_cent) Certificates.certificate12619

/-- the image of the action -/
@[expose] noncomputable def Gp : Subgroup (Perm (Fin 1980)) := rho.range

theorem card_Gp_le : Nat.card Gp ≤ 2661120 := by
  refine le_trans ?_ card_Gam_le
  exact Nat.card_le_card_of_surjective _ (MonoidHom.rangeRestrict_surjective rho)

end CFSG.LeanEval.Ore.J4C
