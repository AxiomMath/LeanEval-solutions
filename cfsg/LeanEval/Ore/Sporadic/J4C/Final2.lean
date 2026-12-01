module

public import LeanEval.Ore.Sporadic.J4C.LabInvAll
public import LeanEval.Ore.Sporadic.J4C.Final1

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.J4

theorem labInv_mem {F a b : Nat} (h : labInv F a b = true) {p : Nat} (h1 : a ≤ p) (h2 : p < b) :
    ∀ q < 1980, labM (ap11 F p) (ap11 F q) = labM p q := by
  intro q hq
  rw [labInv, List.all_eq_true] at h
  have := h p (List.mem_range'_1.2 ⟨h1, by omega⟩)
  rw [List.all_eq_true] at this
  simpa using this q (List.mem_range.2 hq)

theorem lab_gen1 : ∀ p < 1980, ∀ q < 1980, labM (ap11 F1 p) (ap11 F1 q) = labM p q := by
  intro p hp
  have hj : p / 200 < 10 := by omega
  have key : ∀ q < 1980, labM (ap11 F1 p) (ap11 F1 q) = labM p q := by
    have hj' : p / 200 = 0 ∨ p / 200 = 1 ∨ p / 200 = 2 ∨ p / 200 = 3 ∨ p / 200 = 4 ∨ p / 200 = 5 ∨ p / 200 = 6 ∨ p / 200 = 7 ∨ p / 200 = 8 ∨ p / 200 = 9 := by omega
    rcases hj' with h | h | h | h | h | h | h | h | h | h
    · exact labInv_mem (p := p) labInv1_0 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv1_1 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv1_2 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv1_3 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv1_4 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv1_5 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv1_6 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv1_7 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv1_8 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv1_9 (by omega) (by omega)
  exact key

theorem lab_gen2 : ∀ p < 1980, ∀ q < 1980, labM (ap11 F2 p) (ap11 F2 q) = labM p q := by
  intro p hp
  have hj : p / 200 < 10 := by omega
  have key : ∀ q < 1980, labM (ap11 F2 p) (ap11 F2 q) = labM p q := by
    have hj' : p / 200 = 0 ∨ p / 200 = 1 ∨ p / 200 = 2 ∨ p / 200 = 3 ∨ p / 200 = 4 ∨ p / 200 = 5 ∨ p / 200 = 6 ∨ p / 200 = 7 ∨ p / 200 = 8 ∨ p / 200 = 9 := by omega
    rcases hj' with h | h | h | h | h | h | h | h | h | h
    · exact labInv_mem (p := p) labInv2_0 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv2_1 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv2_2 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv2_3 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv2_4 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv2_5 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv2_6 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv2_7 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv2_8 (by omega) (by omega)
    · exact labInv_mem (p := p) labInv2_9 (by omega) (by omega)
  exact key

@[expose] def LabI (σ : Perm (Fin 1980)) : Prop :=
  ∀ p q : Nat, p < 1980 → q < 1980 → labM (app σ p) (app σ q) = labM p q

theorem LabI.mul {σ τ : Perm (Fin 1980)} (h1 : LabI σ) (h2 : LabI τ) : LabI (σ * τ) := by
  intro p q hp hq
  rw [app_mul, app_mul, h1 _ _ (app_lt _ hp) (app_lt _ hq), h2 p q hp hq]

theorem LabI.inv {σ : Perm (Fin 1980)} (h : LabI σ) : LabI σ⁻¹ := by
  intro p q hp hq
  have := h (app σ⁻¹ p) (app σ⁻¹ q) (app_lt _ hp) (app_lt _ hq)
  rw [app_app_inv, app_app_inv] at this
  exact this.symm

theorem LabI.one : LabI (1 : Perm (Fin 1980)) := by
  intro p q _ _
  rw [app_one, app_one]

theorem labI_gam1 : LabI (rho gam1) := by
  intro p q hp hq
  rw [app_rho_gam1 hp, app_rho_gam1 hq]
  exact lab_gen1 p hp q hq

theorem labI_gam2 : LabI (rho gam2) := by
  intro p q hp hq
  rw [app_rho_gam2 hp, app_rho_gam2 hq]
  exact lab_gen2 p hp q hq

theorem labI_rho (g : J) (hg : g ∈ Gam) : LabI (rho ⟨g, hg⟩) := by
  refine Subgroup.closure_induction (p := fun x hx => LabI (rho ⟨x, hx⟩)) ?_ ?_ ?_ ?_ hg
  · intro x hx
    rcases hx with rfl | hx
    · exact labI_gam1
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact labI_gam2
  · have : (⟨1, Subgroup.one_mem _⟩ : Gam) = 1 := rfl
    rw [this, map_one]; exact LabI.one
  · intro x y hx hy ihx ihy
    have : (⟨x * y, Subgroup.mul_mem _ hx hy⟩ : Gam) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul]; exact ihx.mul ihy
  · intro x hx ihx
    have : (⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : Gam) = (⟨x, hx⟩ : Gam)⁻¹ := rfl
    rw [this, map_inv]; exact ihx.inv

theorem lab_inv_Gp : ∀ σ ∈ Gp, ∀ p q : Nat, p < 1980 → q < 1980 →
    labM (app σ p) (app σ q) = labM p q := by
  intro σ hσ
  obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 hσ
  exact labI_rho γ.1 γ.2

end CFSG.LeanEval.Ore.J4C
