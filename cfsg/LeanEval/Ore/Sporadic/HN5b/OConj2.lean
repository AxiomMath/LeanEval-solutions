module

public import LeanEval.Ore.Sporadic.HN5b.OConjLanes

public section

set_option maxRecDepth 400000

namespace HN5b

open CFSG.Sporadic.HNSchreier Matrix

open CFSG.Sporadic.HNSchreier Matrix

theorem sumR_eq (f : ℕ → ℕ) (m : ℕ) : Om.sumR f m = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- the matrix of the basis key vectors -/
noncomputable def Vm : Matrix (Fin 133) (Fin 133) (ZMod 5) := fun j k => keyV Om.xsO (Om.laneS k) j

noncomputable def Wm : Matrix (Fin 133) (Fin 133) (ZMod 5) := fun i l => ((Om.entW i l : ℕ) : ZMod 5)

theorem Vm_mul_Wm : Vm * Wm = 1 := by
  ext j l
  have h := Om.allR_true (Om.allR_true Om.vw_ok j.val j.2) l.val l.2
  rw [Nat.zero_add, Nat.zero_add] at h
  have h2 := Nat.eq_of_beq_eq_true h
  have h4 : (Om.sumR (fun k => (Om.xv 2097152 (Om.KcF j.val) (Om.laneS k)) * (Om.entW k l.val)) 133) % 5 =
      (if j.val = l.val then 1 else 0) := h2
  rw [sumR_eq] at h4
  have h3 := congrArg (Nat.cast : ℕ → ZMod 5) h4
  rw [ZMod.natCast_mod] at h3
  have e : (Vm * Wm) j l = ∑ k ∈ Finset.range 133,
      ((Om.xv 2097152 (Om.KcF j.val) (Om.laneS k) : ℕ) : ZMod 5) * ((Om.entW k l.val : ℕ) : ZMod 5) := by
    rw [Matrix.mul_apply]
    exact Fin.sum_univ_eq_sum_range (fun k => ((Om.xv 2097152 (Om.KcF j.val) (Om.laneS k) : ℕ) : ZMod 5) *
      ((Om.entW k l.val : ℕ) : ZMod 5)) 133
  rw [e, Matrix.one_apply]
  push_cast at h3
  rw [h3]
  by_cases hjl : j = l
  · subst hjl; simp
  · have : j.val ≠ l.val := fun h => hjl (Fin.ext h)
    simp [hjl, this]

/-- the key vectors of the basis lanes separate matrices -/
theorem mat_ext_of_basis {M N : Matrix (Fin 133) (Fin 133) (ZMod 5)}
    (h : ∀ k : Fin 133, M *ᵥ keyV Om.xsO (Om.laneS k) = N *ᵥ keyV Om.xsO (Om.laneS k)) : M = N := by
  have hMV : M * Vm = N * Vm := by
    ext j k
    have := congrFun (h k) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Vm] using this
  calc M = M * (Vm * Wm) := by rw [Vm_mul_Wm, mul_one]
    _ = (M * Vm) * Wm := by rw [mul_assoc]
    _ = (N * Vm) * Wm := by rw [hMV]
    _ = N := by rw [mul_assoc, Vm_mul_Wm, mul_one]

theorem key_smul (g : JH) (i : Fin 1539000) :
    matJ g *ᵥ keyV Om.xsO i = keyV Om.xsO (g • i : Fin 1539000) := by
  have := omega_smul_key g i
  exact (smul_vec' g _).symm.trans this.symm

theorem eq_of_basis_lanes {g h : JH} (hlt : ∀ k : Fin 133, Om.laneS k < 1539000)
    (hl : ∀ k : Fin 133, ((g • (⟨Om.laneS k, hlt k⟩ : Fin 1539000) : Fin 1539000) : ℕ) =
      ((h • (⟨Om.laneS k, hlt k⟩ : Fin 1539000) : Fin 1539000) : ℕ)) : g = h := by
  apply matJ_injective
  apply mat_ext_of_basis
  intro k
  rw [key_smul _ ⟨Om.laneS k, hlt k⟩, key_smul _ ⟨Om.laneS k, hlt k⟩]
  rw [Fin.ext (hl k)]

theorem ev_eq_of_lanes {u v : List ℕ} (hu : ∀ l ∈ u, l < 4) (hv : ∀ l ∈ v, l < 4)
    (hlt : (List.range 133).all (fun k => Nat.blt (Om.laneS k) 1539000) = true)
    (h : (List.range 133).all (fun k => Om.lookWord (posW u) (Om.laneS k) ==
      Om.lookWord (posW v) (Om.laneS k)) = true) :
    ev u = ev v := by
  have hpu := posW_pos hu
  have hpv := posW_pos hv
  have hu' : ∀ l ∈ posW u, l < 4 := fun l hl => by rcases hpu l hl with h | h <;> omega
  have hv' : ∀ l ∈ posW v, l < 4 := fun l hl => by rcases hpv l hl with h | h <;> omega
  rw [List.all_eq_true] at hlt h
  have hlt' : ∀ k : Fin 133, Om.laneS k < 1539000 := fun k =>
    Nat.blt_eq ▸ hlt k.val (List.mem_range.2 k.2)
  rw [← ev_posW hu, ← ev_posW hv]
  refine eq_of_basis_lanes hlt' (fun k => ?_)
  have h2 := beq_iff_eq.1 (h k.val (List.mem_range.2 k.2))
  rw [ev_lane _ hu', ev_lane _ hv']
  rw [← (lookWord_eq _ hpu _ (hlt' k)).1, ← (lookWord_eq _ hpv _ (hlt' k)).1]
  exact h2

theorem x_conj_proof : IsConj ((kev xw : Kp) : JH) (ev rep5bw) := by
  have hxw : ∀ c ∈ xw, c < 4 := by decide
  have hrep : ∀ l ∈ rep5bw, l < 4 := by decide
  have hcw : ∀ l ∈ cw, l < 4 := by decide
  have hx := expandK_lt hxw
  have hu : ∀ l ∈ cw ++ expandK xw ++ invWord cw, l < 4 := by
    intro l hl
    simp only [List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact hcw l hl
    · exact hx l hl
    · exact invWord_lt hcw l hl
  have key := ev_eq_of_lanes hu hrep laneS_lt lane_conj
  rw [ev_append, ev_append, ev_invWord hcw, ← kev_coe hxw] at key
  exact isConj_iff.2 ⟨ev cw, key⟩

end HN5b
