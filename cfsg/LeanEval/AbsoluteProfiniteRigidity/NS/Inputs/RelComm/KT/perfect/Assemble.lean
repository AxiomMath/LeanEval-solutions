module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Soluble

/-! # Perfect case: bookkeeping for the block perturbations

The blocks `v b` are perturbed by `a_b = pertA …` (a bijective reparametrisation of the
`N`-valued tuple `a'_b`), so that `∏_b c(a_b v_b) = (∏_b ∏_j [a'_{bj}, x_{bj}]) · ∏_b c(v_b)` with `x_b`
the directions of block `b` conjugated by the preceding block values, and the directions of the
new block are `N`-conjugates of those of `v_b` (up to the reparametrisation). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm

variable {G : Type u} [Group G]

/-- `c_0 ⋯ c_{b-1}`. -/
def pre {n : ℕ} (c : Fin n → G) (b : Fin n) : G := ((List.ofFn c).take b).prod

theorem prodFin_pert : ∀ (n : ℕ) (c R : Fin n → G),
    prodFin (fun b => (pre c b)⁻¹ * R b * pre c b * c b) = prodFin R * prodFin c := by
  intro n
  induction n with
  | zero => intro c R; simp [prodFin]
  | succ n ih =>
    intro c R
    have hpre0 : pre c 0 = 1 := by simp [pre]
    have hpres : ∀ b : Fin n, pre c b.succ = c 0 * pre (fun i => c i.succ) b := by
      intro b; simp [pre, List.ofFn_succ]
    have h := ih (fun i => c i.succ) (fun i => (c 0)⁻¹ * R i.succ * c 0)
    have hc := prodFin_conj (c 0)⁻¹ (fun i : Fin n => R i.succ)
    simp only [inv_inv] at hc
    have e : (fun i : Fin n => (pre c i.succ)⁻¹ * R i.succ * pre c i.succ * c i.succ) =
        fun i => (pre (fun i => c i.succ) i)⁻¹ * ((c 0)⁻¹ * R i.succ * c 0) *
          pre (fun i => c i.succ) i * c i.succ := by
      funext i; rw [hpres]; group
    have key : prodFin (fun b => (pre c b)⁻¹ * R b * pre c b * c b) =
        (R 0 * c 0) * prodFin (fun i : Fin n => (pre c i.succ)⁻¹ * R i.succ * pre c i.succ * c i.succ) := by
      simp [prodFin, List.ofFn_succ, hpre0]
    rw [key, e, h, hc]
    have k2 : ∀ (f : Fin (n + 1) → G), prodFin f = f 0 * prodFin (fun i : Fin n => f i.succ) := by
      intro f; simp [prodFin, List.ofFn_succ]
    rw [k2 R, k2 c]
    group

/-- The perturbation of a block, reparametrised. -/
def pertA {L : ℕ} (y u : Fin L → G) (M : G) (a' : Fin L → G) (j : Fin L) : G :=
  tau y u j * (M⁻¹ * a' j * M) * (tau y u j)⁻¹

theorem pertA_mem {L : ℕ} (N : Subgroup G) [N.Normal] (y u : Fin L → G) (M : G) (a' : Fin L → G)
    (ha : ∀ j, a' j ∈ N) (j : Fin L) : pertA y u M a' j ∈ N := by
  have : M⁻¹ * a' j * M ∈ N := by
    simpa using (inferInstance : N.Normal).conj_mem _ (ha j) M⁻¹
  exact (inferInstance : N.Normal).conj_mem _ this _

theorem cProd_pertA {L : ℕ} (y u : Fin L → G) (M : G) (a' : Fin L → G) :
    cProd (fun j => pertA y u M a' j * u j) y =
      M⁻¹ * (prodFin fun j => pcomm (a' j) (M * cj (y j) (tau y u j) * M⁻¹)) * M * cProd u y := by
  have h1 := cProd_mul_left (pertA y u M a') u y
  have e : (prodFin fun j => cj (tc (pertA y u M a' j) (y j)) (tau y u j)) =
      M⁻¹ * (prodFin fun j => pcomm (a' j) (M * cj (y j) (tau y u j) * M⁻¹)) * M := by
    have := prodFin_conj M⁻¹ (fun j => pcomm (a' j) (M * cj (y j) (tau y u j) * M⁻¹))
    simp only [inv_inv] at this
    rw [← this]
    congr 1; funext j
    have := pcomm_conj_conj M⁻¹ (a' j) (M * cj (y j) (tau y u j) * M⁻¹)
    simp only [inv_inv] at this
    rw [← this]
    simp only [tc, pcomm, cj, pertA]; group
  rw [e] at h1
  rw [← h1]; group

/-- Density transfers along the reparametrisation `a' ↦ a`, and generation of the new directions
is generation of the `N`-conjugates of `s_j⁻¹ y_j s_j`, `s_j = u_j h_j`. -/
theorem good_dense {L : ℕ} (N : Subgroup G) [N.Normal] (y u : Fin L → G) (M : G) (δ : ℝ)
    (hd : (1 - δ) * (Nat.card N : ℝ) ^ L ≤
      Nat.card {β : Fin L → N //
        Subgroup.closure (Set.range fun j =>
          ((β j : N) : G)⁻¹ * cj (y j) (u j * hPre y j) * ((β j : N) : G)) = ⊤}) :
    ∃ W : Set (Fin L → N), (1 - δ) * (Nat.card N : ℝ) ^ L ≤ Nat.card W ∧
      ∀ a' ∈ W, Subgroup.closure (Set.range fun j => cj (y j)
        (tau y (fun j => pertA y u M (fun j => ((a' j : N) : G)) j * u j) j)) = ⊤ := by
  classical
  set e : Fin L → G := fun j => (u j * hPre y j)⁻¹ * tau y u j * M⁻¹ with he
  let φ : (Fin L → N) ≃ (Fin L → N) := Equiv.piCongrRight fun j => (MulAut.conjNormal (e j)).toEquiv
  let P : (Fin L → N) → Prop := fun β =>
    Subgroup.closure (Set.range fun j =>
      ((β j : N) : G)⁻¹ * cj (y j) (u j * hPre y j) * ((β j : N) : G)) = ⊤
  refine ⟨{a' | P (φ a')}, ?_, ?_⟩
  · refine hd.trans (le_of_eq ?_)
    congr 1
    exact (Nat.card_congr (Equiv.subtypeEquiv φ (fun _ => Iff.rfl))).symm
  · intro a' ha'
    rw [closure_tau_eq]
    refine Eq.trans (congrArg Subgroup.closure (congrArg Set.range ?_)) ha'
    funext j
    have : ((φ a' j : N) : G) = e j * (a' j : G) * (e j)⁻¹ := by
      simp [φ, MulAut.conjNormal_apply]
    rw [this]
    simp only [pertA, cj, he]
    group

end NikolovSegal.RelComm
