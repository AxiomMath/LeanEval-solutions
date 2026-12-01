module

public import LeanEval.NikolovSegal.Defs
public import Mathlib.Tactic.Group

/-! # Key Theorem with fixed generators: bookkeeping (node `rc-kt-basic`; NS12 §3.3)

Conventions: `[a,b] = a⁻¹ b⁻¹ a b`, `x^y = y⁻¹ x y`.
For `g, v : Fin m → G`: `c(v,g) = ∏_j [v_j, g_j]` and
`τ_j(g,v) = v_j [g_{j-1}, v_{j-1}] ⋯ [g_0, v_0]` (NS12 Definition before Theorem `KT`, 0-indexed).
-/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

/-- `[a,b] = a⁻¹ b⁻¹ a b`. -/
def tc (a b : G) : G := a⁻¹ * b⁻¹ * a * b

/-- `x^y = y⁻¹ x y`. -/
def cj (x y : G) : G := y⁻¹ * x * y

/-- `c(v,g) = ∏_j [v_j, g_j]`. -/
def cProd {m : ℕ} (v g : Fin m → G) : G := prodFin fun j => tc (v j) (g j)

/-- `[g_{j-1}, v_{j-1}] ⋯ [g_0, v_0]` (empty for `j = 0`). -/
def tailComm {m : ℕ} (g v : Fin m → G) (j : Fin m) : G :=
  ((List.ofFn fun i : Fin j => tc (g ⟨i, by omega⟩) (v ⟨i, by omega⟩)).reverse).prod

/-- `τ_j(g,v) = v_j [g_{j-1},v_{j-1}] ⋯ [g_0,v_0]`. -/
def tau {m : ℕ} (g v : Fin m → G) (j : Fin m) : G := v j * tailComm g v j

/-- `h_j = (g_0 g_1 ⋯ g_{j-1})⁻¹ = g_{j-1}⁻¹ ⋯ g_0⁻¹`. -/
def hPre {m : ℕ} (g : Fin m → G) (j : Fin m) : G :=
  ((List.ofFn fun i : Fin j => g ⟨i, by omega⟩).prod)⁻¹

theorem prodFin_zero' (f : Fin 0 → G) : prodFin f = 1 := by simp [prodFin]

theorem prodFin_succ'' {n : ℕ} (f : Fin (n + 1) → G) :
    prodFin f = prodFin (fun i : Fin n => f i.castSucc) * f (Fin.last n) := by
  unfold prodFin
  rw [List.ofFn_succ', List.prod_concat]

theorem tc_inv (a b : G) : (tc a b)⁻¹ = tc b a := by unfold tc; group

theorem tailComm_eq_inv {m : ℕ} (g v : Fin m → G) (j : Fin m) :
    tailComm g v j = (prodFin fun i : Fin j => tc (v ⟨i, by omega⟩) (g ⟨i, by omega⟩))⁻¹ := by
  unfold tailComm prodFin
  rw [List.prod_inv_reverse, List.map_ofFn]
  simp [Function.comp_def, tc_inv]

theorem tailComm_last {n : ℕ} (g v : Fin (n + 1) → G) :
    tailComm g v (Fin.last n) =
      (prodFin fun i : Fin n => tc (v i.castSucc) (g i.castSucc))⁻¹ := by
  rw [tailComm_eq_inv]
  rfl

theorem tau_castSucc {n : ℕ} (g v : Fin (n + 1) → G) (j : Fin n) :
    tau g v j.castSucc = tau (fun i => g i.castSucc) (fun i => v i.castSucc) j := rfl

theorem tau_last {n : ℕ} (g v : Fin (n + 1) → G) :
    tau g v (Fin.last n) =
      v (Fin.last n) * (prodFin fun i : Fin n => tc (v i.castSucc) (g i.castSucc))⁻¹ := by
  unfold tau
  rw [tailComm_last]

theorem hPre_castSucc {n : ℕ} (g : Fin (n + 1) → G) (j : Fin n) :
    hPre g j.castSucc = hPre (fun i => g i.castSucc) j := rfl

theorem hPre_last {n : ℕ} (g : Fin (n + 1) → G) :
    hPre g (Fin.last n) = (prodFin fun i : Fin n => g i.castSucc)⁻¹ := rfl

/-- **NS12 Lemma `u-v`** (one block): `c(a·u, g) · c(u,g)⁻¹ = ∏_j [a_j, g_j]^{τ_j(g,u)}`. -/
theorem cProd_mul_left {m : ℕ} (a u g : Fin m → G) :
    cProd (fun j => a j * u j) g * (cProd u g)⁻¹ =
      prodFin fun j => cj (tc (a j) (g j)) (tau g u j) := by
  induction m with
  | zero => simp [cProd, prodFin_zero']
  | succ n ih =>
    have h1 := ih (fun i => a i.castSucc) (fun i => u i.castSucc) (fun i => g i.castSucc)
    unfold cProd at h1 ⊢
    rw [prodFin_succ'', prodFin_succ'' (fun j => tc (u j) (g j)),
      prodFin_succ'' (fun j => cj (tc (a j) (g j)) (tau g u j)), tau_last]
    have h2 : (prodFin fun i : Fin n => cj (tc (a i.castSucc) (g i.castSucc)) (tau g u i.castSucc))
        = prodFin fun j : Fin n => cj (tc (a j.castSucc) (g j.castSucc))
          (tau (fun i => g i.castSucc) (fun i => u i.castSucc) j) := rfl
    rw [h2, ← h1]
    simp only
    generalize (prodFin fun j : Fin n => tc (a j.castSucc * u j.castSucc) (g j.castSucc)) = A
    generalize (prodFin fun j : Fin n => tc (u j.castSucc) (g j.castSucc)) = C
    simp only [tc, cj]
    group

/-- `x_0 ⋯ x_{m-1} = (g_0 ⋯ g_{m-1}) c(u,g)⁻¹` where `x_j = g_j^{τ_j}`. -/
theorem prodFin_cj_tau {m : ℕ} (g u : Fin m → G) :
    (prodFin fun j => cj (g j) (tau g u j)) = prodFin g * (cProd u g)⁻¹ := by
  induction m with
  | zero => simp [cProd, prodFin_zero']
  | succ n ih =>
    have h1 := ih (fun i => g i.castSucc) (fun i => u i.castSucc)
    unfold cProd at h1 ⊢
    rw [prodFin_succ'' (fun j => cj (g j) (tau g u j)), prodFin_succ'' g,
      prodFin_succ'' (fun j => tc (u j) (g j)), tau_last]
    have h2 : (prodFin fun i : Fin n => cj (g i.castSucc) (tau g u i.castSucc))
        = prodFin fun j : Fin n => cj (g j.castSucc)
          (tau (fun i => g i.castSucc) (fun i => u i.castSucc) j) := rfl
    rw [h2, h1]
    generalize (prodFin fun j : Fin n => tc (u j.castSucc) (g j.castSucc)) = C
    generalize (prodFin fun j : Fin n => g j.castSucc) = P
    simp only [tc, cj]
    group

theorem range_fin_succ {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    Set.range f = insert (f (Fin.last n)) (Set.range fun i : Fin n => f i.castSucc) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) i
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem prodFin_mem {m : ℕ} (H : Subgroup G) (f : Fin m → G) (h : ∀ i, f i ∈ H) :
    prodFin f ∈ H := by
  unfold prodFin
  have : ∀ l : List G, (∀ x ∈ l, x ∈ H) → l.prod ∈ H := by
    intro l
    induction l with
    | nil => intro _; exact H.one_mem
    | cons a l ih =>
      intro hl
      rw [List.prod_cons]
      exact H.mul_mem (hl a (by simp)) (ih fun x hx => hl x (by simp [hx]))
  refine this _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact h i

/-- **NS12 Lemma `newgens`**: `⟨g_j^{τ_j(g,u)}⟩ = ⟨g_j^{u_j h_j}⟩`. -/
theorem closure_tau_eq {m : ℕ} (g u : Fin m → G) :
    Subgroup.closure (Set.range fun j => cj (g j) (tau g u j)) =
      Subgroup.closure (Set.range fun j => cj (g j) (u j * hPre g j)) := by
  induction m with
  | zero => simp [Set.range_eq_empty]
  | succ n ih =>
    have h1 := ih (fun i => g i.castSucc) (fun i => u i.castSucc)
    rw [range_fin_succ (fun j => cj (g j) (tau g u j)),
      range_fin_succ (fun j => cj (g j) (u j * hPre g j))]
    have e1 : (Set.range fun i : Fin n => cj (g i.castSucc) (tau g u i.castSucc)) =
        Set.range fun j : Fin n => cj (g j.castSucc)
          (tau (fun i => g i.castSucc) (fun i => u i.castSucc) j) := rfl
    have e2 : (Set.range fun i : Fin n => cj (g i.castSucc) (u i.castSucc * hPre g i.castSucc)) =
        Set.range fun j : Fin n => cj (g j.castSucc)
          (u j.castSucc * hPre (fun i => g i.castSucc) j) := rfl
    rw [e1, e2]
    set X := Set.range fun j : Fin n => cj (g j.castSucc)
          (tau (fun i => g i.castSucc) (fun i => u i.castSucc) j)
    set Y := Set.range fun j : Fin n => cj (g j.castSucc)
          (u j.castSucc * hPre (fun i => g i.castSucc) j)
    set D := prodFin fun j : Fin n => cj (g j.castSucc)
          (tau (fun i => g i.castSucc) (fun i => u i.castSucc) j) with hD
    have hDX : D ∈ Subgroup.closure X :=
      prodFin_mem _ _ fun i => Subgroup.subset_closure ⟨i, rfl⟩
    have hDY : D ∈ Subgroup.closure Y := h1 ▸ hDX
    have hDe : D = prodFin (fun i : Fin n => g i.castSucc) *
        (cProd (fun i : Fin n => u i.castSucc) (fun i : Fin n => g i.castSucc))⁻¹ :=
      prodFin_cj_tau _ _
    set xn := cj (g (Fin.last n)) (tau g u (Fin.last n))
    set yn := cj (g (Fin.last n)) (u (Fin.last n) * hPre g (Fin.last n))
    have key : xn = D⁻¹ * yn * D := by
      simp only [xn, yn]
      rw [hDe, tau_last, hPre_last]
      unfold cProd
      generalize (prodFin fun j : Fin n => tc (u j.castSucc) (g j.castSucc)) = C
      generalize (prodFin fun j : Fin n => g j.castSucc) = P
      simp only [cj]
      group
    have key' : yn = D * xn * D⁻¹ := by rw [key]; group
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ (rfl | hx)
      · have hD1 : D ∈ Subgroup.closure (insert yn Y) := Subgroup.closure_mono (Set.subset_insert _
          _) hDY
        have hy : yn ∈ Subgroup.closure (insert yn Y) := Subgroup.subset_closure (Set.mem_insert _
            _)
        rw [key]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hD1) hy) hD1
      · have : Subgroup.closure X ≤ Subgroup.closure (insert yn Y) := by
          rw [h1]; exact Subgroup.closure_mono (Set.subset_insert _ _)
        exact this (Subgroup.subset_closure hx)
    · rw [Subgroup.closure_le]
      rintro _ (rfl | hx)
      · have hD1 : D ∈ Subgroup.closure (insert xn X) := Subgroup.closure_mono (Set.subset_insert _
          _) hDX
        have hx : xn ∈ Subgroup.closure (insert xn X) := Subgroup.subset_closure (Set.mem_insert _
            _)
        rw [key']
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hD1 hx) (Subgroup.inv_mem _ hD1)
      · have : Subgroup.closure Y ≤ Subgroup.closure (insert xn X) := by
          rw [← h1]; exact Subgroup.closure_mono (Set.subset_insert _ _)
        exact this (Subgroup.subset_closure hx)

end NikolovSegal.RelComm
