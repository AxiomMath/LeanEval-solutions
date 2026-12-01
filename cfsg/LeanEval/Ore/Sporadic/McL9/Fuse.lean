module

public import LeanEval.Ore.Sporadic.McL9.Words
public import LeanEval.Ore.Sporadic.McL9.Export9

/-!
# McL: `conj o` is an automorphism of `Gp` exchanging the two classes of elements of order 9
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.McL9

open Equiv CFSG.LeanEval.Ore.McLS CFSG.LeanEval.Ore.CertKit CFSG.LeanEval.Ore.CertKit.McL CFSG.Sporadic.McL
  CFSG.Sporadic.McL.Native CFSG.Sporadic.Th CFSG.LeanEval.Ore.Sporadic

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem tab_of_cd (σ : Perm (Fin 275)) (c T : Nat) (hcd : cd σ = c)
    (hT : ∀ p < 275, lk T p = digit 275 c p) : ∀ p (hp : p < 275), (σ ⟨p, hp⟩).val = lk T p := by
  intro p hp
  rw [hT p hp, ← hcd, digit_cd σ p hp]

theorem tabA : ∀ p (hp : p < 275), (ρ a ⟨p, hp⟩).val = LT 0 p := by
  refine tab_of_cd _ (codeL 275 alphaL) _ cdA ?_
  decide +kernel

theorem tabB : ∀ p (hp : p < 275), (ρ b ⟨p, hp⟩).val = LT 1 p := by
  refine tab_of_cd _ (codeL 275 betaL) _ cdB ?_
  decide +kernel

theorem tabO : ∀ p (hp : p < 275), (Oel ⟨p, hp⟩).val = LT 3 p := by
  intro p hp
  have h := List.all_eq_true.1 (List.all_eq_true.1 tabOK_true 3 (by simp)) p (List.mem_range.2 hp)
  have h' : LT 3 p < 275 := by simpa [Nat.blt_eq] using h
  show lk (TT 3) p % 275 = LT 3 p
  exact Nat.mod_eq_of_lt h'

theorem tabSpec_of {T1 T2 : Perm (Fin 275)} (c1 c2 : Nat) (h1 : cd T1 = c1) (h2 : cd T2 = c2)
    (e1 : ∀ p < 275, lk (TT 4) p = digit 275 c1 p) (e2 : ∀ p < 275, lk (TT 5) p = digit 275 c2 p) :
    TabSpec T1 T2 :=
  ⟨tabA, tabB, tabO, tab_of_cd T1 c1 _ h1 e1, tab_of_cd T2 c2 _ h2 e2⟩

theorem letOK_dec (n : Nat) : ∀ l ∈ decW n, LetOK l := by
  intro l hl
  have := decW_lt n l hl
  unfold LetOK
  omega

theorem letOK_app {w₁ w₂ : List Nat} (h₁ : ∀ l ∈ w₁, LetOK l) (h₂ : ∀ l ∈ w₂, LetOK l) :
    ∀ l ∈ w₁ ++ w₂, LetOK l := by
  intro l hl
  rcases List.mem_append.1 hl with h | h
  · exact h₁ l h
  · exact h₂ l h

theorem letOK_of_lt2 {w : List Nat} (h : ∀ l ∈ w, l < 2) : ∀ l ∈ w, LetOK l := by
  intro l hl
  have := h l hl
  unfold LetOK
  omega

theorem prod_mem_Gp (T1 T2 : Perm (Fin 275)) (w : List Nat) (hw : ∀ l ∈ w, l < 2) :
    (w.map (LP T1 T2)).prod ∈ Gp := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  have := hw l hl
  interval_cases l
  · simpa [LP] using ρ_mem_Gp a
  · simpa [LP] using ρ_mem_Gp b

theorem conj_eq' {G : Type*} [Group G] (c x y : G) (h : c * x = y * c) : c * x * c⁻¹ = y := by
  rw [h]; group

theorem conj_eq'' {G : Type*} [Group G] (c o x y : G) (h : c * (o * x) = y * (c * o)) :
    c * (o * x * o⁻¹) * c⁻¹ = y := by
  have : (c * o) * x * (c * o)⁻¹ = y := conj_eq' (c * o) x y (by rw [mul_assoc]; exact h)
  rw [← this]; group

theorem letOK_small {w : List Nat} (h : ∀ l ∈ w, l = 0 ∨ l = 1 ∨ l = 3 ∨ l = 4 ∨ l = 5) :
    ∀ l ∈ w, LetOK l := h

/-- the facts, for permutations `T1, T2` with the tables of `τ21, τ22` -/
theorem fuse_facts {T1 T2 : Perm (Fin 275)} (H : TabSpec T1 T2) :
    (∀ x ∈ Gp, Oel * x * Oel⁻¹ ∈ Gp) ∧
    (∃ c ∈ Gp, c * (T1 * T1) * c⁻¹ = T2) ∧ (∃ c ∈ Gp, c * (T2 * T2) * c⁻¹ = T1) ∧
    (∃ c ∈ Gp, c * (Oel * T1 * Oel⁻¹) * c⁻¹ = T2) ∧ (∃ c ∈ Gp, c * (Oel * T2 * Oel⁻¹) * c⁻¹ = T1) ∧
    Oel ^ 4 = 1 := by
  have small : ∀ {w : List Nat}, (∀ l ∈ w, l = 0 ∨ l = 1 ∨ l = 3 ∨ l = 4 ∨ l = 5) → ∀ l ∈ w, LetOK l :=
    fun h => h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `o` normalises `Gp`
    have eA : Oel * ρ a = (((decW WdA).map (LP T1 T2)).prod) * Oel := by
      have := prod_eq_of_chk H [3, 0] (decW WdA ++ [3]) (by intro l hl; simp at hl; unfold LetOK; omega)
        (letOK_app (letOK_dec _) (by intro l hl; simp at hl; unfold LetOK; omega)) (by decide +kernel)
      simpa [LP, List.map_append] using this
    have eB : Oel * ρ b = (((decW WdB).map (LP T1 T2)).prod) * Oel := by
      have := prod_eq_of_chk H [3, 1] (decW WdB ++ [3]) (by intro l hl; simp at hl; unfold LetOK; omega)
        (letOK_app (letOK_dec _) (by intro l hl; simp at hl; unfold LetOK; omega)) (by decide +kernel)
      simpa [LP, List.map_append] using this
    have key : ∀ x ∈ Subgroup.closure ({ρ a, ρ b} : Set (Perm (Fin 275))), Oel * x * Oel⁻¹ ∈ Gp := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · rw [conj_eq' _ _ _ eA]; exact prod_mem_Gp T1 T2 _ (decW_lt _)
        · rw [conj_eq' _ _ _ eB]; exact prod_mem_Gp T1 T2 _ (decW_lt _)
      | one => simpa using Gp.one_mem
      | mul x y _ _ hx hy =>
        have : Oel * (x * y) * Oel⁻¹ = (Oel * x * Oel⁻¹) * (Oel * y * Oel⁻¹) := by group
        rw [this]; exact Gp.mul_mem hx hy
      | inv x _ hx =>
        have : Oel * x⁻¹ * Oel⁻¹ = (Oel * x * Oel⁻¹)⁻¹ := by group
        rw [this]; exact Gp.inv_mem hx
    intro x hx
    exact key x (Gp_closure ▸ hx)
  · have e : (((decW WdCA).map (LP T1 T2)).prod) * (T1 * T1) = T2 * (((decW WdCA).map (LP T1 T2)).prod) := by
      have := prod_eq_of_chk H (decW WdCA ++ [4, 4]) ([5] ++ decW WdCA)
        (letOK_app (letOK_dec _) (by intro l hl; simp at hl; unfold LetOK; omega))
        (letOK_app (by intro l hl; simp at hl; unfold LetOK; omega) (letOK_dec _)) (by decide +kernel)
      simpa [LP, List.map_append] using this
    exact ⟨_, prod_mem_Gp T1 T2 _ (decW_lt _), conj_eq' _ _ _ e⟩
  · have e : (((decW WdCB).map (LP T1 T2)).prod) * (T2 * T2) = T1 * (((decW WdCB).map (LP T1 T2)).prod) := by
      have := prod_eq_of_chk H (decW WdCB ++ [5, 5]) ([4] ++ decW WdCB)
        (letOK_app (letOK_dec _) (by intro l hl; simp at hl; unfold LetOK; omega))
        (letOK_app (by intro l hl; simp at hl; unfold LetOK; omega) (letOK_dec _)) (by decide +kernel)
      simpa [LP, List.map_append] using this
    exact ⟨_, prod_mem_Gp T1 T2 _ (decW_lt _), conj_eq' _ _ _ e⟩
  · have e : (((decW WdCC).map (LP T1 T2)).prod) * (Oel * T1) =
        T2 * ((((decW WdCC).map (LP T1 T2)).prod) * Oel) := by
      have := prod_eq_of_chk H (decW WdCC ++ [3, 4]) ([5] ++ decW WdCC ++ [3])
        (letOK_app (letOK_dec _) (by intro l hl; simp at hl; unfold LetOK; omega))
        (letOK_app (letOK_app (by intro l hl; simp at hl; unfold LetOK; omega) (letOK_dec _))
          (by intro l hl; simp at hl; unfold LetOK; omega)) (by decide +kernel)
      simpa [LP, List.map_append, mul_assoc] using this
    exact ⟨_, prod_mem_Gp T1 T2 _ (decW_lt _), conj_eq'' _ _ _ _ e⟩
  · have e : (((decW WdCD).map (LP T1 T2)).prod) * (Oel * T2) =
        T1 * ((((decW WdCD).map (LP T1 T2)).prod) * Oel) := by
      have := prod_eq_of_chk H (decW WdCD ++ [3, 5]) ([4] ++ decW WdCD ++ [3])
        (letOK_app (letOK_dec _) (by intro l hl; simp at hl; unfold LetOK; omega))
        (letOK_app (letOK_app (by intro l hl; simp at hl; unfold LetOK; omega) (letOK_dec _))
          (by intro l hl; simp at hl; unfold LetOK; omega)) (by decide +kernel)
      simpa [LP, List.map_append, mul_assoc] using this
    exact ⟨_, prod_mem_Gp T1 T2 _ (decW_lt _), conj_eq'' _ _ _ _ e⟩

  · have := prod_eq_of_chk H [3, 3, 3, 3] [] (by intro l hl; simp at hl; unfold LetOK; omega)
      (by intro l hl; simp at hl) (by decide +kernel)
    simpa [LP, pow_succ, mul_assoc] using this

end CFSG.LeanEval.Ore.McL9
