module

public import Mathlib
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Counting lists of "type codes" with bounded total dimension

Auxiliary counting for `AbsIrred.isoTypes_L_le_nonabelian`: a non-abelian member
`L = T₁ × ⋯ × T_m` of the absolutely irreducible family has tensor dimensions `d i ≥ 2` with
`∏ d i ≤ n`, hence `∑ d i ≤ n`, and each `T i` is one of `≤ Q^{d i}` groups.  The number of such
data is `≤ (2Q)^n` (`exists_finset_lists`).
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.IsoCount

/-- A list of pairs `(d, j)`, `j < Q^d`, all `d ≥ 2`, with total `∑ d ≤ n`. -/
def ValidList (Q n : ℕ) (l : List (Σ d : ℕ, Fin (Q ^ d))) : Prop :=
  (∀ x ∈ l, 2 ≤ x.1) ∧ (l.map Sigma.fst).sum ≤ n

theorem sum_le_prod {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 2 ≤ d i) :
    ∑ i, d i ≤ ∏ i, d i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have h1 := ih (fun i => d i.succ) (fun i => hd _)
    have h2 := hd 0
    have h3 : 2 ≤ ∏ i : Fin m, d i.succ ∨ m = 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Or.inr rfl
      · left
        have : ∀ i : Fin m, 1 ≤ d i.succ := fun i => by have := hd i.succ; omega
        have h0 : (⟨0, hm⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
        calc 2 ≤ d (Fin.succ ⟨0, hm⟩) := hd _
          _ ≤ ∏ i : Fin m, d i.succ :=
            Finset.single_le_prod' (fun i _ => this i) h0
    rcases h3 with h3 | rfl
    · nlinarith
    · simp

theorem geom_aux (n : ℕ) : ∑ d ∈ Finset.Icc 2 (n + 1), 2 ^ (n + 1 - d) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Finset.Icc 2 (n + 1 + 1) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h, Finset.sum_insert (by simp)]
    have h2 : ∑ d ∈ Finset.Icc 2 (n + 1), 2 ^ (n + 1 + 1 - d) =
        2 * ∑ d ∈ Finset.Icc 2 (n + 1), 2 ^ (n + 1 - d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Icc] at hd
      rw [show n + 1 + 1 - d = (n + 1 - d) + 1 by omega, pow_succ]; ring
    rw [h2]
    simp only [show n + 1 + 1 - (n + 2) = 0 by omega, pow_zero]
    rw [pow_succ]
    omega

/-- All valid lists lie in a finset of size `≤ (2Q)^n`. -/
theorem exists_finset_lists (Q : ℕ) (hQ : 1 ≤ Q) (n : ℕ) :
    ∃ F : Finset (List (Σ d : ℕ, Fin (Q ^ d))),
      (∀ l, ValidList Q n l → l ∈ F) ∧ F.card ≤ (2 * Q) ^ n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ d : ℕ, ∃ G : Finset (List (Σ d : ℕ, Fin (Q ^ d))),
        (2 ≤ d → d ≤ n → (∀ l, ValidList Q (n - d) l → l ∈ G) ∧ G.card ≤ (2 * Q) ^ (n - d)) := by
      intro d
      by_cases h : 2 ≤ d ∧ d ≤ n
      · obtain ⟨G, hG⟩ := ih (n - d) (by omega)
        exact ⟨G, fun _ _ => hG⟩
      · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose G hG using key
    let F : Finset (List (Σ d : ℕ, Fin (Q ^ d))) :=
      insert [] ((Finset.Icc 2 n).biUnion fun d =>
        (Finset.univ : Finset (Fin (Q ^ d))).biUnion fun j =>
          (G d).image (List.cons ⟨d, j⟩))
    refine ⟨F, ?_, ?_⟩
    · rintro (_ | ⟨⟨d, j⟩, l⟩) ⟨h1, h2⟩
      · simp [F]
      · have hd : 2 ≤ d := h1 ⟨d, j⟩ (by simp)
        have hsum : d + (l.map Sigma.fst).sum ≤ n := by simpa using h2
        have hv : ValidList Q (n - d) l :=
          ⟨fun x hx => h1 x (by simp [hx]), by omega⟩
        have := (hG d hd (by omega)).1 l hv
        simp only [F, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ,
          true_and, Finset.mem_image]
        exact Or.inr ⟨d, ⟨hd, by omega⟩, j, l, this, rfl⟩
    · have h1 : F.card ≤ 1 + ∑ d ∈ Finset.Icc 2 n, Q ^ d * (2 * Q) ^ (n - d) := by
        refine (Finset.card_insert_le _ _).trans ?_
        rw [add_comm]
        refine Nat.add_le_add_left ?_ _
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d hd => ?_)
        rw [Finset.mem_Icc] at hd
        refine Finset.card_biUnion_le.trans ?_
        have : ∀ j ∈ (Finset.univ : Finset (Fin (Q ^ d))),
            ((G d).image (List.cons ⟨d, j⟩)).card ≤ (2 * Q) ^ (n - d) := fun j _ =>
          Finset.card_image_le.trans (hG d hd.1 hd.2).2
        refine (Finset.sum_le_sum this).trans ?_
        simp
      refine h1.trans ?_
      -- 1 + ∑_{d=2}^n Q^d (2Q)^(n-d) ≤ (2Q)^n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have e1 : ∀ d ∈ Finset.Icc 2 n, Q ^ d * (2 * Q) ^ (n - d) = Q ^ n * 2 ^ (n - d) := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        rw [mul_pow, show n = d + (n - d) by omega, pow_add Q d (n - d)]
        simp only [Nat.add_sub_cancel_left]
        ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
      have e2 := geom_aux (n - 1)
      rw [show n - 1 + 1 = n by omega] at e2
      have hQn : 1 ≤ Q ^ n := Nat.one_le_pow _ _ hQ
      calc 1 + Q ^ n * ∑ d ∈ Finset.Icc 2 n, 2 ^ (n - d)
          ≤ Q ^ n * (∑ d ∈ Finset.Icc 2 n, 2 ^ (n - d) + 1) := by nlinarith
        _ = Q ^ n * 2 ^ (n - 1) := by rw [e2]
        _ ≤ Q ^ n * 2 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = (2 * Q) ^ n := by rw [mul_pow]; ring

/-- The projective general linear group `PGL_d(K) = GL_d(K) / Z`. -/
abbrev PGLq (d : ℕ) (K : Type) [Field K] : Type :=
  Matrix.GeneralLinearGroup (Fin d) K ⧸ Subgroup.center (Matrix.GeneralLinearGroup (Fin d) K)

/-- Reindexing a dependent product of groups along an equivalence of index types. -/
def piCongrLeftMul {ι ι' : Type*} (H : ι' → Type*) [∀ j, Mul (H j)] (e : ι ≃ ι') :
    (∀ i, H (e i)) ≃* ∀ j, H j :=
  { Equiv.piCongrLeft H e with
    map_mul' := fun a b => by
      funext j
      obtain ⟨i, rfl⟩ := e.surjective j
      simp [Equiv.piCongrLeft_apply_apply] }

end NikolovSegal.MS.PSL.IsoCount
