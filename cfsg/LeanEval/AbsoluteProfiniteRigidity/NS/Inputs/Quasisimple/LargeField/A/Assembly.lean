module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.CoverUtil
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Unip12
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Unip3
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Vblock
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Small
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Transfer
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Bruhat
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Descent

/-!
# Assembly (node `lf-A5c`): from the nodes to `sl_core`

* `unip_cover`: `unip12` + `unip3` (concatenate with `prodFin` over `Fin.append`).
* `ucover_large` (`n ≥ 6`): `Uplus = Umid * Vgrp`, `Umid` via `transfer` + `unip_cover` for
  `SL_{n-2}` (`n - 2 ≥ 4`), `Vgrp` via `vblock`.
* `ucover`: `ucover_large` + `ucover_small`.
* `sl_core`: `sl_eq_UUUU`, four blocks; the `U₋` blocks by conjugating with `wAnti`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

theorem Ulay_le_Uplus (n : ℕ) (K : Type) [Field K] (k : ℕ) : Ulay n K (k + 1) ≤ Uplus n K := by
  intro g hg i j hij
  exact hg i j (by simp only [max_def] at hij ⊢; split_ifs at hij ⊢ <;> omega)

theorem unip_cover : ∃ K₁ L : ℕ, ∀ (n : ℕ) (K : Type) [Field K] [Finite K], K₁ < Nat.card K →
    ∀ (σ : Fin L → (K ≃+* K)) (ε : Fin L → ℕ), (∀ i, ε i ≤ 1) →
    ∃ (η : Fin L → Fin n → Kˣ) (u : Fin L → SL n K), (∀ i, u i ∈ Uplus n K) ∧
      ∀ g ∈ Uplus n K, ∃ x : Fin L → SL n K, (∀ i, x i ∈ Uplus n K) ∧
        g = prodFin fun i => twComm (MulAut.conj (u i) * slConjD (η i) *
          (slFld (σ i) * slTau n K ^ ε i)) (x i) := by
  obtain ⟨K₁, L₁, h12⟩ := unip12
  obtain ⟨K₂, L₂, h3⟩ := unip3
  refine ⟨max K₁ K₂, L₁ + (L₂ + 1), ?_⟩
  intro n K _ _ hK σ ε hε
  obtain ⟨η₁, H1⟩ := h12 n K (lt_of_le_of_lt (le_max_left _ _) hK)
    (fun i => σ (Fin.castAdd _ i)) (fun i => ε (Fin.castAdd _ i)) (fun i => hε _)
  obtain ⟨η₂, u₂, hu₂, H2⟩ := h3 n K (lt_of_le_of_lt (le_max_right _ _) hK)
    (fun j => σ (Fin.natAdd L₁ j)) (fun j => ε (Fin.natAdd L₁ j)) (fun j => hε _)
  refine ⟨Fin.append η₁ η₂, Fin.append (fun _ => 1) u₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using one_mem _
    · simpa using hu₂ j
  · intro g hg
    obtain ⟨x₁, hx₁, hr⟩ := H1 g hg
    set P₁ := prodFin fun i => twComm (slConjD (η₁ i) * (slFld (σ (Fin.castAdd _ i)) *
      slTau n K ^ ε (Fin.castAdd _ i))) (x₁ i) with hP₁
    obtain ⟨x₂, hx₂, e⟩ := H2 (P₁⁻¹ * g) hr
    refine ⟨Fin.append x₁ x₂, fun i => ?_, ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using hx₁ j
      · simpa using Ulay_le_Uplus n K 2 (hx₂ j)
    · have hg2 : g = P₁ * (prodFin fun j => twComm (MulAut.conj (u₂ j) * slConjD (η₂ j) *
          (slFld (σ (Fin.natAdd L₁ j)) * slTau n K ^ ε (Fin.natAdd L₁ j))) (x₂ j)) := by
        rw [← e]; simp
      have hf : (fun i => twComm (MulAut.conj (Fin.append (fun _ => (1 : SL n K)) u₂ i) *
            slConjD (Fin.append η₁ η₂ i) * (slFld (σ i) * slTau n K ^ ε i))
            (Fin.append x₁ x₂ i)) =
          Fin.append (fun i => twComm (slConjD (η₁ i) * (slFld (σ (Fin.castAdd _ i)) *
            slTau n K ^ ε (Fin.castAdd _ i))) (x₁ i))
            (fun j => twComm (MulAut.conj (u₂ j) * slConjD (η₂ j) *
          (slFld (σ (Fin.natAdd L₁ j)) * slTau n K ^ ε (Fin.natAdd L₁ j))) (x₂ j)) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      rw [hf, prodFin_append]
      exact hg2

open Pointwise in
theorem ucover_large : ∃ K₀ L : ℕ, ∀ (n : ℕ), 6 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (t : Fin L → Kˣ) (σ : Fin L → (K ≃+* K)) (ε : Fin L → ℕ),
    (∀ i, ε i ≤ 1) → ∃ c : Fin L → SL n K, ∀ g ∈ Uplus n K, ∃ x : Fin L → SL n K,
      (∀ i, x i ∈ Uplus n K) ∧
      g = prodFin fun i => twComm (MulAut.conj (c i) * slStd n K (t i) (σ i) (ε i)) (x i) := by
  obtain ⟨K₁, L₁, hu⟩ := unip_cover
  obtain ⟨K₂, L₂, hv⟩ := vblock
  refine ⟨max K₁ K₂, L₁ + L₂, ?_⟩
  intro n hn K _ _ hK t σ ε hε
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨η, u, hu', H⟩ := hu m K (lt_of_le_of_lt (le_max_left _ _) hK)
    (fun i => σ (Fin.castAdd _ i)) (fun i => ε (Fin.castAdd _ i)) (fun i => hε _)
  choose c' hc' using fun i : Fin L₁ => transfer m K (t (Fin.castAdd _ i)) (σ (Fin.castAdd _ i))
    (ε (Fin.castAdd _ i)) (hε _) (η i)
  obtain ⟨cv, Hv⟩ := hv (m + 2) hn K (lt_of_le_of_lt (le_max_right _ _) hK)
    (fun j => t (Fin.natAdd L₁ j)) (fun j => σ (Fin.natAdd L₁ j)) (fun j => ε (Fin.natAdd L₁ j))
    (fun j => hε _)
  refine ⟨Fin.append (fun i => midEmbed m K (u i) * c' i) cv, ?_⟩
  -- the two covers
  have H1 : CoverSet (Uplus m K : Set (SL m K)) (Uplus m K : Set (SL m K))
      (fun i => MulAut.conj (u i) * slConjD (η i) *
        (slFld (σ (Fin.castAdd _ i)) * slTau m K ^ ε (Fin.castAdd _ i))) := by
    intro g hg
    obtain ⟨x, hx, e⟩ := H g hg
    exact ⟨x, hx, e⟩
  have H1' := H1.map (midEmbed m K)
    (β' := fun i => MulAut.conj (midEmbed m K (u i) * c' i) *
      slStd (m + 2) K (t (Fin.castAdd _ i)) (σ (Fin.castAdd _ i)) (ε (Fin.castAdd _ i)))
    (fun i x => by
      have h1 := hc' i x
      have hm : MulAut.conj (midEmbed m K (u i) * c' i) =
          MulAut.conj (midEmbed m K (u i)) * MulAut.conj (c' i) := map_mul _ _ _
      rw [hm, mul_assoc, MulAut.mul_apply, h1]
      simp [MulAut.conj_apply, MulAut.mul_apply, map_mul, map_inv])
  have H2 : CoverSet (Vgrp (m + 2) K : Set (SL (m + 2) K)) (Vgrp (m + 2) K : Set (SL (m + 2) K))
      (fun j => MulAut.conj (cv j) * slStd (m + 2) K (t (Fin.natAdd L₁ j))
        (σ (Fin.natAdd L₁ j)) (ε (Fin.natAdd L₁ j))) := by
    intro g hg
    obtain ⟨x, hx, e⟩ := Hv g hg
    exact ⟨x, hx, e⟩
  have H1'' := H1'.mono (S' := (midEmbed m K) '' (Uplus m K : Set (SL m K))) subset_rfl
    (X' := (Uplus (m + 2) K : Set (SL (m + 2) K))) (by
      rintro _ ⟨y, hy, rfl⟩
      have : midEmbed m K y ∈ Umid (m + 2) K := by
        rw [← midEmbed_Uplus]; exact ⟨y, hy, rfl⟩
      exact Umid_le_Uplus _ _ this)
  have H2'' := H2.mono (S' := (Vgrp (m + 2) K : Set (SL (m + 2) K))) subset_rfl
    (X' := (Uplus (m + 2) K : Set (SL (m + 2) K))) (fun y hy => Vgrp_le_Uplus _ _ hy)
  have Hm := H1''.mul H2''
  have hfun : (fun i : Fin (L₁ + L₂) => MulAut.conj (Fin.append (fun i => midEmbed m K (u i) * c' i) cv i) *
      slStd (m + 2) K (t i) (σ i) (ε i)) = Fin.append
      (fun i => MulAut.conj (midEmbed m K (u i) * c' i) *
        slStd (m + 2) K (t (Fin.castAdd _ i)) (σ (Fin.castAdd _ i)) (ε (Fin.castAdd _ i)))
      (fun j => MulAut.conj (cv j) * slStd (m + 2) K (t (Fin.natAdd L₁ j))
        (σ (Fin.natAdd L₁ j)) (ε (Fin.natAdd L₁ j))) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := Uplus_eq_mul (m + 2) K g hg
  rw [← midEmbed_Uplus] at ha
  obtain ⟨x, hx, e⟩ := Hm (a * b) ⟨a, ha, b, hb, rfl⟩
  rw [← hfun] at e
  exact ⟨x, hx, e⟩

theorem ucover : ∃ K₀ L : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (t : Fin L → Kˣ) (σ : Fin L → (K ≃+* K)) (ε : Fin L → ℕ),
    (∀ i, ε i ≤ 1) → ∃ c : Fin L → SL n K, ∀ g ∈ Uplus n K, ∃ x : Fin L → SL n K,
      (∀ i, x i ∈ Uplus n K) ∧
      g = prodFin fun i => twComm (MulAut.conj (c i) * slStd n K (t i) (σ i) (ε i)) (x i) := by
  obtain ⟨K₁, L₁, hs⟩ := ucover_small
  obtain ⟨K₂, L₂, hl⟩ := ucover_large
  refine ⟨max K₁ K₂, L₁ + L₂, ?_⟩
  intro n hn K _ _ hK t σ ε hε
  by_cases h5 : n ≤ 5
  · obtain ⟨c₁, H⟩ := hs n hn h5 K (lt_of_le_of_lt (le_max_left _ _) hK)
      (fun i => t (Fin.castAdd _ i)) (fun i => σ (Fin.castAdd _ i)) (fun i => ε (Fin.castAdd _ i))
      (fun i => hε _)
    refine ⟨Fin.append c₁ (fun _ => 1), ?_⟩
    have H1 : CoverSet (Uplus n K : Set (SL n K)) (Uplus n K : Set (SL n K))
        (fun i => MulAut.conj (c₁ i) * slStd n K (t (Fin.castAdd _ i)) (σ (Fin.castAdd _ i))
          (ε (Fin.castAdd _ i))) := fun g hg => H g hg
    have H2 := H1.pad (one_mem (Uplus n K)) (fun j : Fin L₂ =>
      MulAut.conj ((1 : SL n K)) * slStd n K (t (Fin.natAdd L₁ j)) (σ (Fin.natAdd L₁ j))
        (ε (Fin.natAdd L₁ j)))
    have hfun : (fun i : Fin (L₁ + L₂) => MulAut.conj (Fin.append c₁ (fun _ => (1 : SL n K)) i) *
        slStd n K (t i) (σ i) (ε i)) = Fin.append
        (fun i => MulAut.conj (c₁ i) * slStd n K (t (Fin.castAdd _ i)) (σ (Fin.castAdd _ i))
          (ε (Fin.castAdd _ i)))
        (fun j : Fin L₂ => MulAut.conj ((1 : SL n K)) * slStd n K (t (Fin.natAdd L₁ j))
          (σ (Fin.natAdd L₁ j)) (ε (Fin.natAdd L₁ j))) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    intro g hg
    obtain ⟨x, hx, e⟩ := H2 g hg
    rw [← hfun] at e
    exact ⟨x, hx, e⟩
  · obtain ⟨c₂, H⟩ := hl n (by omega) K (lt_of_le_of_lt (le_max_right _ _) hK)
      (fun i => t (Fin.natAdd L₁ i)) (fun i => σ (Fin.natAdd L₁ i)) (fun i => ε (Fin.natAdd L₁ i))
      (fun i => hε _)
    refine ⟨Fin.append (fun _ => 1) c₂, ?_⟩
    have H1 : CoverSet (Uplus n K : Set (SL n K)) (Uplus n K : Set (SL n K))
        (fun i => MulAut.conj (c₂ i) * slStd n K (t (Fin.natAdd L₁ i)) (σ (Fin.natAdd L₁ i))
          (ε (Fin.natAdd L₁ i))) := fun g hg => H g hg
    have H2 := H1.pad_left (one_mem (Uplus n K)) (fun j : Fin L₁ =>
      MulAut.conj ((1 : SL n K)) * slStd n K (t (Fin.castAdd _ j)) (σ (Fin.castAdd _ j))
        (ε (Fin.castAdd _ j)))
    have hfun : (fun i : Fin (L₁ + L₂) => MulAut.conj (Fin.append (fun _ => (1 : SL n K)) c₂ i) *
        slStd n K (t i) (σ i) (ε i)) = Fin.append
        (fun j : Fin L₁ => MulAut.conj ((1 : SL n K)) * slStd n K (t (Fin.castAdd _ j))
          (σ (Fin.castAdd _ j)) (ε (Fin.castAdd _ j)))
        (fun i => MulAut.conj (c₂ i) * slStd n K (t (Fin.natAdd L₁ i)) (σ (Fin.natAdd L₁ i))
          (ε (Fin.natAdd L₁ i))) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    intro g hg
    obtain ⟨x, hx, e⟩ := H2 g hg
    rw [← hfun] at e
    exact ⟨x, hx, e⟩

theorem cover_Uminus {n : ℕ} {K : Type} [Field K] {L : ℕ} (θ : Fin L → MulAut (SL n K))
    (c : Fin L → SL n K)
    (h : CoverSet (Uplus n K : Set (SL n K)) Set.univ (fun j => MulAut.conj (c j) * θ j)) :
    CoverSet (Uminus n K : Set (SL n K)) Set.univ
      (fun j => MulAut.conj (wAnti n K * c j * θ j (wAnti n K)⁻¹) * θ j) := by
  have h1 := h.conj (wAnti n K)
  have hS : (MulAut.conj (wAnti n K) '' (Uplus n K : Set (SL n K))) = (Uminus n K : Set (SL n K)) := by
    rw [← wAnti_conj_Uplus n K]; rfl
  rw [hS] at h1
  have h2 := h1.mono subset_rfl (Set.subset_univ _)
  have hβ : (fun j => MulAut.conj (wAnti n K) * (MulAut.conj (c j) * θ j) * (MulAut.conj (wAnti n K))⁻¹) =
      fun j => MulAut.conj (wAnti n K * c j * θ j (wAnti n K)⁻¹) * θ j := by
    funext j
    ext x
    simp [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, mul_assoc]
  rw [hβ] at h2
  exact h2

open Pointwise in
theorem sl_core : ∃ K₀ M : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (t : Fin M → Kˣ) (σ : Fin M → (K ≃+* K)) (ε : Fin M → ℕ),
    (∀ i, ε i ≤ 1) → ∃ c : Fin M → SL n K, ∀ g : SL n K, ∃ x : Fin M → SL n K,
      g = prodFin fun i => twComm (MulAut.conj (c i) * slStd n K (t i) (σ i) (ε i)) (x i) := by
  obtain ⟨K₀, L₀, hu⟩ := ucover
  refine ⟨K₀, 8 * (L₀ + L₀), ?_⟩
  intro n hn K _ _ hK t σ ε hε
  -- parameters of block `i`, position `j`
  let P : Fin 8 → Fin (L₀ + L₀) → Fin (8 * (L₀ + L₀)) := fun i j => finProdFinEquiv (i, j)
  have hc : ∀ i : Fin 8, ∃ (c₁ c₂ : Fin L₀ → SL n K),
      CoverSet (Uplus n K : Set (SL n K)) Set.univ (fun j => MulAut.conj (c₁ j) *
        slStd n K (t (P i (Fin.castAdd _ j))) (σ (P i (Fin.castAdd _ j))) (ε (P i (Fin.castAdd _ j)))) ∧
      CoverSet (Uplus n K : Set (SL n K)) Set.univ (fun j => MulAut.conj (c₂ j) *
        slStd n K (t (P i (Fin.natAdd _ j))) (σ (P i (Fin.natAdd _ j))) (ε (P i (Fin.natAdd _ j)))) := by
    intro i
    obtain ⟨c₁, H₁⟩ := hu n hn K hK (fun j => t (P i (Fin.castAdd _ j)))
      (fun j => σ (P i (Fin.castAdd _ j))) (fun j => ε (P i (Fin.castAdd _ j))) (fun j => hε _)
    obtain ⟨c₂, H₂⟩ := hu n hn K hK (fun j => t (P i (Fin.natAdd _ j)))
      (fun j => σ (P i (Fin.natAdd _ j))) (fun j => ε (P i (Fin.natAdd _ j))) (fun j => hε _)
    exact ⟨c₁, c₂, fun g hg => let ⟨x, _, e⟩ := H₁ g hg; ⟨x, fun _ => trivial, e⟩,
      fun g hg => let ⟨x, _, e⟩ := H₂ g hg; ⟨x, fun _ => trivial, e⟩⟩
  choose c₁ c₂ H₁ H₂ using hc
  let θ : Fin (8 * (L₀ + L₀)) → MulAut (SL n K) := fun i => slStd n K (t i) (σ i) (ε i)
  let cc : Fin 8 → Fin (L₀ + L₀) → SL n K := fun i => Fin.append
    (fun j => wAnti n K * c₁ i j * θ (P i (Fin.castAdd _ j)) (wAnti n K)⁻¹) (c₂ i)
  refine ⟨fun idx => cc (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2, ?_⟩
  intro g
  obtain ⟨a, b, ha, hb, rfl⟩ := sl_eq_prod n K g
  have hblk : ∀ i : Fin 8, CoverSet ((Uminus n K : Set (SL n K)) * (Uplus n K : Set (SL n K)))
      Set.univ (fun j => MulAut.conj (cc i j) * θ (P i j)) := by
    intro i
    have hm := (cover_Uminus (fun j => θ (P i (Fin.castAdd _ j))) (c₁ i) (H₁ i)).mul (H₂ i)
    have hfun : (fun j : Fin (L₀ + L₀) => MulAut.conj (cc i j) * θ (P i j)) = Fin.append
        (fun j => MulAut.conj (wAnti n K * c₁ i j * θ (P i (Fin.castAdd _ j)) (wAnti n K)⁻¹) *
          θ (P i (Fin.castAdd _ j)))
        (fun j => MulAut.conj (c₂ i j) * θ (P i (Fin.natAdd _ j))) := by
      funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [cc, Fin.append_left, Fin.append_right]
    rw [hfun]
    exact hm
  obtain ⟨x, -, e⟩ := CoverSet.blocks hblk (fun i => a i * b i)
    (fun i => ⟨a i, ha i, b i, hb i, rfl⟩)
  refine ⟨x, ?_⟩
  rw [e]
  simp only [Equiv.symm_apply_apply]
  have hP : ∀ i, P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 = i := fun i => by
    simp only [P]; exact finProdFinEquiv.apply_symm_apply i
  congr 1
  funext i
  simp only [θ, hP]

end NikolovSegal.Quasisimple.LargeField.A
