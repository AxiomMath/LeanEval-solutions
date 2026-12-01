module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.CoverP
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.CoverL
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Dec
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Std

/-!
# Node `lf-C6`: `sp_core`, `sp_autCover`, `psp_autCover`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.C

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag

/-- `S` is covered by `L` standard-automorphism slots (with free inner corrections). -/
@[expose] def SpCov (n : ℕ) (K : Type) [Field K] (S : Set (StatedSp n K)) (L : ℕ) : Prop :=
  ∀ (μ : Fin L → Kˣ) (σ : Fin L → (K ≃+* K)), ∃ c : Fin L → StatedSp n K,
    CoverSet S Set.univ (fun i => MulAut.conj (c i) * spStd n K (μ i) (σ i))

theorem SpCov.mono {n : ℕ} {K : Type} [Field K] {S : Set (StatedSp n K)} {L B : ℕ}
    (h : SpCov n K S L) (hLB : L ≤ B) : SpCov n K S B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLB
  intro μ σ
  obtain ⟨c, hc⟩ := h (fun i => μ (Fin.castAdd d i)) (fun i => σ (Fin.castAdd d i))
  refine ⟨Fin.append c (fun _ => 1), ?_⟩
  have := hc.pad (Set.mem_univ 1) (fun j : Fin d =>
    MulAut.conj ((1 : StatedSp n K)) * spStd n K (μ (Fin.natAdd L j)) (σ (Fin.natAdd L j)))
  have hfun : (fun i : Fin (L + d) => MulAut.conj (Fin.append c (fun _ => (1 : StatedSp n K)) i) *
      spStd n K (μ i) (σ i)) = Fin.append
      (fun i => MulAut.conj (c i) * spStd n K (μ (Fin.castAdd d i)) (σ (Fin.castAdd d i)))
      (fun j : Fin d => MulAut.conj ((1 : StatedSp n K)) *
        spStd n K (μ (Fin.natAdd L j)) (σ (Fin.natAdd L j))) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [hfun]
  exact this

theorem sp_prod_nine {G : Type*} [Group G] (l p1 m1 p2 m2 p3 p4 m3 p5 : G) :
    prodFin ![l, p1, m1, p2, m2, p3, p4, m3, p5] = l * (p1 * m1 * p2 * m2 * p3) * p4 * m3 * p5 := by
  simp only [prodFin, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
  simp [mul_assoc]

theorem sp_core_aux {n : ℕ} {K : Type} [Field K] (hn : 0 < n) {B : ℕ}
    (hL' : SpCov n K (Set.range (leviSL n K)) B) (hP' : SpCov n K (Pset n K) B)
    (hPm' : SpCov n K (Pmset n K) B) (μ : Fin (9 * B) → Kˣ) (σ : Fin (9 * B) → (K ≃+* K)) :
    ∃ c : Fin (9 * B) → StatedSp n K,
      ∀ g : StatedSp n K, ∃ x : Fin (9 * B) → StatedSp n K,
        g = prodFin fun i => twComm (MulAut.conj (c i) * spStd n K (μ i) (σ i)) (x i) := by
  let S : Fin 9 → Set (StatedSp n K) := ![Set.range (leviSL n K), Pset n K, Pmset n K, Pset n K,
    Pmset n K, Pset n K, Pset n K, Pmset n K, Pset n K]
  have hS : ∀ k, SpCov n K (S k) B := by
    intro k
    fin_cases k
    · exact hL'
    all_goals first | exact hP' | exact hPm'
  let P : Fin 9 → Fin B → Fin (9 * B) := fun k j => finProdFinEquiv (k, j)
  choose c hc using fun k => hS k (fun j => μ (P k j)) (fun j => σ (P k j))
  refine ⟨fun idx => c (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2, ?_⟩
  intro g
  have hg := sp_dec hn g
  simp only [Set.mem_mul] at hg
  obtain ⟨_, ⟨_, ⟨_, ⟨l, hl, _, ⟨_, ⟨_, ⟨_, ⟨p1, hp1, m1, hm1, rfl⟩, p2, hp2, rfl⟩, m2, hm2, rfl⟩,
    p3, hp3, rfl⟩, rfl⟩, p4, hp4, rfl⟩, m3, hm3, rfl⟩, p5, hp5, rfl⟩ := hg
  let s : Fin 9 → StatedSp n K := ![l, p1, m1, p2, m2, p3, p4, m3, p5]
  have hs : ∀ k, s k ∈ S k := by
    intro k; fin_cases k <;> assumption
  obtain ⟨x, -, hx⟩ := CoverSet.blocks (fun k => hc k) s hs
  refine ⟨x, ?_⟩
  have hsp : prodFin s = l * (p1 * m1 * p2 * m2 * p3) * p4 * m3 * p5 :=
    sp_prod_nine l p1 m1 p2 m2 p3 p4 m3 p5
  rw [← hsp, hx]
  simp only [Equiv.symm_apply_apply]
  have hP : ∀ i, P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 = i := fun i => by
    simp only [P]; exact finProdFinEquiv.apply_symm_apply i
  congr 1
  funext i
  simp only [hP]

theorem sp_core : ∃ K₀ M : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (μ : Fin M → Kˣ) (σ : Fin M → (K ≃+* K)), ∃ c : Fin M → StatedSp n K,
      ∀ g : StatedSp n K, ∃ x : Fin M → StatedSp n K,
        g = prodFin fun i => twComm (MulAut.conj (c i) * spStd n K (μ i) (σ i)) (x i) := by
  obtain ⟨K₁, Lp, hP⟩ := sp_coverP
  obtain ⟨K₂, Lm, hPm⟩ := sp_coverPm
  obtain ⟨K₃, Ll, hL⟩ := sp_coverL
  refine ⟨max K₁ (max K₂ K₃), 9 * (Ll + Lp + Lm), fun n hn K _ _ hK μ σ => ?_⟩
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK2 : K₂ < Nat.card K := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hK3 : K₃ < Nat.card K := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  exact sp_core_aux (by omega)
    ((show SpCov n K (Set.range (leviSL n K)) Ll from fun μ σ => hL n hn K hK3 μ σ).mono
      (by omega))
    ((show SpCov n K (Pset n K) Lp from fun μ σ => hP n K hK1 μ σ).mono (by omega))
    ((show SpCov n K (Pmset n K) Lm from fun μ σ => hPm n K hK2 μ σ).mono (by omega)) μ σ

theorem sp_autCover : ∃ K₀ M : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → AutCover (StatedSp n K) M := by
  obtain ⟨K₀, M, h⟩ := sp_core
  refine ⟨max K₀ 4, M, fun n hn K _ _ hK => ?_⟩
  have hK0 : K₀ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK4 : 4 ≤ Nat.card K := (le_max_right _ _).trans hK.le
  refine autCover_of_standard {γ : MulAut (StatedSp n K) | ∃ (μ : Kˣ) (σ : K ≃+* K), γ = spStd n K μ σ}
    (fun β => ?_) M (fun γ hγ => ?_)
  · obtain ⟨g, μ, σ, e⟩ := sp_std_form hn hK4 β
    exact ⟨g, _, ⟨μ, σ, rfl⟩, e⟩
  · choose μ σ he using hγ
    obtain ⟨c, hc⟩ := h n hn K hK0 μ σ
    refine ⟨c, fun g => ?_⟩
    obtain ⟨x, hx⟩ := hc g
    refine ⟨x, ?_⟩
    rw [hx]
    simp only [he]

theorem psp_autCover : ∃ K₀ M : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → AutCover (StatedProj (StatedSp n K)) M := by
  obtain ⟨K₀, M, h⟩ := sp_core
  refine ⟨K₀, M, fun n hn K _ _ hK => ?_⟩
  refine autCover_of_standard {γ : MulAut (StatedProj (StatedSp n K)) |
      ∃ (μ : Kˣ) (σ : K ≃+* K), γ = conjAut n K (dMu n K μ) * fieldAut n K σ}
    (fun β => ?_) M (fun γ hγ => ?_)
  · obtain ⟨g, μ, σ, e⟩ := sp_psp_std_form hn β
    exact ⟨g, _, ⟨μ, σ, rfl⟩, e⟩
  · choose μ σ he using hγ
    obtain ⟨c, hc⟩ := h n hn K hK μ σ
    refine ⟨fun i => proj n K (c i), fun g => ?_⟩
    obtain ⟨g, rfl⟩ := proj_surjective g
    obtain ⟨x, hx⟩ := hc g
    refine ⟨fun i => proj n K (x i), ?_⟩
    rw [hx]
    simp only [prodFin, map_list_prod, List.map_ofFn]
    congr 1
    congr 1
    funext i
    have hi : MulAut.conj (proj n K (c i)) * γ i =
        spDescent n K (MulAut.conj (c i) * spStd n K (μ i) (σ i)) := by
      rw [map_mul, spDescent_conj, spDescent_spStd, he i]
    have key : ∀ (β : MulAut (StatedSp n K)) (y : StatedSp n K),
        twComm (spDescent n K β) (proj n K y) = proj n K (twComm β y) := fun β y => by
      simp only [twComm, map_mul, map_inv, spDescent_proj]
    simp only [Function.comp]
    rw [hi, key]

end NikolovSegal.Quasisimple.LargeField.C
