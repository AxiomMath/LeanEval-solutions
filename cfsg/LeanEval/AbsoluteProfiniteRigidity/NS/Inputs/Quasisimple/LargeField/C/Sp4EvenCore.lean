module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Sp4Even

/-!
# `Sp_4(2^f)`: `sp4e_core`, `sp4_autCover_even`, `psp4_autCover_even`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.C

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open CFSG.QuasithinUnique.Lin2.Five (tauEquiv tauAut)

theorem sp4e_core : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K] [CharP K 2], K₀ < Nat.card K →
    ∀ (σ : Fin M → (K ≃+* K)) (ε : Fin M → ℕ), (∀ i, ε i ≤ 1) → ∃ c : Fin M → StatedSp 2 K,
      ∀ g : StatedSp 2 K, ∃ x : Fin M → StatedSp 2 K,
        g = prodFin fun i => twComm (MulAut.conj (c i) * stdE (σ i) (ε i)) (x i) := by
  obtain ⟨K₀, M', h⟩ := sp4_core
  refine ⟨K₀, M' * 2, fun K _ _ _ hK σ ε hε => ?_⟩
  choose σ' hσ' using fun k : Fin M' => pair_exists (σ (finProdFinEquiv (k, 0)))
    (σ (finProdFinEquiv (k, 1))) (ε (finProdFinEquiv (k, 0))) (ε (finProdFinEquiv (k, 1))) (hε _) (hε _)
  obtain ⟨c', hc'⟩ := h K hK (fun _ => 1) σ'
  choose ca cb hcab using fun k => hσ' k (c' k)
  refine ⟨fun idx => if (finProdFinEquiv.symm idx).2 = 0 then ca (finProdFinEquiv.symm idx).1
    else cb (finProdFinEquiv.symm idx).1, fun g => ?_⟩
  obtain ⟨x', hx'⟩ := hc' g
  choose xa xb hxab using fun k => hcab k (x' k)
  refine ⟨fun idx => if (finProdFinEquiv.symm idx).2 = 0 then xa (finProdFinEquiv.symm idx).1
    else xb (finProdFinEquiv.symm idx).1, ?_⟩
  rw [A.prodFin_blocks]
  conv_lhs => rw [hx']
  congr 1
  funext k
  rw [← hxab k]
  simp [prodFin, List.ofFn_succ]

theorem sp4_autCover_even : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K] [CharP K 2],
    K₀ < Nat.card K → AutCover (StatedSp 2 K) M := by
  obtain ⟨K₀, M, h⟩ := sp4e_core
  refine ⟨max K₀ 4, M, fun K _ _ _ hK => ?_⟩
  have hK0 : K₀ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK4 : 4 ≤ Nat.card K := (le_max_right _ _).trans hK.le
  refine autCover_of_standard {γ : MulAut (StatedSp 2 K) | ∃ (σ : K ≃+* K) (ε : ℕ), ε ≤ 1 ∧
      γ = stdE σ ε} (fun β => ?_) M (fun γ hγ => ?_)
  · obtain ⟨g, σ, ε, hε, e⟩ := sp4e_std_form hK4 β
    exact ⟨g, _, ⟨σ, ε, hε, rfl⟩, e⟩
  · choose σ ε hε he using hγ
    obtain ⟨c, hc⟩ := h K hK0 σ ε hε
    refine ⟨c, fun g => ?_⟩
    obtain ⟨x, hx⟩ := hc g
    refine ⟨x, ?_⟩
    rw [hx]
    simp only [he]

theorem psp4_autCover_even : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K] [CharP K 2],
    K₀ < Nat.card K → AutCover (StatedProj (StatedSp 2 K)) M := by
  obtain ⟨K₀, M, h⟩ := sp4e_core
  refine ⟨K₀, M, fun K _ _ _ hK => ?_⟩
  refine autCover_of_standard {γ : MulAut (StatedProj (StatedSp 2 K)) |
      ∃ (σ : K ≃+* K) (ε : ℕ), ε ≤ 1 ∧ γ = fieldAut 2 K σ * tauAut ^ ε}
    (fun β => ?_) M (fun γ hγ => ?_)
  · obtain ⟨g, σ, ε, hε, e⟩ := psp4e_std_form β
    exact ⟨g, _, ⟨σ, ε, hε, rfl⟩, e⟩
  · choose σ ε hε he using hγ
    obtain ⟨c, hc⟩ := h K hK σ ε hε
    refine ⟨fun i => proj 2 K (c i), fun g => ?_⟩
    obtain ⟨g, rfl⟩ := proj_surjective g
    obtain ⟨x, hx⟩ := hc g
    refine ⟨fun i => proj 2 K (x i), ?_⟩
    rw [hx]
    simp only [prodFin, map_list_prod, List.map_ofFn]
    congr 1
    congr 1
    funext i
    have hi : MulAut.conj (proj 2 K (c i)) * γ i =
        spDescent 2 K (MulAut.conj (c i) * stdE (σ i) (ε i)) := by
      rw [map_mul, spDescent_conj, spDescent_stdE, he i]
    have key : ∀ (β : MulAut (StatedSp 2 K)) (y : StatedSp 2 K),
        twComm (spDescent 2 K β) (proj 2 K y) = proj 2 K (twComm β y) := fun β y => by
      simp only [twComm, map_mul, map_inv, spDescent_proj]
    simp only [Function.comp]
    rw [hi, key]

end NikolovSegal.Quasisimple.LargeField.C
