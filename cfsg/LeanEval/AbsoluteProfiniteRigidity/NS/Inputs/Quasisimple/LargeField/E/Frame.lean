module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.CoverUtil
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Layers

/-!
# Node `lf-E-frame`: standard covers (pure group theory)

`StdCover S 𝒜 L`: for every `L` automorphisms from the class `𝒜` there are inner corrections
`conj (c l)` such that the set `S` is covered by `∏ [x l, conj (c l) γ l]` (`x l` anywhere in `G`).
Closed under conjugating `S` (corrections absorb it), products of sets (blocks), and gives
`AutCover` when `S = G`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.E

open NikolovSegal.Quasisimple.LargeField.A NikolovSegal.Quasisimple.LargeField

universe u
variable {G : Type u} [Group G]

/-- `S` is covered by `L` twisted commutators with any `L` automorphisms of the class `𝒜`
(after an inner correction chosen for the given automorphisms). -/
@[expose] def StdCover (S : Set G) (𝒜 : Set (MulAut G)) (L : ℕ) : Prop :=
  ∀ γ : Fin L → MulAut G, (∀ l, γ l ∈ 𝒜) → ∃ c : Fin L → G,
    CoverSet S Set.univ (fun l => MulAut.conj (c l) * γ l)

theorem StdCover.mono_set {S S' : Set G} {𝒜 : Set (MulAut G)} {L : ℕ} (h : StdCover S 𝒜 L)
    (hS : S' ⊆ S) : StdCover S' 𝒜 L := by
  intro γ hγ
  obtain ⟨c, hc⟩ := h γ hγ
  exact ⟨c, hc.mono hS subset_rfl⟩

theorem StdCover.mono_len {S : Set G} {𝒜 : Set (MulAut G)} {L : ℕ} (h : StdCover S 𝒜 L)
    {L' : ℕ} (hL : L ≤ L') : StdCover S 𝒜 L' := by
  intro γ hγ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  obtain ⟨c, hc⟩ := h (fun l => γ (Fin.castAdd d l)) (fun l => hγ _)
  refine ⟨Fin.append c (fun _ => 1), ?_⟩
  have := hc.pad (Set.mem_univ (1 : G)) (fun j : Fin d => MulAut.conj (1 : G) * γ (Fin.natAdd L j))
  have e : (fun i : Fin (L + d) => MulAut.conj (Fin.append c (fun _ => (1 : G)) i) * γ i) =
      Fin.append (fun l => MulAut.conj (c l) * γ (Fin.castAdd d l))
        (fun j : Fin d => MulAut.conj (1 : G) * γ (Fin.natAdd L j)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [e]
  exact this.mono subset_rfl subset_rfl

theorem StdCover.conj {S : Set G} {𝒜 : Set (MulAut G)} {L : ℕ} (h : StdCover S 𝒜 L) (w : G) :
    StdCover (MulAut.conj w '' S) 𝒜 L := by
  intro γ hγ
  obtain ⟨c, hc⟩ := h γ hγ
  refine ⟨fun l => w * c l * γ l w⁻¹, ?_⟩
  have h1 := (hc.conj w).mono subset_rfl (Set.subset_univ _)
  have e : (fun l => MulAut.conj (w * c l * γ l w⁻¹) * γ l) =
      fun i => MulAut.conj w * (MulAut.conj (c i) * γ i) * (MulAut.conj w)⁻¹ := by
    funext l
    ext x
    simp [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, mul_assoc]
  rw [e]
  exact h1

theorem StdCover.prod {𝒜 : Set (MulAut G)} {N L : ℕ} (T : Fin N → Set G)
    (h : ∀ j, StdCover (T j) 𝒜 L) :
    StdCover {s | ∃ t : Fin N → G, (∀ j, t j ∈ T j) ∧ s = prodFin t} 𝒜 (N * L) := by
  intro γ hγ
  choose c hc using fun k : Fin N => h k (fun l => γ (finProdFinEquiv (k, l)))
    (fun l => hγ _)
  refine ⟨fun i => c (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨x, hx, e⟩ := CoverSet.blocks (S := T) (X := Set.univ)
    (β := fun k l => MulAut.conj (c k l) * γ (finProdFinEquiv (k, l))) hc t ht
  refine ⟨x, hx, ?_⟩
  rw [e]
  congr 1
  funext i
  simp only [Prod.mk.eta, Equiv.apply_symm_apply]

theorem autCover_of_stdCover {𝒜 : Set (MulAut G)} (h𝒜 : ∀ β : MulAut G, ∃ g : G, ∃ γ ∈ 𝒜,
    β = MulAut.conj g * γ) {M : ℕ} (h : StdCover (Set.univ : Set G) 𝒜 M) : AutCover G M := by
  refine autCover_of_standard 𝒜 h𝒜 M fun γ hγ => ?_
  obtain ⟨c, hc⟩ := h γ hγ
  exact ⟨c, fun g => by
    obtain ⟨x, -, e⟩ := hc g (Set.mem_univ g)
    exact ⟨x, e⟩⟩

end NikolovSegal.Quasisimple.LargeField.E
