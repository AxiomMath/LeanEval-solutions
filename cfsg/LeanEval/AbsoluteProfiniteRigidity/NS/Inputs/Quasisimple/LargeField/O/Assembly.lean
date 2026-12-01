module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Core
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SmallLevi
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Bruhat

/-!
# Assembly of the orthogonal core (node `om_lf_assembly`)

`OCov S X L`: for every list of `L` standard similarities (preserving `OG`) there are corrections
`c i ∈ Ω` such that every element of `S` is a product of `L` twisted commutators with entries in `X`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Covering predicate. -/
@[expose] def OCov (m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (K : Type) [Field K]
    (M₀ : Matrix κ κ K) (S X : Set (GL (OI m κ) K)) (L : ℕ) : Prop :=
  ∀ (σ : Fin L → (K ≃+* K)) (δ ν : Fin L → Kˣ) (H : Fin L → GL κ K),
    (∀ i, ∀ x ∈ OG m M₀, omAut (stdLev 1 1 (δ i) (ν i) (H i)) (σ i) x ∈ OG m M₀) →
    ∃ c : Fin L → GL (OI m κ) K, (∀ i, c i ∈ OmG m M₀) ∧
      CoverSet S X (fun i => MulAut.conj (c i) * omAut (stdLev 1 1 (δ i) (ν i) (H i)) (σ i))

theorem OCov.mono {M₀ : Matrix κ κ K} {S X : Set (GL (OI m κ) K)} {L B : ℕ}
    (h : OCov m κ K M₀ S X L) (hX : (1 : GL (OI m κ) K) ∈ X) (hLB : L ≤ B) :
    OCov m κ K M₀ S X B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLB
  intro σ δ ν H hsim
  obtain ⟨c, hcΩ, hc⟩ := h (fun i => σ (Fin.castAdd d i)) (fun i => δ (Fin.castAdd d i))
    (fun i => ν (Fin.castAdd d i)) (fun i => H (Fin.castAdd d i)) (fun i => hsim _)
  refine ⟨Fin.append c (fun _ => 1), fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hcΩ j
    · simpa using one_mem _
  · have hp := hc.pad hX (fun j : Fin d => MulAut.conj (1 : GL (OI m κ) K) *
      omAut (stdLev 1 1 (δ (Fin.natAdd L j)) (ν (Fin.natAdd L j)) (H (Fin.natAdd L j))) (σ (Fin.natAdd L j)))
    have hfun : (fun i : Fin (L + d) => MulAut.conj (Fin.append c (fun _ => (1 : GL (OI m κ) K)) i) *
        omAut (stdLev 1 1 (δ i) (ν i) (H i)) (σ i)) = Fin.append
        (fun i => MulAut.conj (c i) * omAut (stdLev 1 1 (δ (Fin.castAdd d i)) (ν (Fin.castAdd d i))
          (H (Fin.castAdd d i))) (σ (Fin.castAdd d i)))
        (fun j : Fin d => MulAut.conj (1 : GL (OI m κ) K) *
          omAut (stdLev 1 1 (δ (Fin.natAdd L j)) (ν (Fin.natAdd L j)) (H (Fin.natAdd L j)))
            (σ (Fin.natAdd L j))) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    rw [hfun]
    exact hp

theorem OCov.mono_set {M₀ : Matrix κ κ K} {S S' X X' : Set (GL (OI m κ) K)} {L : ℕ}
    (h : OCov m κ K M₀ S X L) (hS : S' ⊆ S) (hX : X ⊆ X') : OCov m κ K M₀ S' X' L := by
  intro σ δ ν H hsim
  obtain ⟨c, hc, hcov⟩ := h σ δ ν H hsim
  exact ⟨c, hc, hcov.mono hS hX⟩

theorem OCov.blocks {M₀ : Matrix κ κ K} {N B : ℕ} {S : Fin N → Set (GL (OI m κ) K)}
    {X : Set (GL (OI m κ) K)} (hS : ∀ k, OCov m κ K M₀ (S k) X B) :
    OCov m κ K M₀ {g | ∃ s : Fin N → GL (OI m κ) K, (∀ k, s k ∈ S k) ∧ g = prodFin s} X (N * B) := by
  intro σ δ ν H hsim
  obtain ⟨P, hPdef⟩ : ∃ P : Fin N → Fin B → Fin (N * B), P = fun k j => finProdFinEquiv (k, j) :=
    ⟨_, rfl⟩
  have hP : ∀ i, P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 = i := fun i => by
    subst hPdef; exact finProdFinEquiv.apply_symm_apply i
  choose c hcΩ hc using fun k => hS k (fun j => σ (P k j)) (fun j => δ (P k j))
    (fun j => ν (P k j)) (fun j => H (P k j)) (fun j => hsim _)
  refine ⟨fun idx => c (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2,
    fun idx => hcΩ _ _, ?_⟩
  rintro g ⟨s, hs, rfl⟩
  have hb := CoverSet.blocks (fun k => hc k) s hs
  obtain ⟨x, hx, hx'⟩ := hb
  refine ⟨x, hx, ?_⟩
  rw [hx']
  have hterm : ∀ i, (fun i : Fin (N * B) => twComm (MulAut.conj (c (finProdFinEquiv.symm i).1
      (finProdFinEquiv.symm i).2) * omAut (stdLev 1 1 (δ (P (finProdFinEquiv.symm i).1
        (finProdFinEquiv.symm i).2)) (ν (P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))
        (H (P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)))
        (σ (P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))) (x i)) i =
      twComm (MulAut.conj (c (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) *
        omAut (stdLev 1 1 (δ i) (ν i) (H i)) (σ i)) (x i) := by
    intro i
    simp only [hP]
  exact congrArg prodFin (funext hterm)

end NikolovSegal.Quasisimple.LargeField.O
