module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Data
public import LeanEval.Ore.Sporadic.MLoc.C5B.Main

/-!
# Non-degeneracy of the commutator form `OmegaL` modulo 5
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B.Inst

open CFSG.LeanEval.Ore.M.C5B

/-- the exponent function `ω i j` -/
@[expose] def omegaF : Fin 6 → Fin 6 → ℕ := fun i j => (OmegaL.getD i []).getD j 0

/-- The symplectic form `omegaF` is nondegenerate: `Pp v` central forces `v ≡ 0` mod 5. -/
theorem omega_nondeg {G : Type*} [Group G] (D : HeisData G) (hD : D.ω = omegaF) :
    ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w := by
  intro v w hv hw h
  obtain ⟨hvl, hvx⟩ := hv
  obtain ⟨hwl, hwx⟩ := hw
  match v, hvl with
  | [a0, a1, a2, a3, a4, a5], _ =>
    match w, hwl with
    | [b0, b1, b2, b3, b4, b5], _ =>
      have h0 := hvx a0 (by simp)
      have h1 := hvx a1 (by simp)
      have h2 := hvx a2 (by simp)
      have h3 := hvx a3 (by simp)
      have h4 := hvx a4 (by simp)
      have h5 := hvx a5 (by simp)
      have g0 := hwx b0 (by simp)
      have g1 := hwx b1 (by simp)
      have g2 := hwx b2 (by simp)
      have g3 := hwx b3 (by simp)
      have g4 := hwx b4 (by simp)
      have g5 := hwx b5 (by simp)
      have e0 := h 0
      have e1 := h 1
      have e2 := h 2
      have e3 := h 3
      have e4 := h 4
      have e5 := h 5
      simp only [HeisData.phi, hD, omegaF, OmegaL, Fin.sum_univ_six, vec] at e0 e1 e2 e3 e4 e5
      simp at e0 e1 e2 e3 e4 e5
      have : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 := by omega
      obtain ⟨c0, c1, c2, c3, c4, c5⟩ := this
      subst c0 c1 c2 c3 c4 c5; rfl

end CFSG.LeanEval.Ore.M.C5B.Inst
