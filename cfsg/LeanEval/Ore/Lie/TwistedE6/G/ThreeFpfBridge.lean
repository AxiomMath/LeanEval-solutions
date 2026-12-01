module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfMat
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfPhi
public import CFSG.LieType.Steinberg.TwistedE6.Local
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Bridge from `F₄`-matrices to endomorphisms of `V₂₇` (T3-F)

`Psi E : Mat →+* End k (Fin 27 →₀ k)`; the root operators of the twisted `E₆` module are `Psi` of the
signed patterns `emat j`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.Blueprint.Chevalley

variable {k : Type} [Field k] (E : Emb k)

theorem Emb.three (E : Emb k) : (3 : k) = 0 := by
  have h : E.phi (1 + 1 + 1) = E.phi 0 := congrArg E.phi (by decide)
  rw [map_add, map_add, map_one, map_zero] at h
  rw [show (3 : k) = 1 + 1 + 1 by norm_num]; exact h

/-- matrices over `F₉` act on `V₂₇ = k^27` -/
@[expose] def Psi : Mat →+* Module.End k (Fin e6Data.d →₀ k) :=
  ((Matrix.toLinAlgEquiv (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _)).toRingEquiv :
    Matrix (Fin e6Data.d) (Fin e6Data.d) k →+* _).comp E.phi.mapMatrix

theorem e6_len : (Tag.rootCertificate .E6).roots.length = 72 := by decide +kernel

theorem Psi_single (M : Mat) (a : Fin e6Data.d) :
    Psi E M (Finsupp.single a 1) = ∑ b, E.phi (M b a) • Finsupp.single b (1 : k) := by
  have h := Matrix.toLin_self (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _)
    (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _) (E.phi.mapMatrix M) a
  have e : Psi E M = Matrix.toLin (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _)
    (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _) (E.phi.mapMatrix M) := rfl
  have hb : ∀ i, (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _) i =
      Finsupp.single i 1 := fun i => by simp
  rw [e, ← hb a, h]
  simp [hb, RingHom.mapMatrix_apply]

theorem phi_esg (j a : ℕ) : E.phi (esg j a) = (-1 : k) ^ dig (e6Data.op j) a := by
  unfold esg
  split_ifs with h
  · rw [Odd.neg_one_pow (α := k) (Nat.odd_iff.2 h), map_neg, map_one]
  · rw [Even.neg_one_pow (α := k) (Nat.even_iff.2 (by omega : dig (e6Data.op j) a % 2 = 0)), map_one]

theorem rootOp_eq {j : ℕ} (hj : j < 72) :
    e6Data.rootOp k ((Tag.rootCertificate .E6).root j) = Psi E (emat j) := by
  rw [MinData.rootOp_root (by rw [e6_len]; exact hj)]
  refine ext_single fun a => ?_
  rw [MinData.E, toEnd_single, Psi_single]
  unfold digVec
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨_, h.2⟩ : Fin e6Data.d)]
    · simp [emat, h.1, phi_esg E]
    · intro b _ hb
      have : ¬ (2 ≤ dig (e6Data.op j) a ∧ dig (e6Data.op j) a / 2 - 1 = (b : ℕ)) := fun hh =>
        hb (Fin.ext hh.2.symm)
      simp [emat, this]
    · simp
  · refine (Finset.sum_eq_zero fun b _ => ?_).symm
    have : ¬ (2 ≤ dig (e6Data.op j) a ∧ dig (e6Data.op j) a / 2 - 1 = (b : ℕ)) := fun hh =>
      h ⟨hh.1, hh.2 ▸ b.2⟩
    simp [emat, this]

end CFSG.LeanEval.Ore.ThreeFpf
