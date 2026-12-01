module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSTypeA
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryDiagonalOuterOrder
public import CFSG.LieType.Universal.Unitary.Model

/-!
# Automorphisms of `SU_n` from those of `PSU_n` (node `lfU-descent`)

For a Gram matrix `C` of prime-field type, an automorphism of `gramSU h C` (perfect, with centre the
norm-one scalars) descends to `PSU`, where the corpus describes it as `conj A ∘ field φ`; it is the
same on `gramSU` because the central deviation is trivial.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open Matrix CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher

variable {p f : ℕ} {K : Type} [Field K] {n : ℕ} (h : UnitaryFieldData p f K)

theorem su_aut_form {C : GL (Fin n) K} (hC : IsPrimeFormGram C) (hn : 3 ≤ n)
    (hq : ¬(n = 3 ∧ p ^ f = 2))
    (hperf : commutator (gramSU h (C : Matrix (Fin n) (Fin n) K)) = ⊤)
    (hcen : Subgroup.center (gramSU h (C : Matrix (Fin n) (Fin n) K)) ≤
      normOneScalars h (gramSU h (C : Matrix (Fin n) (Fin n) K)) n)
    : ∀ (β : MulAut (gramSU h (C : Matrix (Fin n) (Fin n) K))),
    ∃ (A : primeFormUnitary h (C : Matrix (Fin n) (Fin n) K)) (φ : K ≃+* K),
      ∀ g : gramSU h (C : Matrix (Fin n) (Fin n) K),
        ((β g : gramSU h (C : Matrix (Fin n) (Fin n) K)) : GL (Fin n) K) =
          (A : GL (Fin n) K) * glAut φ (g : GL (Fin n) K) * (A : GL (Fin n) K)⁻¹ := by
  classical
  set G := gramSU h (C : Matrix (Fin n) (Fin n) K) with hG
  set Z := normOneScalars h G n with hZdef
  have hZ : Z = Subgroup.center G := le_antisymm (normOneScalars_le_center h G n) hcen
  intro β
  have hmap : Z.map β.toMonoidHom = Z := by
    rw [hZ]
    exact CFSG.LieType.Universal.Unitary.map_center_mulEquiv β
  let α : MulAut (primeFormP h (C : Matrix (Fin n) (Fin n) K)) := QuotientGroup.congr Z Z β hmap
  obtain ⟨-, -, -, -, h5, -⟩ := unitary_prime_form_full_semilinear_realization h hC hn hq
  obtain ⟨φ, ⟨A, hA⟩, -⟩ := h5 α
  let γ : G →* G := ((primeFormConjSU h (C : Matrix (Fin n) (Fin n) K) A).toMonoidHom).comp
    (primeFormFieldSU h hC φ).toMonoidHom
  have hγ : ∀ g : G, (γ g : GL (Fin n) K) = (A : GL (Fin n) K) * glAut φ (g : GL (Fin n) K) *
      (A : GL (Fin n) K)⁻¹ := fun g => rfl
  have hmk : ∀ g : G, (QuotientGroup.mk (β g) : primeFormP h (C : Matrix (Fin n) (Fin n) K)) =
      QuotientGroup.mk (γ g) := by
    intro g
    have e1 : (QuotientGroup.mk (β g) : primeFormP h (C : Matrix (Fin n) (Fin n) K)) =
        α (QuotientGroup.mk g) := (QuotientGroup.congr_mk Z Z β hmap g).symm
    rw [e1, hA]
    change _ = primeFormConjAut h _ A (primeFormFieldAut h hC φ (QuotientGroup.mk g))
    rw [primeFormFieldAut_mk, primeFormConjAut_mk]
    rfl
  have hdev : ∀ x : G, (γ x)⁻¹ * (β : G →* G) x ∈ Subgroup.center G := by
    intro x
    rw [← hZ]
    exact QuotientGroup.eq.mp (hmk x).symm
  have heq := central_dev_eq hperf (β : G →* G) γ hdev
  refine ⟨A, φ, fun g => ?_⟩
  exact (congrArg (fun x : G => (x : GL (Fin n) K)) (DFunLike.congr_fun heq g)).trans (hγ g)

end NikolovSegal.Quasisimple.LargeField.U
