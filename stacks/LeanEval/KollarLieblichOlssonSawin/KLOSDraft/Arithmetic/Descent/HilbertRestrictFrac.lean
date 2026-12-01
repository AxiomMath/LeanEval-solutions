module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertRestrictRatFunc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertNAux2

set_option maxSynthPendingDepth 3

/-!
# Restriction of Hilbert sets from `k(x₁,…,x_n)` to `k`
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

variable (k : Type*) [Field k]

theorem exists_phi_alg (n : ℕ) :
    ∃ Φ : FracN k (n + 1) ≃+* RatFunc (FracN k n),
      ∀ c : k, Φ (algebraMap k (FracN k (n + 1)) c) =
        algebraMap (FracN k n) (RatFunc (FracN k n)) (algebraMap k (FracN k n) c) := by
  obtain ⟨Φ, hΦ⟩ := exists_phi k n
  refine ⟨Φ, fun c => ?_⟩
  have h1 : algebraMap k (FracN k (n + 1)) c =
      algebraMap (PolyN k (n + 1)) (FracN k (n + 1)) (MvPolynomial.C c) := by
    rw [IsScalarTower.algebraMap_apply k (PolyN k (n + 1)) (FracN k (n + 1)),
      MvPolynomial.algebraMap_eq]
  rw [h1, hΦ]
  simp [polyToRatFunc, MvPolynomial.finSuccEquiv_apply]
  congr 1

theorem exists_ringEquiv_zero :
    ∃ e : k ≃+* FracN k 0, ∀ c, e c = algebraMap k (FracN k 0) c := by
  have hF : IsField (MvPolynomial (Fin 0) k) :=
    (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toMulEquiv.isField (Field.toIsField k)
  refine ⟨RingEquiv.ofBijective (algebraMap k (FracN k 0)) ⟨(algebraMap k (FracN k 0)).injective, ?_⟩,
    fun c => rfl⟩
  intro z
  obtain ⟨a, rfl⟩ := (IsFractionRing.surjective_iff_isField (R := MvPolynomial (Fin 0) k)
    (K := FracN k 0)).mpr hF z
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) a
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply k (PolyN k 0) (FracN k 0), MvPolynomial.algebraMap_eq]

theorem IsHilbertSet.restrict_fracN [CharZero k] (n : ℕ) {H₁ : Set (FracN k n)}
    (h : IsHilbertSet H₁) : ∃ H : Set k, IsHilbertSet H ∧ algebraMap k (FracN k n) '' H ⊆ H₁ := by
  induction n with
  | zero =>
    obtain ⟨e, he⟩ := exists_ringEquiv_zero k
    refine ⟨e ⁻¹' H₁, h.preimage_ringEquiv e, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    rw [← he]; exact hc
  | succ n ih =>
    haveI : CharZero (FracN k n) :=
      charZero_of_injective_algebraMap (R := k) (algebraMap k (FracN k n)).injective
    haveI : CharZero (FracN k (n + 1)) :=
      charZero_of_injective_algebraMap (R := k) (algebraMap k (FracN k (n + 1))).injective
    obtain ⟨Φ, hΦ⟩ := exists_phi_alg k n
    have h1 : IsHilbertSet (Φ.symm ⁻¹' H₁) := h.preimage_ringEquiv Φ.symm
    obtain ⟨H₂, hH₂, hsub₂⟩ := IsHilbertSet.restrict_ratFunc (FracN k n) h1
    obtain ⟨H, hH, hsub⟩ := ih hH₂
    refine ⟨H, hH, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have : algebraMap (FracN k n) (RatFunc (FracN k n)) (algebraMap k (FracN k n) c) ∈
        Φ.symm ⁻¹' H₁ := hsub₂ ⟨_, hsub ⟨c, hc, rfl⟩, rfl⟩
    rw [Set.mem_preimage, ← hΦ, RingEquiv.symm_apply_apply] at this
    exact this

end KLOS.Descent

end
