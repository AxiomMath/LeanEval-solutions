module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Pulling back a generic set along a surjective linear restriction map

If `φ : Γ(M, ⊤) → Γ(N, ⊤)` is a surjective `k`-linear map of finite-dimensional spaces and `G'` is
generic in `Γ(N, ⊤)` then `φ⁻¹ G'` is generic in `Γ(M, ⊤)` (compose the nonzero polynomial with the
linear substitution; it stays nonzero because `φ` is onto and `k` is infinite).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

theorem isGeneric_preimage {X Zs : Scheme.{u}} {k : Type u} [Field k] [Infinite k]
    (f : X ⟶ Spec (.of k)) (g : Zs ⟶ Spec (.of k)) (M : X.Modules) (N : Zs.Modules)
    (hfd : letI := kModule f M; FiniteDimensional k Γ(M, ⊤))
    (φ : Γ(M, ⊤) →+ Γ(N, ⊤))
    (hφ : ∀ (u : k) (s : Γ(M, ⊤)), φ (algebraMapΓ f u • s) = algebraMapΓ g u • φ s)
    (hsurj : Function.Surjective φ) (G' : Set (∀ _ : Fin 1, Γ(N, ⊤)))
    (hG : IsGeneric g (fun _ : Fin 1 => N) G') :
    IsGeneric f (fun _ : Fin 1 => M) {t | (fun _ => φ (t 0)) ∈ G'} := by
  classical
  letI := kModule f M
  letI := kModule g N
  obtain ⟨n', b', P, hP, hPG⟩ := hG
  haveI := hfd
  let φl : Γ(M, ⊤) →ₗ[k] Γ(N, ⊤) :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := fun u s => hφ u s }
  let bM := Module.finBasis k Γ(M, ⊤)
  let d := Module.finrank k Γ(M, ⊤)
  let gj : (Σ i : Fin 1, Fin (n' i)) → MvPolynomial (Fin d) k := fun j =>
    ∑ l : Fin d, MvPolynomial.C ((b' j.1).repr (φl (bM l)) j.2) * MvPolynomial.X l
  let Q : MvPolynomial (Fin d) k := MvPolynomial.bind₁ gj P
  have key : ∀ (t : Γ(M, ⊤)) (j : Σ i : Fin 1, Fin (n' i)),
      (b' j.1).repr (φl t) j.2 = ∑ l : Fin d, (b' j.1).repr (φl (bM l)) j.2 * bM.repr t l := by
    intro t j
    conv_lhs => rw [← bM.sum_repr t]
    rw [map_sum, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have hQ : ∀ t : Γ(M, ⊤),
      MvPolynomial.eval (fun l => bM.repr t l) Q =
        MvPolynomial.eval (fun j : Σ i : Fin 1, Fin (n' i) => (b' j.1).repr (φl t) j.2) P := by
    intro t
    simp only [Q]
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁]
    simp only [MvPolynomial.aeval_eq_eval]
    refine congrArg (fun z => MvPolynomial.eval z P) (funext fun j => ?_)
    simp [gj, key t j]
  -- a point where `P` does not vanish
  obtain ⟨y, hy⟩ : ∃ y : (Σ i : Fin 1, Fin (n' i)) → k, MvPolynomial.eval y P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun y => by simpa using h y)
  let w : Γ(N, ⊤) := ∑ l : Fin (n' 0), y ⟨0, l⟩ • b' 0 l
  have hw : ∀ j : Σ i : Fin 1, Fin (n' i), (b' j.1).repr w j.2 = y j := by
    rintro ⟨i, l⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [w, Finsupp.finset_sum_apply, Finsupp.single_apply]
  obtain ⟨v, hv⟩ := hsurj w
  have hvQ : MvPolynomial.eval (fun l => bM.repr v l) Q ≠ 0 := by
    rw [hQ]
    have : (fun j : Σ i : Fin 1, Fin (n' i) => (b' j.1).repr (φl v) j.2) = y := by
      funext j
      have : φl v = w := hv
      rw [this]; exact hw j
    rw [this]; exact hy
  have hQ0 : Q ≠ 0 := fun h => hvQ (by simp [h])
  let emb : Fin d → (Σ _ : Fin 1, Fin d) := fun l => ⟨0, l⟩
  have hemb : Function.Injective emb := fun a b hab => by simpa [emb] using hab
  refine ⟨fun _ => d, fun _ => bM, MvPolynomial.rename emb Q, ?_, ?_⟩
  · intro h
    exact hQ0 (MvPolynomial.rename_injective emb hemb (h.trans (map_zero _).symm))
  · intro t ht
    apply hPG
    rw [MvPolynomial.eval_rename] at ht
    exact (hQ (t 0)) ▸ ht

end KLOS.Lsim.Dense

end
