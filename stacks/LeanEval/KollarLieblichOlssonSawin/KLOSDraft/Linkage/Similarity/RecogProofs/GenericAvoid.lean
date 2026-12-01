module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs

set_option maxSynthPendingDepth 3

/-!
# The general section does not vanish at a given point (helpers for `Recog.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- The sections of `M` vanishing at `x`, as a `k`-subspace. -/
def zeroAt (f : X ⟶ Spec (.of k)) (M : X.Modules) (x : X) :
    @Submodule k Γ(M, ⊤) _ _ (kModule f M) :=
  letI := kModule f M
  { carrier := {s | x ∈ zeroSetOf M s}
    add_mem' := by
      intro a b ha hb hx
      exact (Stacks.Ample.nonvanishingLocus_add_subset M a b hx).elim ha hb
    zero_mem' := by
      intro hx
      have hx' : x ∈ Stacks.Ample.nonvanishingLocus M (0 : Γ(M, ⊤)) := hx
      simp at hx'
    smul_mem' := by
      intro c a ha hx
      apply ha
      exact Stacks.Ample.nonvanishingLocus_smul_subset M (algebraMapΓ f c) a hx }

/-- A set of sections avoiding a point is generic as soon as one section does not vanish there. -/
theorem isGeneric_notMem_zeroSetOf (M : X.Modules)
    (hfd : letI := kModule f M; FiniteDimensional k Γ(M, ⊤)) (x : X)
    (hx : ∃ s : Γ(M, ⊤), x ∈ Stacks.Ample.nonvanishingLocus M s) :
    IsGeneric f (fun _ : Fin 1 => M) {s | x ∉ zeroSetOf M (s 0)} := by
  classical
  letI := kModule f M
  obtain ⟨s₀, hs₀⟩ := hx
  have hs₀N : s₀ ∉ zeroAt f M x := fun h => h hs₀
  obtain ⟨φ, hφs, hφN⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hs₀N inferInstance
  let b := Module.finBasis k Γ(M, ⊤)
  refine ⟨fun _ => Module.finrank k Γ(M, ⊤), fun _ => b,
    ∑ j, MvPolynomial.C (φ (b j)) * MvPolynomial.X ⟨0, j⟩, ?_, fun s hs => ?_⟩
  · intro h0
    apply hφs
    have hb : ∀ j, φ (b j) = 0 := by
      intro j
      have := congrArg (MvPolynomial.eval (Pi.single (⟨0, j⟩ : Σ _ : Fin 1, Fin (Module.finrank k Γ(M, ⊤))) (1 : k))) h0
      simpa [MvPolynomial.eval_X, Pi.single_apply, Sigma.ext_iff] using this
    have : φ = 0 := b.ext fun j => by simp [hb j]
    simp [this]
  · have hev : MvPolynomial.eval (fun ij : Σ _ : Fin 1, Fin (Module.finrank k Γ(M, ⊤)) =>
        b.repr (s ij.1) ij.2) (∑ j, MvPolynomial.C (φ (b j)) * MvPolynomial.X ⟨0, j⟩) = φ (s 0) := by
      have := congrArg φ (b.sum_repr (s 0))
      simp only [map_sum, map_smul, smul_eq_mul] at this
      rw [← this]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hev] at hs
    intro hz
    apply hs
    have : φ (s 0) ∈ (zeroAt f M x).map φ := ⟨s 0, hz, rfl⟩
    rw [hφN] at this
    exact (Submodule.mem_bot k).1 this

end KLOS.Lsim

end
