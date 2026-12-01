module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.MobT
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Basic

set_option maxSynthPendingDepth 3

/-!
# A general member of `V_m(P)` does not vanish identically on `D`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Bertini.Step

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- The generic point of an irreducible closed set of dimension `≥ 1` is not a closed point. -/
theorem not_isClosed_genericPoint (D : X.IdealSheafData)
    (hirr : IsIrreducible (D.support : Set X))
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) :
    ∃ η : X, η ∈ (D.support : Set X) ∧ ¬ IsClosed ({η} : Set X) := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr.closure isClosed_closure
  have hcl : closure {η} = (D.support : Set X) := by
    rw [hη.def, D.support.isClosed.closure_eq]
  have hmem : η ∈ (D.support : Set X) := hcl ▸ subset_closure rfl
  refine ⟨η, hmem, fun hc => ?_⟩
  rw [hc.closure_eq] at hcl
  haveI : Subsingleton (D.support : Set X) := by
    rw [← hcl]; infer_instance
  have := topologicalKrullDim_le_zero_of_subsingleton (D.support : Set X)
  have h2 := hdim.trans this
  exact absurd h2 (by decide)

/-- **(T3)** -/
theorem exists_not_subset_zeroLocus_aux (P : Set X) (hPf : P.Finite)
    (hPc : ∀ x ∈ P, IsClosed {x}) (m : ℤ)
    (h : GeneratesOffSupport k f
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m)
    (D : X.IdealSheafData) (hirr : IsIrreducible (D.support : Set X))
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) :
    ∃ t : VS f L P m, ¬ (D.support : Set X) ⊆ zeroLocus (tensorPowModule X L m) (sec t) := by
  obtain ⟨η, hη, hηc⟩ := not_isClosed_genericPoint D hirr hdim
  obtain ⟨t, ht⟩ := exists_sec_notMem_zeroLocus _ m h η
    (notMem_support_of_not_isClosed P hPf hPc η hηc)
  exact ⟨t, fun hsub => ht (hsub hη)⟩

/-- **(T3')** -/
theorem isGeneral_not_subset_zeroLocus_aux (P : Set X) (m : ℤ)
    [FiniteDimensional k (VS f L P m)] (D : X.IdealSheafData)
    (ht : ∃ t : VS f L P m, ¬ (D.support : Set X) ⊆ zeroLocus (tensorPowModule X L m) (sec t)) :
    IsGeneral (k := k) (V := VS f L P m)
      (fun s => ¬ (D.support : Set X) ⊆ zeroLocus (tensorPowModule X L m) (sec s)) := by
  haveI : IsInvertibleModule X (tensorPowModule X L m) := isInvertibleModule_tensorPowModule X L m
  let K : Submodule k (VS f L P m) :=
    { carrier := {s | (D.support : Set X) ⊆ zeroLocus (tensorPowModule X L m) (sec s)}
      zero_mem' := by
        intro x _
        by_contra hxz
        have h1 := (notMem_zeroLocus_iff _ _).1 hxz
        have : sec (0 : VS f L P m) = 0 := rfl
        rw [this, nonvanishingLocus_zero] at h1
        exact h1
      add_mem' := by
        intro s t hs ht x hx
        by_contra hxz
        have h1 := (notMem_zeroLocus_iff _ _).1 hxz
        have : sec (s + t) = sec s + sec t := rfl
        rw [this] at h1
        rcases nonvanishingLocus_add_subset _ _ _ h1 with h2 | h2
        · exact (notMem_zeroLocus_iff _ _).2 h2 (hs hx)
        · exact (notMem_zeroLocus_iff _ _).2 h2 (ht hx)
      smul_mem' := by
        intro c s hs x hx
        by_contra hxz
        have h1 := (notMem_zeroLocus_iff _ _).1 hxz
        let r : Γ(X, ⊤) := Stacks.Bertini.baseRingHom k f c
        let s' : Γ(tensorPowModule X L m, ⊤) := sec s
        have : sec (c • s) = r • s' := rfl
        rw [this] at h1
        exact (notMem_zeroLocus_iff _ _).2 (nonvanishingLocus_smul_subset _ _ _ h1) (hs hx) }
  obtain ⟨t, ht⟩ := ht
  have hK : K ≠ ⊤ := fun h => ht (h ▸ Submodule.mem_top : t ∈ K)
  exact S16.isGeneral_notMem_of_ne_top K hK

end KLOS.Bertini.Step

end
