module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedPiecesIdeal

set_option maxSynthPendingDepth 3

/-!
# Piece P6: generic points of components and minimal primes
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.ProjectiveFromSections

universe u

namespace KLOS

variable {k : Type u} [Field k] {N : ℕ} {Z : Scheme.{u}} {L : Z.Modules}

variable [Stacks.Ample.IsInvertibleModule Z L]

/-- **P6.** A point `η ∈ V` is in the support of the zero scheme of `∑ ℓᵢ sᵢ` iff the corresponding
prime of `Γ(Z,V)` contains `∑ ℓᵢ gᵢ`; and generic points of irreducible components of `Z` lying in
an affine open `V` correspond to minimal primes of `Γ(Z,V)`.  Stated as the two facts needed. -/
theorem exists_minimalPrime_of_generic (f : Z ⟶ Spec (.of k))
    [SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property L]
    (s : Fin (N + 1) → Γ(L, ⊤)) (j : Fin (N + 1)) (V : Z.Opens) (hV : V ≤ nvCover s j)
    (hVa : IsAffineOpen V) (η : Z) (hη : η ∈ V) (hgen : closure {η} ∈ irreducibleComponents Z) :
    ∃ ζ : Ideal (PieceRing f V), ζ ∈ minimalPrimes (PieceRing f V) ∧
      ∀ ℓ : Fin (N + 1) → k, hyperplaneElement k (pieceRatio f s j hV) ℓ ∉ ζ →
        η ∉ (zeroScheme Z L (hyperplaneSection f s ℓ)).support := by
  set p := hVa.primeIdealOf ⟨η, hη⟩
  have hpη : hVa.fromSpec p = η := hVa.fromSpec_primeIdealOf ⟨η, hη⟩
  refine ⟨p.asIdeal, ⟨⟨p.isPrime, bot_le⟩, fun q hq hqp => ?_⟩, fun ℓ hℓ hmem => hℓ ?_⟩
  · -- minimality: `q ≤ p` gives `fromSpec q ⤳ η`, hence equality by maximality of `closure {η}`
    let q' : PrimeSpectrum Γ(Z, V) := ⟨q, hq.1⟩
    have hspec : q' ⤳ p := (PrimeSpectrum.le_iff_specializes q' p).mp hqp
    have hspec' : hVa.fromSpec q' ⤳ η := hpη ▸ hspec.map hVa.fromSpec.continuous
    have hcl : closure {η} ⊆ closure {hVa.fromSpec q'} :=
      closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hspec'))
        isClosed_closure
    have heq := hgen.2 isIrreducible_singleton.closure hcl
    have : hVa.fromSpec q' = η :=
      (hspec'.antisymm (specializes_iff_mem_closure.mpr (heq (subset_closure rfl)))).eq
    have hq'p : q' = p := hVa.fromSpec.isOpenEmbedding.injective (this.trans hpη.symm)
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal hq'p).symm
  · -- support: `η ∈ V(I(V))` iff `I(V) ⊆ p`
    have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hVa⟩) hη).mp hmem
    rw [zeroScheme_ideal_eq_span f s j hV hVa ℓ] at h1
    let S : Set Γ(Z, V) :=
      ((Ideal.span {(hyperplaneElement k (pieceRatio f s j hV) ℓ : PieceRing f V)} :
        Ideal (PieceRing f V)) : Set (PieceRing f V))
    have h2 : hVa.fromSpec p ∈ Z.zeroLocus (U := V) S := hpη ▸ h1
    have h3 : S ⊆ p.asIdeal :=
      (PrimeSpectrum.mem_zeroLocus _ _).mp
        ((Set.ext_iff.mp (hVa.fromSpec_preimage_zeroLocus S) p).mp h2)
    exact h3 (Ideal.subset_span rfl)

end KLOS

end
