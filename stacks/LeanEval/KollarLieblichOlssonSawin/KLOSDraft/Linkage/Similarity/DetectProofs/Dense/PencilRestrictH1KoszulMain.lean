module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulAbs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulAssemble
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Restrict

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The Koszul filtration: wiring from the sheaf-level Koszul complex
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits ZeroObject

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

theorem koszul_filtration_aux (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (c : ℕ) (hc : c + 2 = n) (m' : Fin c → ℕ)
    (xs : Finset (CodimOne X)) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))
    (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
    [IsClosedImmersion ι] (hι : CIWit f ι A m' s' xs) :
    ∃ Z : ℕ → X.Modules, IsZero (Z (c + 1)) ∧
      Nonempty (Z 1 ≅ Stacks.ClosedImmersion.idealSheaf ι.toLRSHom.toShHom) ∧
      ∀ p : ℕ, 1 ≤ p → p ≤ c → ∀ m : ℕ, ∑ j, m' j ≤ m →
        ∃ S : ShortComplex X.Modules, S.ShortExact ∧
          Nonempty (S.X₁ ≅ twT X A (Z (p + 1)) m) ∧
          Nonempty (S.X₃ ≅ twT X A (Z p) m) ∧
          Nonempty (S.X₂ ≅ ⨁ fun J : {J : Finset (Fin c) // J.card = p} =>
            twT X A (SheafOfModules.unit X.ringCatSheaf) (m - ∑ j ∈ J.1, m' j)) := by
  obtain ⟨K, d, hdd, hex, hz, ⟨e1⟩, hK⟩ := koszul_complex_exists A m' s' ι hX n hn hc xs hι
  refine ⟨koszulZ K d, ?_, ⟨e1⟩, ?_⟩
  · have : IsZero (Abelian.image (d c)) := by
      have hg : Abelian.factorThruImage (d c) = 0 := hz.eq_of_src _ _
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (Abelian.factorThruImage (d c))]
      simp [hg]
    exact this
  · intro p hp1 hpc m hm
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hF := twF_exact X A m
    rw [exactFunctor_iff] at hF
    obtain ⟨h1, h2⟩ := hF
    refine ⟨(koszulSES K d hdd q).map (twF X A m), ?_, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ?_⟩
    · exact (koszulSES_shortExact K d hdd q (hex q)).map_of_exact (twF X A m)
    · exact hK (q + 1) hp1 hpc m hm

end KLOS.Lsim.Dense

end
