module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.FinAsm
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.GlueProofs.Pow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.BaseFree

set_option maxSynthPendingDepth 3

/-!
# Sections of high powers not vanishing at a point of the zero scheme
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Ample
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.P648.NM

variable {k : Type u} [Field k]

theorem exists_section_nonvanishing_of_surj {Y : Scheme.{u}}
    (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (m : ℕ) (hm : 1 ≤ m)
    (s : Γ(tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ), ⊤))
    (hD : Scheme.Modules.IsAmple
      (Stacks.Chow.zeroSchemeOfSection Y (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s).subscheme
      ((Scheme.Modules.pullback (Stacks.Chow.zeroSchemeOfSection Y
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s).subschemeι).obj L))
    (N₁ : ℕ)
    (hK : ∀ N : ℕ, N₁ ≤ N → m ∣ N →
      Function.Surjective (pullbackGlobalSections (Stacks.Chow.zeroSchemeOfSection Y
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s).subschemeι
        (tensorPowModule Y L (N : ℤ))))
    (x : Y) :
    ∃ (m' : ℕ) (σ : Γ(tensorPowModule Y L (m' : ℤ), ⊤)), 0 < m' ∧ x ∈ nonvanishingLocus _ σ := by
  haveI : IsInvertibleModule Y L :=
    inferInstanceAs (SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L)
  set D := Stacks.Chow.zeroSchemeOfSection Y (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s
    with hDdef
  by_cases hx : x ∈ (D.support : Set Y)
  · obtain ⟨y, hy⟩ : x ∈ Set.range D.subschemeι.base := by
      rw [Scheme.IdealSheafData.range_subschemeι] at *
      exact hx
    haveI : IsInvertibleModule D.subscheme ((Scheme.Modules.pullback D.subschemeι).obj L) :=
      Stacks.Chow.GenuineChern.isInvertible_pullback D.subschemeι L
    have hD' := (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).2 hD
    obtain ⟨m', hm', σ', U, hU, hyU, -⟩ := hD'.2 y
    have hyσ : y ∈ nonvanishingLocus _ σ' := by rw [← hU]; exact hyU
    let e : (Scheme.Modules.pullback D.subschemeι).obj (tensorPowModule Y L (m' : ℤ)) ≅
        tensorPowModule D.subscheme ((Scheme.Modules.pullback D.subschemeι).obj L) (m' : ℤ) :=
      Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso D.subschemeι L m'
    let σ'' : KLOS.Link.SecAlong D.subschemeι L m' := e.inv.app ⊤ σ'
    have hσ'' : y ∈ nonvanishingLocus _ σ'' := by
      have := nonvanishingLocus_congr e.symm σ'
      have e2 : σ'' = e.symm.hom.app ⊤ σ' := rfl
      rw [e2, this]
      exact hyσ
    obtain ⟨a, ha⟩ : ∃ a : ℕ, a = m * (N₁ + 1) := ⟨_, rfl⟩
    have hapos : 0 < a := by rw [ha]; positivity
    obtain ⟨Pg, P, -, -, -, hz⟩ := KLOS.Link.Lift.exists_secPow L hapos m'
    have hN1 : N₁ ≤ m' * a := by
      rw [ha]
      calc N₁ ≤ m * (N₁ + 1) := by nlinarith
        _ ≤ m' * (m * (N₁ + 1)) := Nat.le_mul_of_pos_left _ hm'
    have hNm : m ∣ m' * a := by rw [ha]; exact ⟨m' * (N₁ + 1), by ring⟩
    obtain ⟨t, ht⟩ := hK (m' * a) hN1 hNm (P D.subschemeι σ'')
    refine ⟨m' * a, t, Nat.mul_pos hm' hapos, ?_⟩
    have hy2 : y ∈ nonvanishingLocus _ (P D.subschemeι σ'') := by
      by_contra hcon
      have h1 : x ∈ KLOS.Link.zeroAlong D.subschemeι L (m' * a) (P D.subschemeι σ'') :=
        ⟨y, hcon, hy⟩
      rw [hz] at h1
      obtain ⟨y', hy', hy'x⟩ := h1
      have : y' = y := D.subschemeι.isClosedEmbedding.injective (hy'x.trans hy.symm)
      exact hy' (this ▸ hσ'')
    have h5 := KLOS.Link.Lift.nonvanishingLocus_pullbackGlobalSections D.subschemeι
      (tensorPowModule Y L ((m' * a : ℕ) : ℤ)) t
    rw [ht] at h5
    rw [h5] at hy2
    rw [← hy]
    exact hy2
  · refine ⟨m, (KLOS.Gen.tpowIso L m).hom.app ⊤ s, hm, ?_⟩
    haveI : IsInvertibleModule Y (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) :=
      inferInstanceAs (SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)))
    have h1 := KLOS.Link.Lift.compl_nonvanishingLocus_eq
      (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s
    have h2 : x ∈ nonvanishingLocus (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s := by
      by_contra h
      exact hx (by
        have : x ∈ (nonvanishingLocus (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s)ᶜ := h
        rw [h1] at this
        exact this)
    have h3 := nonvanishingLocus_congr (KLOS.Gen.tpowIso L m) (s : Γ(KLOS.tpow Y L m, ⊤))
    have h4 : x ∈ nonvanishingLocus (KLOS.tpow Y L m) (s : Γ(KLOS.tpow Y L m, ⊤)) := h2
    rw [← h3] at h4
    exact h4

end KLOS.P648.NM

end
