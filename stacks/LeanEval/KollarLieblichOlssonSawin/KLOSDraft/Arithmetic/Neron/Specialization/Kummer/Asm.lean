module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.KummerParts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Dictionary
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Counting

set_option maxSynthPendingDepth 3

/-!
# Node KR-asm: existence of a Kummer ring from KR-S1, KR-R1–R3 and KR-S2
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec

variable {k : Type u} [Field k]

/-- (KR) **Existence of a Kummer ring** for `ℓ = 2` (any prime, char `0`): the Galois closure of the
finite étale `A`-scheme `J[2] ⊔ ⨆ᵢ {w : 2 w = γᵢ}` (`γᵢ` generators of `J(A)`), taken to be a
connected component.  Assembly of `exists_divisionModel` (KR-S2), `exists_galois_splitting` (KR-R3),
`card_homs_le_finrank` (KR-R1), `algHom_eq_of_comp_eq` (KR-R2), `galois_descent_points` (KR-S1);
see `blueprint/B-neronSpec.md` ("KR-asm"). -/
theorem exists_kummerRing [CharZero k] (f : k[X]) (hf : f ≠ 0)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J] (hJ : Group.FG (Sections J)) : Nonempty (KummerRing 2 J) := by
  classical
  -- the base ring
  haveI : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers f)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  haveI : IsIntegrallyClosed (Localization.Away f) :=
    isIntegrallyClosed_of_isLocalization (R := Polynomial k) (Localization.Away f)
      (Submonoid.powers f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  haveI : IsNoetherianRing (Localization.Away f) :=
    IsLocalization.isNoetherianRing (Submonoid.powers f) (Localization.Away f) inferInstance
  -- generators
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hJ
  haveI := hSfin.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  let γ : Option (Fin n) → Sections J := fun i => i.elim 1 (fun j => (e.symm j : Sections J))
  have DM : ∀ i, DivisionModel J 2 (γ i) := fun i =>
    (exists_divisionModel f hf J 2 (by norm_num) (γ i)).some
  obtain ⟨B, _, _, _, _, _, G, _, _, hG, hsm, hcard⟩ :=
    exists_galois_splitting (A := Localization.Away f) (ι := Option (Fin n)) (fun i => (DM i).C)
  have hne : ∀ i, Nonempty ((DM i).C →ₐ[Localization.Away f] B) := fun i => by
    have := (DM i).rank_pos
    rw [← hcard i] at this
    exact (Nat.card_pos_iff.mp this).1
  have hS1 := galois_descent_points J G hG hsm
  refine ⟨{ B := B
            G := G
            galois := hG
            smul_algebraMap := hsm
            div := ?_
            tors_inj := ?_
            tors_surj := ?_
            descent := hS1.2
            ofSection_injective := hS1.1 }⟩
  · -- div
    let H : Subgroup (Sections J) :=
      (powMonoidHom 2 : PtsAt J (algebraMap (Localization.Away f) B) →*
        PtsAt J (algebraMap (Localization.Away f) B)).range.comap
        (PtsAt.ofSection J (algebraMap (Localization.Away f) B))
    have hSH : S ⊆ H := by
      intro s hs
      refine ⟨((DM (some (e ⟨s, hs⟩))).pts B (hne _).some).1, ?_⟩
      have := ((DM (some (e ⟨s, hs⟩))).pts B (hne _).some).2
      simpa [γ] using this
    intro γ'
    have : γ' ∈ H := by
      have h1 : Subgroup.closure S ≤ H := Subgroup.closure_le _ |>.mpr hSH
      exact h1 (hS ▸ Subgroup.mem_top γ')
    exact this
  · -- tors_inj
    intro L _ q w hw hq
    letI : Algebra (Localization.Away f) L := (q.comp (algebraMap _ B)).toAlgebra
    let q' : B →ₐ[Localization.Away f] L := { q with commutes' := fun _ => rfl }
    have h1 : ∀ w' : PtsAt J (algebraMap (Localization.Away f) B), w' ^ 2 = 1 →
        w' ^ 2 = PtsAt.ofSection J (algebraMap (Localization.Away f) B) (γ none) := by
      intro w' hw'
      simpa [γ] using hw'
    have hbij := KR.reduction_bijective (DM none).C (hcard none) q'
    set D := DM none with hD
    set φ := (D.pts B).symm ⟨w, h1 w hw⟩ with hφdef
    set φ1 := (D.pts B).symm ⟨1, h1 1 (one_pow 2)⟩ with hφ1def
    have hφ : (D.pts B φ).1 = w := by simp [φ]
    have hφ1 : (D.pts B φ1).1 = 1 := by simp [φ1]
    have key : q'.comp φ = q'.comp φ1 := by
      apply (D.pts L).injective
      apply Subtype.ext
      rw [D.natural B L q' φ, D.natural B L q' φ1, hφ, hφ1, map_one]
      exact hq
    have := hbij.1 key
    rw [← hφ, this, hφ1]
  · intro L _ q v hv
    letI : Algebra (Localization.Away f) L := (q.comp (algebraMap _ B)).toAlgebra
    let q' : B →ₐ[Localization.Away f] L := { q with commutes' := fun _ => rfl }
    set D := DM none with hD
    have hv' : v ^ 2 = PtsAt.ofSection J (algebraMap (Localization.Away f) L) (γ none) := by
      simpa [γ] using hv
    obtain ⟨φ, hφ⟩ := (KR.reduction_bijective D.C (hcard none) q').2
      ((D.pts L).symm ⟨v, hv'⟩)
    refine ⟨(D.pts B φ).1, ?_, ?_⟩
    · have := (D.pts B φ).2
      simpa [γ] using this
    · have h2 := D.natural B L q' φ
      simp only at hφ
      rw [hφ] at h2
      simp only [Equiv.apply_symm_apply] at h2
      exact h2.symm

end KLOS.Neron.Spec

end
