module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Data
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Package
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Defs

set_option maxSynthPendingDepth 3

/-!
# Building the complete-intersection surface `CISurface` from the Bertini package
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- **The complete-intersection surface**, from the Bertini package. -/
theorem exists_ciSurface (hX : NPVar X k f) (e : ℕ) (he : 1 ≤ e)
    (hdX : topologicalKrullDim X = ((e + 2 : ℕ) : WithBot ℕ∞)) (H : CodimOne X)
    (hH : IsAmpleDiv (primeDiv H)) (D : Fin 2 → CodimOne X) (B : Set X) (hB : IsCodimTwo B)
    (hsing : ∀ x, ¬ IsRegPt x → x ∈ B) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) (hm : 1 ≤ m)
    (hL : HasDivClass L (m • primeDiv H)) :
    Nonempty (CISurface e H D B L k f) := by
  have hLa : Scheme.Modules.IsAmple X L := isAmple_of_hasDivClass hX hH L m hm hL
  have hZint : ∀ i, IsIntegral (Stacks.Chow.integralComponentAt (D i).1).subscheme := fun i =>
    Stacks.Chow.isIntegral_integralComponentAt _
  have hZdim : ∀ i, topologicalKrullDim (Stacks.Chow.integralComponentAt (D i).1).subscheme =
      ((e + 1 : ℕ) : WithBot ℕ∞) := by
    intro i
    rw [dim_integralComponentAt_eq]
    have := height_eq_of_coheight_eq_one hX (e + 1) (by rw [hdX]) (D i).1 (D i).2
    rw [this]; rfl
  obtain ⟨n, hn, s, hprime, hnpvar, hdim2, hchain, hBfin⟩ :=
    bertini_ci_package hX e he hdX L hLa (fun i => Stacks.Chow.integralComponentAt (D i).1)
      hZint hZdim B hB
  choose Dj hDj using hprime
  let M : Fin e → X.Modules := fun _ => Nt L n
  haveI hMinv : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j) :=
    fun _ => isInvertible_Nt L n
  haveI : Stacks.Ample.IsInvertibleModule X (Nt L n) :=
    Stacks.SheafOfModules.Invertible.tensorPower_isInvertible _ _ _ _
  let I := cutUpTo ⊥ M s e
  have hzl : ∀ j, KLOS.Bertini.zeroLocus (Nt L n) (s j) = closure {(Dj j).1} := fun j =>
    ((Link.Lift.compl_nonvanishingLocus_eq (Nt L n) (s j)).symm).trans (hDj j)
  have hIsupp : (I.support : Set X) = ⋂ j, closure {(Dj j).1} := by
    show ((cutUpTo ⊥ (fun _ : Fin e => Nt L n) s e).support : Set X) = _
    rw [support_cutUpTo_full]
    simp only [hzl]
    simp
  have hrange : Set.range I.subschemeι = ⋂ j, closure {(Dj j).1} := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hIsupp
  -- the curves `C_i = D_i ∩ S`
  let K : Fin 2 → X.IdealSheafData := fun i =>
    cutUpTo (Stacks.Chow.integralComponentAt (D i).1) M s e
  have hKint : ∀ i, IsIntegral (K i).subscheme := fun i => (hchain i e le_rfl).1
  have hKdim : ∀ i, topologicalKrullDim (K i).subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
    intro i
    have := (hchain i e le_rfl).2
    simpa using this
  let g : Fin 2 → X := fun i => Stacks.Chow.genericPointOf (K i) (hKint i)
  have hKsupp : ∀ i, ((K i).support : Set X) = closure {(D i).1} ∩ ⋂ j, closure {(Dj j).1} := by
    intro i
    show ((cutUpTo (Stacks.Chow.integralComponentAt (D i).1) (fun _ : Fin e => Nt L n) s e).support
      : Set X) = _
    rw [support_cutUpTo_full, Stacks.Chow.coe_support_integralComponentAt]
    simp only [hzl]
  have hKcl : ∀ i, ((K i).support : Set X) = closure {g i} := fun i =>
    Stacks.Chow.support_eq_closure_genericPointOf (K i) (hKint i)
  have hgI : ∀ i, g i ∈ Set.range I.subschemeι := fun i => by
    rw [hrange]
    have : g i ∈ ((K i).support : Set X) := by rw [hKcl]; exact subset_closure rfl
    rw [hKsupp] at this
    exact this.2
  choose c hc using hgI
  have hKend : ∀ i, K i = Stacks.Chow.integralComponentAt (I.subschemeι (c i)) := by
    intro i; rw [hc]
    exact (Stacks.Chow.integralComponentAt_genericPointOf (K i) (hKint i)).symm
  have hheight : ∀ i, height (c i) = 1 := by
    intro i
    have h1 := Bertini.Tuple.topologicalKrullDim_support_subscheme (K i)
    rw [hKcl, topologicalKrullDim_closure_singleton_eq_height, hKdim] at h1
    have h2 : height (g i) = 1 := by
      have := WithBot.coe_injective h1.symm
      exact_mod_cast this
    rw [← height_map I.subschemeι (c i), hc]; exact h2
  have himage : ∀ i, I.subschemeι '' closure {c i} = Set.range I.subschemeι ∩ closure {(D i).1} := by
    intro i
    rw [← closure_singleton_map_closedImm, hc, ← hKcl, hKsupp, hrange, Set.inter_comm]
  have hinter : ∀ i, (Stacks.Chow.integralComponentAt (D i).1).comap I.subschemeι =
      Stacks.Chow.integralComponentAt (c i) := by
    intro i
    have h1 := Scheme.IdealSheafData.map_comap_subschemeι I (Stacks.Chow.integralComponentAt (D i).1)
    have hKeq : K i = I ⊔ Stacks.Chow.integralComponentAt (D i).1 := by
      show cutUpTo _ M s e = cutUpTo ⊥ M s e ⊔ _
      rw [cutUpTo_full, cutUpTo_full, bot_sup_eq, sup_comm]
    have h2 := Scheme.Hom.ker_comp (Stacks.Chow.integralComponentAt (c i)).subschemeι I.subschemeι
    rw [Scheme.IdealSheafData.ker_subschemeι, GProofs.ker_integralComponent I (c i)] at h2
    have h3 : (Stacks.Chow.integralComponentAt (D i).1).comap I.subschemeι =
        (((Stacks.Chow.integralComponentAt (D i).1).comap I.subschemeι).map I.subschemeι).comap
          I.subschemeι := (Scheme.IdealSheafData.comap_map_of_isClosedImmersion _ _).symm
    rw [h3, h1, ← hKeq, hKend i, h2]
    exact Scheme.IdealSheafData.comap_map_of_isClosedImmersion _ _
  have hsim : ∀ j, LinSimilarAmple (primeDiv (Dj j)) (primeDiv H) := by
    intro j
    have ht : s j ≠ 0 := by
      intro h0
      have h1 : closure {(Dj j).1} = Set.univ := by
        rw [← hzl j, h0]
        show ((Stacks.Chow.zeroSchemeOfSection X (Nt L n) 0).support : Set X) = Set.univ
        have hbot : Stacks.Chow.zeroSchemeOfSection X (Nt L n) 0 = ⊥ :=
          Stacks.Divisors.zeroScheme_zero_eq_bot _
        rw [hbot]; simp
      have := GProofs.IrredLift.coheight_eq_zero_of_closure_eq_univ h1
      rw [(Dj j).2] at this
      exact one_ne_zero this
    have hirr : IsIrreducible (zeroSetOf (Nt L n) (s j)) := by
      rw [hDj j]; exact isIrreducible_singleton.closure
    obtain ⟨D', hD'eq, hD'sim⟩ := exists_prime_of_irreducible_zero hX H hH L hLa m hm hL n hn
      (s j) ht hirr
    have hDD : D' = Dj j := by
      have h1 : closure {D'.1} = closure {(Dj j).1} := hD'eq.symm.trans (hDj j)
      exact Subtype.ext (Lsim.eq_of_mem_closure_codimOne (Dj j).2 D'.2
        (h1 ▸ subset_closure rfl))
    exact hDD ▸ hD'sim
  have hfin : (I.subschemeι ⁻¹' B).Finite := by
    have h1 : (B ∩ (I.support : Set X)).Finite := hBfin
    have h2 : I.subschemeι ⁻¹' B = I.subschemeι ⁻¹' (B ∩ (I.support : Set X)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff]
      refine ⟨fun hx => ⟨hx, ?_⟩, fun hx => hx.1⟩
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨x, rfl⟩
    rw [h2]
    exact h1.preimage (I.subschemeι.isClosedEmbedding.injective.injOn)
  exact ⟨{ I := I
           npvar := hnpvar
           dim_eq := hdim2
           s := Dj
           hs := hsim
           range_eq := hrange
           n := fun _ => n
           hn := fun _ => hn
           M := M
           invM := hMinv
           hM := fun _ => ⟨Iso.refl _⟩
           t := s
           hz := hzl
           hI := cutUpTo_full ⊥ M s
           finite_B := hfin
           c := c
           height_c := hheight
           image_c := himage
           inter_eq := hinter
           chain_integral := fun i j hj => (hchain i j hj).1
           chain_dim := fun i j hj => (hchain i j hj).2
           chain_end := hKend }⟩

end KLOS

end
