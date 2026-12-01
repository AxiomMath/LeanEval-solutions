module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDetectRestr

set_option maxSynthPendingDepth 3

/-!
# Transfer of detection along a Lefschetz-good surface (proof of `detects_transfer`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Order IsLocalRing

universe u

namespace KLOS.Lsim.CiR

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] [CompactSpace Zs]
  (ι : Zs ⟶ X) [IsClosedImmersion ι]

theorem mem_supp_of_specializes {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : Div Y} {p q : Y} (hp : p ∈ D.supp) (h : p ⤳ q) : q ∈ D.supp := by
  obtain ⟨y, hy, hpy⟩ := (mem_supp_iff D p).1 hp
  exact (mem_supp_iff D q).2 ⟨y, hy, (specializes_iff_mem_closure.1
    ((specializes_iff_mem_closure.2 hpy).trans h))⟩

theorem detects_transfer_aux (hlef : LefschetzGoodAux ι) (x : CodimOne X) (w : CodimOne Zs)
    (hw : ι '' closure {w.1} = closure {x.1} ∩ Set.range ι) (T : Set Zs)
    (hTreg : ∀ t ∈ T, IsRegularLocalRing (X.presheaf.stalk (ι t))) (hTnot : ¬ T ⊆ closure {w.1})
    (hT : DetectsLinSim T w) : DetectsLinSim (ι '' T) x := by
  obtain ⟨hZn, hC⟩ := hlef
  haveI : IsNormal Zs := isNormal_of_isNormalScheme hZn
  have hinj : Function.Injective ι := ι.isClosedEmbedding.injective
  have hwx : ∀ t, t ∈ closure {w.1} ↔ ι t ∈ closure {x.1} := by
    intro t
    constructor
    · intro h
      have : ι t ∈ ι '' closure {w.1} := ⟨t, h, rfl⟩
      rw [hw] at this
      exact this.1
    · intro h
      have : ι t ∈ closure {x.1} ∩ Set.range ι := ⟨h, ⟨t, rfl⟩⟩
      rw [← hw] at this
      obtain ⟨s, hs, hst⟩ := this
      exact hinj hst ▸ hs
  have hξx : ι (genericPoint Zs) ∉ closure {x.1} := by
    intro h
    have h1 : genericPoint Zs ∈ closure {w.1} := (hwx _).2 h
    apply hTnot
    intro t ht
    have : w.1 ⤳ t := (specializes_iff_mem_closure.2 h1).trans (genericPoint_specializes t)
    exact specializes_iff_mem_closure.1 this
  have hDx_nn : ∀ y, 0 ≤ primeDiv x y := fun y => by
    by_cases h : y = x <;> simp [primeDiv, Pi.single_apply, h]
  have hξDx : ι (genericPoint Zs) ∉ (primeDiv x).supp := fun h => hξx ((supp_primeDiv x _).1 h)
  have hιw : ι w.1 ∈ closure {x.1} := (hwx w.1).1 (subset_closure rfl)
  -- the restriction of `primeDiv x`
  have hRDx0 : ∀ w' : CodimOne Zs, w' ≠ w → restrictDiv ι (primeDiv x) w' = 0 := by
    intro w' hne
    apply restrictDiv_eq_zero_of_not_mem
    intro hmem
    have h1 : w'.1 ∈ closure {w.1} := (hwx w'.1).2 ((supp_primeDiv x _).1 hmem)
    have hsp : w.1 ⤳ w'.1 := specializes_iff_mem_closure.2 h1
    have hwξ : w.1 ≠ genericPoint Zs := fun h => hξx (h ▸ hιw)
    exact coheight_ne_one_of_between hsp (fun h => hne (Subtype.ext h.symm)) hwξ w'.2
  obtain ⟨g2, hg2⟩ := exists_locEq ι (primeDiv x) hξDx w.1 ((hC _ (primeDiv_isFin x) hξDx).1 w)
  have hRw : 0 < restrictDiv ι (primeDiv x) w := by
    rw [restrictDiv_eq ι _ w hg2]
    exact vz_pos ι (primeDiv x) hDx_nn w hg2 x hιw (by simp [primeDiv])
  set e : ℕ := (restrictDiv ι (primeDiv x) w).toNat with he
  have hepos : 0 < e := by omega
  have heR : (e : ℤ) = restrictDiv ι (primeDiv x) w := Int.toNat_of_nonneg hRw.le
  have hRDx : ∀ w' : CodimOne Zs, restrictDiv ι (primeDiv x) w' = e * primeDiv w w' := by
    intro w'
    by_cases h : w' = w
    · subst h; simp [primeDiv, heR]
    · rw [hRDx0 w' h]; simp [primeDiv, Pi.single_apply, h]
  intro D' hD' hfinD' hsupp
  have hD'nn : ∀ y, 0 ≤ D' y := fun y => hD' y
  have hξD' : ι (genericPoint Zs) ∉ D'.supp := by
    intro h
    apply hTnot
    intro t ht
    have h1 : ι t ∈ D'.supp := mem_supp_of_specializes h (ξ_specializes ι t)
    have h2 : ι t ∈ D'.supp ∩ ι '' T := ⟨h1, ⟨t, ht, rfl⟩⟩
    rw [hsupp] at h2
    exact (hwx t).2 h2.1
  have hDloc := fun w' : CodimOne Zs => exists_locEq ι D' hξD' w'.1 ((hC D' hfinD' hξD').1 w')
  have hRnn : ∀ w' : CodimOne Zs, 0 ≤ restrictDiv ι D' w' := by
    intro w'
    obtain ⟨g, hg⟩ := hDloc w'
    rw [restrictDiv_eq ι _ w' hg]
    exact vz_nonneg ι D' hD'nn w' hg
  have hdet := hT (restrictDiv ι D') hRnn (restrictDiv_isFin ι D' hfinD' hξD') (by
    ext t
    constructor
    · rintro ⟨hts, htT⟩
      refine ⟨?_, htT⟩
      obtain ⟨w', hw'ne, hw't⟩ := (mem_supp_iff _ t).1 hts
      have h1 : ι w'.1 ∈ D'.supp := by
        by_contra hcon
        exact hw'ne (restrictDiv_eq_zero_of_not_mem ι D' w' hcon)
      have h2 : ι t ∈ D'.supp := mem_supp_of_specializes h1
        ((specializes_iff_mem_closure.2 hw't).map ι.continuous)
      have h3 : ι t ∈ D'.supp ∩ ι '' T := ⟨h2, ⟨t, htT, rfl⟩⟩
      rw [hsupp] at h3
      exact (hwx t).2 h3.1
    · rintro ⟨htw, htT⟩
      refine ⟨?_, htT⟩
      have h3 : ι t ∈ closure {x.1} ∩ ι '' T := ⟨(hwx t).1 htw, ⟨t, htT, rfl⟩⟩
      rw [← hsupp] at h3
      obtain ⟨w', hw't, hpos⟩ := exists_pos_through ι D' hD'nn hfinD' hξD' t (hTreg t htT) h3.1
      exact (mem_supp_iff _ t).2 ⟨w', hpos.ne', hw't⟩)
  obtain ⟨m1, m2, hm1, hm2, hlin⟩ := hdet
  -- the combination
  set E : Div X := ((e : ℤ) * m1) • D' + (-m2) • primeDiv x with hE
  have hEne : ∀ y, E y ≠ 0 → D' y ≠ 0 ∨ primeDiv x y ≠ 0 := by
    intro y hy
    by_contra hcon
    push Not at hcon
    apply hy
    simp [hE, hcon.1, hcon.2]
  have hEfin : E.IsFin := isFin_of_ne hEne hfinD' (primeDiv_isFin x)
  have hξE : ι (genericPoint Zs) ∉ E.supp := fun h => by
    rcases mem_supp_of_ne hEne h with h | h
    · exact hξD' h
    · exact hξDx h
  have hRE : restrictDiv ι E = (e : ℕ) • (m1 • restrictDiv ι D' - m2 • primeDiv w) := by
    funext w'
    obtain ⟨g1, hg1⟩ := hDloc w'
    obtain ⟨g2, hg2⟩ := exists_locEq ι (primeDiv x) hξDx w'.1
      ((hC _ (primeDiv_isFin x) hξDx).1 w')
    rw [hE, restrictDiv_comb ι D' (primeDiv x) _ _ w' hg1 hg2, restrictDiv_eq ι _ w' hg1,
      restrictDiv_eq ι _ w' hg2]
    have := hRDx w'
    rw [restrictDiv_eq ι _ w' hg2] at this
    rw [this]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, nsmul_eq_mul]
    rw [restrictDiv_eq ι _ w' hg1]
    ring
  obtain ⟨m, hm, hmE⟩ := (hC E hEfin hξE).2 (by
    rw [hRE]
    exact isPrincipal_nsmul hlin e)
  refine ⟨((m * e : ℕ) : ℤ) * m1, (m : ℤ) * m2, ?_, ?_, ?_⟩
  · have : 0 < m * e := Nat.mul_pos hm hepos
    exact mul_ne_zero (by exact_mod_cast this.ne') hm1
  · exact mul_ne_zero (by exact_mod_cast hm.ne') hm2
  · unfold LinEquiv
    convert hmE using 1
    funext y
    simp [hE]
    ring

end KLOS.Lsim.CiR

end
