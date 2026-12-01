module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim

import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Facts
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Curves
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PositivityComponents

set_option maxSynthPendingDepth 3

/-!
# Induction step of book 6.4.8: `cycleDegree_pos_step`

`(L^r·Z) = c⁻¹ (L^{r-1}·(D_c·Z))`: Stacks 0BEU turns `(M·L^{r-1}·Z)` into `(L^{r-1}·E)` for the
effective Cartier divisor `E = Z ∩ D_c` of `Z`, Stacks 0BES + positivity of the components turns
that into a positive number, and the numerical proportionality `a M ≡ b L` transfers it back.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Step

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

section

variable [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- Arithmetic of the proportionality of degrees on curves in general position. -/
theorem curve_relation (hX : NPVar X k f) (L M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (𝒟 : Set (Set (CodimOne X))) (B : Set X) (hB : IsTPencilWith 𝒟 B) (p q p' q' : ℕ)
    (hq : 0 < q)
    (hpq : ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B →
      (q : ℕ∞) * tDeg 𝒟 c = ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞))
    (hM : ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B → (∀ D ∈ 𝒟, c ∉ tSupp D) →
        (p' : ℤ) * cycleDegree k f M c = (q' : ℤ) * ((tDeg 𝒟 c).toNat : ℤ))
    (c : X) (hc : IsCurvePt c) (hdisj : Disjoint (closure {c}) B) (hmem : ∀ D ∈ 𝒟, c ∉ tSupp D) :
    ((q * p' : ℕ) : ℤ) * cycleDegree k f M c = ((q' * p : ℕ) : ℤ) * cycleDegree k f L c := by
  have hGP : InGeneralPosition 𝒟 B c :=
    ⟨fun _ D hD => hmem D hD, fun b hb => absurd hb.2 (Set.disjoint_left.mp hdisj hb.1)⟩
  have h1 : 1 ≤ tDeg 𝒟 c := one_le_tDeg (f := f) hX 𝒟 B hB c hc hGP
  have h := hpq c hc hdisj
  have hne : tDeg 𝒟 c ≠ ⊤ := by
    intro htop
    rw [htop] at h
    have : (q : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by exact_mod_cast hq.ne')
    rw [this] at h
    exact ENat.coe_ne_top _ h.symm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, tDeg 𝒟 c = n := ⟨_, (ENat.coe_toNat hne).symm⟩
  rw [hn] at h h1
  have hn1 : 1 ≤ n := by exact_mod_cast h1
  have hnat : q * n = p * (cycleDegree k f L c).toNat := by exact_mod_cast h
  have hm : 0 < (cycleDegree k f L c).toNat := by
    rcases Nat.eq_zero_or_pos (cycleDegree k f L c).toNat with h0 | h0
    · rw [h0, mul_zero] at hnat
      exact absurd hnat (Nat.mul_pos hq hn1).ne'
    · exact h0
  obtain ⟨m, hmdef⟩ : ∃ m, m = (cycleDegree k f L c).toNat := ⟨_, rfl⟩
  have hLc : cycleDegree k f L c = (m : ℤ) := by
    rw [hmdef]; exact (Int.toNat_of_nonneg (by omega)).symm
  rw [← hmdef] at hnat
  have hMc := hM c hc hdisj hmem
  rw [hn, ENat.toNat_coe] at hMc
  rw [hLc]
  have hnat' : (q : ℤ) * n = p * m := by exact_mod_cast hnat
  push_cast
  calc ((q : ℤ) * p') * cycleDegree k f M c = q * (p' * cycleDegree k f M c) := by ring
    _ = q * (q' * n) := by rw [hMc]
    _ = q' * (q * n) := by ring
    _ = q' * (p * m) := by rw [hnat']
    _ = _ := by ring

/-- `z ∈ B` is impossible in general position: otherwise a point strictly between `z` and itself. -/
theorem not_mem_base_of_gp {𝒟 : Set (Set (CodimOne X))} {B : Set X} {z : X}
    (h : InGeneralPosition 𝒟 B z) : z ∉ B := fun hz => by
  obtain ⟨w, hzw, hwz, hne, -⟩ := h.2 z ⟨subset_closure rfl, hz⟩
  exact hne ((hwz.antisymm hzw).eq)

/-- The intersection number only depends on the ideal sheaf of the closed subscheme. -/
theorem intersectionNumber_congr_ideal {I I' : X.IdealSheafData} (e : I = I') (d : ℕ)
    (hd : topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞))
    (hd' : topologicalKrullDim I'.subscheme ≤ (d : WithBot ℕ∞)) (M : Fin d → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)] :
    AlgebraicGeometry.intersectionNumber k f I.subschemeι d hd M =
      AlgebraicGeometry.intersectionNumber k f I'.subschemeι d hd' M := by
  subst e; rfl

/-- For a top-dimensional component `W` of the support of `i_* 𝒪_Z` (`dim Z = s`), the point
`W.genericPt` has height `s` and the intersection number of `W` is its `cycleDegree`. -/
theorem intersectionNumber_topDim_eq_cycleDegree (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (s : ℕ) (hd : topologicalKrullDim Z = (s : WithBot ℕ∞))
    (W : AlgebraicGeometry.TopDimIntegralSubscheme
      ((Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z))) :
    height W.genericPt = s ∧
    AlgebraicGeometry.intersectionNumber k f W.1.subschemeι s
        (AlgebraicGeometry.topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme i hd W)
        (fun _ => L) = cycleDegree k f L W.genericPt := by
  have hW := W.2.1
  have hgen : W.genericPt = Stacks.Chow.genericPointOf W.1 hW := rfl
  have hdimF : topologicalKrullDim W.1.subscheme = (s : WithBot ℕ∞) :=
    W.2.2.2.trans (by
      rw [Stacks.Chow.supp_pushforwardStructureSheaf i, topologicalKrullDim_range_eq i, hd])
  have e : Stacks.Chow.integralComponentAt W.genericPt = W.1 := by
    rw [hgen]; exact Stacks.Chow.integralComponentAt_genericPointOf W.1 hW
  have hh : height W.genericPt = s := by
    have := KLOS.topologicalKrullDim_integralComponentAt W.genericPt
    rw [e, hdimF] at this
    exact_mod_cast this.symm
  refine ⟨hh, ?_⟩
  have hdim' : topologicalKrullDim (Stacks.Chow.integralComponentAt W.genericPt).subscheme ≤
      (s : WithBot ℕ∞) := by rw [e]; exact hdimF.le
  have hts : (height W.genericPt).toNat = s := by rw [hh]; rfl
  rw [KLOS.cycleDegree_eq_intersectionNumber (k := k) L W.genericPt s hts hdim']
  exact (intersectionNumber_congr_ideal e s hdim' _ _).symm

/-- **Book 6.4.8, induction step** (see `KLOS.P648.cycleDegree_pos_step`). -/
theorem cycleDegree_pos_step_aux (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hpq : ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B →
      (q : ℕ∞) * tDeg 𝒟 c = ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞))
    (r : ℕ) (hr2 : 2 ≤ r) (hrd : r ≤ d + 1)
    (hlow : ∀ w : X, height w = ((r - 1 : ℕ) : ℕ∞) → 0 < cycleDegree k f L w)
    (z : X) (hz : height z = r) (hGP : InGeneralPosition 𝒟 B z) : 0 < cycleDegree k f L z := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨M, iM, t, p', q', hp', hq', hBt, htB, hcurve, hnonempty⟩ := exists_fibre_section hX 𝒟 hQ B hB
  -- numerical proportionality `q M ≡ N p L` on all curves
  have hprop := proportional_of_curves_in_general_position hX d hd1 hdX M L (q * p') (q' * p) 𝒟 B hB
    (fun c hc hdisj hmem => curve_relation hX L M 𝒟 B hB p q p' q' hq hpq hcurve c hc hdisj hmem)
  -- `z` is not in the fibre
  have hz1 : 1 ≤ height z := by rw [hz]; exact_mod_cast (by omega : 1 ≤ s + 1)
  have hzt : z ∉ zeroSupp M t := fun h => by
    rcases htB h with h | h
    · exact not_mem_base_of_gp hGP h
    · simp only [Set.mem_iUnion] at h
      obtain ⟨D, hD, hzD⟩ := h
      exact hGP.1 hz1 D hD hzD
  obtain ⟨Dv, hDv, ⟨hiso⟩, hrange⟩ := exists_effectiveCartier_of_section M t z hzt
  haveI := hDv
  have hdimZ : topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme = ((s + 1 : ℕ) : WithBot ℕ∞) := by
    rw [KLOS.topologicalKrullDim_integralComponentAt, hz]; rfl
  have hdZ : topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme ≤ ((s + 1 : ℕ) : WithBot ℕ∞) := hdimZ.le
  -- Stacks 0BEU
  have hiso' : (Scheme.Modules.pullback (Stacks.Chow.integralComponentAt z).subschemeι).obj (famCons M L s 0) ≅
      (Stacks.Divisors.invertibleSheaf Dv : (Stacks.Chow.integralComponentAt z).subscheme.Modules) := by
    simpa [famCons] using hiso
  have h0BEU := AlgebraicGeometry.intersectionNumber_eq_of_isEffectiveCartierDivisor' k f
    (Stacks.Chow.integralComponentAt z).subschemeι s hdZ (famCons M L s) Dv hiso'
  -- nonempty and of dimension `s`
  have hne : Nonempty Dv.subscheme := by
    obtain ⟨x, hx⟩ := hnonempty z hz1 hGP
    have : x ∈ Set.range (Dv.subschemeι ≫ (Stacks.Chow.integralComponentAt z).subschemeι).base := by rw [hrange]; exact hx
    obtain ⟨y, -⟩ := this
    exact ⟨y⟩
  have hdimD := topologicalKrullDim_effectiveCartier_eq f s z hz Dv hne
  -- positivity of the divisor
  have hposD : 0 < AlgebraicGeometry.intersectionNumber k f (Dv.subschemeι ≫ (Stacks.Chow.integralComponentAt z).subschemeι) s hdimD.le
      (fun _ => L) := by
    refine AlgebraicGeometry.intersectionNumber_pos_of_pos_topDimComponents k f
      (Dv.subschemeι ≫ (Stacks.Chow.integralComponentAt z).subschemeι) s hdimD (fun _ => L) ?_
    intro W
    obtain ⟨hh, he⟩ := intersectionNumber_topDim_eq_cycleDegree (k := k) (f := f) L _ s hdimD W
    rw [he]
    exact hlow _ (by rw [hh]; simp)
  -- transfer back to `L`
  have hQ' := intersection_proportional hX M L (q * p') (q' * p) hprop s
    (Stacks.Chow.integralComponentAt z).subschemeι hdZ
  have hP : 0 < AlgebraicGeometry.intersectionNumber k f
      (Stacks.Chow.integralComponentAt z).subschemeι (s + 1) hdZ (famCons M L s) := by
    rw [h0BEU]
    refine lt_of_lt_of_eq hposD ?_
    exact AlgebraicGeometry.intersectionNumber_eq_of_forall_iso k f _ s _ _ _
      (fun j => ⟨eqToIso (by simp [famCons])⟩)
  have hts : (height z).toNat = s + 1 := by rw [hz]; rfl
  rw [KLOS.cycleDegree_eq_intersectionNumber (k := k) L z (s + 1) hts hdZ]
  have hbpos : (0 : ℤ) < ((q' * p : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hq' hp
  have hqpos : (0 : ℤ) < ((q * p' : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hq hp'
  by_contra hcon
  replace hcon := not_lt.mp hcon
  nlinarith [mul_pos hqpos hP, mul_nonpos_of_nonneg_of_nonpos hbpos.le hcon]

end

end KLOS.P648.Step

end
