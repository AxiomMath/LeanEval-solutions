module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SimBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Steps
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.ZSide
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Group
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.CondThree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianBasic

set_option maxSynthPendingDepth 3

/-!
# Wiring of P-8.7.7 (`(1) ⇒ finite rank`, `(1) ⇒ torsion`) from the proved geometric steps
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.LP

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

theorem two_le_or_eq_one {d : WithBot ℕ∞} (h : (1 : WithBot ℕ∞) ≤ d) :
    (2 : WithBot ℕ∞) ≤ d ∨ d = 1 := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h (by simp)
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => left; exact_mod_cast le_top
    | coe n =>
      have : 1 ≤ n := by exact_mod_cast h
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · right; have : n = 1 := by omega
        subst this; rfl
      · left
        have h3 : ((2 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := Nat.cast_le.2 h2
        have h4 : (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) := WithBot.coe_le_coe.2 h3
        simpa using h4

theorem sigmaX_finite [IsProper f] (Y : Set X) : (SigmaX Y).Finite := by
  haveI : CompactSpace X := compactSpace_of_isProper (f := f)
  unfold SigmaX
  exact (finite_sigma (redSubι Y ≫ f)).image _

theorem range_snd_le_range_fst [IsProper f] {Z W : Set X} (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hW : IsClosed W ∧ IsIrreducible W) (hWc : GeomConn f W) :
    (unitsMap Z W (sndI Z W)).range ≤ (unitsMap Z W (fstI Z W)).range := by
  haveI := redSub_isIntegral hZ
  haveI := redSub_isIntegral hW
  letI algZ := gammaAlg (redSubι Z ≫ f)
  letI algW := gammaAlg (redSubι W ≫ f)
  letI algT := gammaAlg (ιT Z W ≫ f)
  have hfA : IsField Γ(redSub Z, ⊤) := isField_of_universallyClosed k (redSubι Z ≫ f)
  letI : Field Γ(redSub Z, ⊤) := hfA.toField
  rintro _ ⟨v, rfl⟩
  obtain ⟨c, hc⟩ := hWc.2 (v : Γ(redSub W, ⊤))
  have hc0 : algebraMap k Γ(redSub Z, ⊤) c ≠ 0 := by
    intro h0
    have : c = 0 := (algebraMap k Γ(redSub Z, ⊤)).injective (by rw [h0, map_zero])
    rw [this, map_zero] at hc
    exact v.ne_zero hc.symm
  refine ⟨Units.mk0 _ hc0, ?_⟩
  ext
  unfold unitsMap
  rw [Units.coe_map, Units.coe_map]
  have h1 := appTop_algebraMap (fstI Z W) (redSubι Z ≫ f)
    (ιT Z W ≫ f) (by rw [← Category.assoc]; rfl) c
  have h2 := appTop_algebraMap (sndI Z W) (redSubι W ≫ f)
    (ιT Z W ≫ f) (by rw [← Category.assoc]; exact congrArg (· ≫ f) (snd_comp_eq Z W)) c
  change (fstI Z W).appTop.hom (algebraMap k Γ(redSub Z, ⊤) c) =
    (sndI Z W).appTop.hom (v : Γ(redSub W, ⊤))
  rw [h1, ← hc, h2]

variable {L : X.Modules} [IsInvertibleModule X L]

/-- **The core of P-8.7.7 (Steps 2–5)**: given the `Z`-side input (`H_Z` with section `s₀`, and a
subgroup `Γz ≤ Γ(T)ˣ` controlling ratios of sections with trace `H_Z ∩ Z`), every unit `σ` of
`k[Z∩W]` has a power in `k[Z]ˣ · Γz`. -/
theorem core {n r : ℕ} (h : Hr X k f n r) (hL : IsAmple X L) (hlift : ExistsLift h L hL)
    {H₀ : CodimOne X}
    (hH₀ : InQL L H₀) (S : Set X) (hS : S.Finite)
    (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z) (hW : IsClosed W ∧ IsIrreducible W)
    (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ))
    (hWdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim W ∨
      (topologicalKrullDim W = 1 ∧ IsHilbertian k))
    (hWc : GeomConn f W)
    (hlink : ∀ HZ HW : CodimOne X, saOf X HZ H₀ → saOf X HW H₀ → Disjoint (PD HZ) S →
      Disjoint (PD HW) S → IsLinked (saOf X) Z W HZ HW)
    (HZ : CodimOne X) (hHZsa : saOf X HZ H₀) (hdisjS : Disjoint (PD HZ) S)
    {a : ℕ} (ha : 0 < a) (s₀ : Γ(tensorPowModule X L (a : ℤ), ⊤)) (hs₀ : zeroSet L s₀ = PD HZ)
    (hdisjT : Disjoint (PD HZ) (Z ∩ W))
    (Γz : Subgroup Γ(interSch Z W, ⊤)ˣ)
    (hz : ∀ (m : ℕ) (s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)), zeroSet L s₁ ∩ Z = PD HZ ∩ Z →
      zeroSet L s₂ ∩ Z = PD HZ ∩ Z →
      ∃ u ∈ (unitsMap Z W (fstI Z W)).range ⊔ Γz, RatioT L Z W s₁ s₂ u)
    (σ : Γ(interSch Z W, ⊤)ˣ) :
    ∃ N : ℕ, 0 < N ∧ σ ^ N ∈ (unitsMap Z W (fstI Z W)).range ⊔ Γz := by
  haveI : IsProper f := h.np.isProper
  have hS'' : (S ∪ SigmaX W).Finite := hS.union (sigmaX_finite (f := f) W)
  have h₀T : Disjoint (zeroSet L s₀) (Z ∩ W) := hs₀ ▸ hdisjT
  obtain ⟨N, d, t, s₁, hpow, hratio, HW, hzero, hdisjW, hirr⟩ :=
    hlift (S ∪ SigmaX W) hS'' Z W hZ hW hdim W hW (sndI Z W)
      (snd_comp_eq Z W) hWdim ha s₀ h₀T σ
  have hd : d = a * N := hpow.degree_eq
  have hd0 : 0 < d := by rw [hd]; exact Nat.mul_pos ha hpow.pos
  have hInW : InQL L HW := ⟨d, hd0, s₁, hzero⟩
  have hsaW : saOf X HW H₀ := (sa_iff_inQL h.np L hL hH₀ HW).2 hInW
  obtain ⟨H, hsaH, hZH, hWH⟩ := hlink HZ HW hHZsa hsaW hdisjS
    (hdisjW.mono_right Set.subset_union_left)
  obtain ⟨e, he, s, hs⟩ := (sa_iff_inQL h.np L hL hH₀ H).1 (saOf_trans hsaH hHZsa)
  have hT' : Disjoint (PD HW) (Z ∩ W) := by
    have := disjoint_zeroSet_of_ratio L Z W hratio (hpow.zeroSet_eq ▸ h₀T)
    rwa [hzero] at this
  obtain ⟨d1, p1, hp1⟩ := exists_isPow t e he
  obtain ⟨d2, p2, hp2⟩ := exists_isPow s₁ e he
  obtain ⟨d3, p3, hp3⟩ := exists_isPow s d hd0
  have e2 : d1 = d2 := by rw [hp1.degree_eq, hp2.degree_eq]
  subst e2
  have e3 : d1 = d3 := by rw [hp3.degree_eq, hp1.degree_eq]; exact Nat.mul_comm _ _
  subst e3
  have z1 : zeroSet L p1 = PD HZ := by rw [hp1.zeroSet_eq, hpow.zeroSet_eq, hs₀]
  have z2 : zeroSet L p2 = PD HW := by rw [hp2.zeroSet_eq, hzero]
  have z3 : zeroSet L p3 = PD H := by rw [hp3.zeroSet_eq]; exact hs
  obtain ⟨u1, hu1, hr13⟩ := hz d1 p1 p3 (by rw [z1]) (by rw [z3, hZH])
  obtain ⟨v, hv⟩ := ratio_single_orbit L Z W h hL hZ hW hdim W hW
    (sndI Z W) (snd_comp_eq Z W) HW hirr
    (Set.disjoint_union_right.2 ⟨hdisjW.mono_right Set.subset_union_right, hT'⟩) d1 p2 p3
    (by rw [z2]) (by rw [z3, hWH])
  have hr12 := hratio.pow hp1 hp2
  have hr13' := hr12.trans hv
  have hp1T : Disjoint (zeroSet L p1) (Z ∩ W) := by rw [z1]; exact hdisjT
  have hu := ratio_unique L hZ.1 hW.1 p1 p3 hp1T hr13 hr13'
  refine ⟨N * e, Nat.mul_pos hpow.pos he, ?_⟩
  have hsnd := range_snd_le_range_fst (f := f) hZ hW hWc
  have h1 := Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_sup_left (hsnd ⟨v, rfl⟩))) hu1
  rw [pow_mul]
  convert h1 using 2
  rw [hu, inv_mul_cancel_left]

theorem wDim_of_hr {n r : ℕ} (h : Hr X k f n r) {W : Set X}
    (hWd : (r : WithBot ℕ∞) ≤ topologicalKrullDim W) :
    (2 : WithBot ℕ∞) ≤ topologicalKrullDim W ∨
      (topologicalKrullDim W = 1 ∧ IsHilbertian k) := by
  rcases h.adm with rfl | ⟨rfl, hk⟩
  · left; simpa using hWd
  · rcases two_le_or_eq_one (by simpa using hWd) with h2 | h1
    · exact Or.inl h2
    · exact Or.inr ⟨h1, hk⟩

/-- **P-8.7.7, `(1) ⇒` finite rank** (Steps 1–5), from the geometric leaves. -/
theorem cokerQRankFinite_aux {n r : ℕ} (h : Hr X k f n r) {H₀ : CodimOne X}
    (h₀ : saOf X H₀ H₀) (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hW : IsClosed W ∧ IsIrreducible W) (hWd : (r : WithBot ℕ∞) ≤ topologicalKrullDim W)
    (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ)) (hWc : GeomConn f W)
    (hF : FreeLinking (saOf X) H₀ Z W)
    (hlift : ∀ (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L), ExistsLift h L hL) :
    CokerQRankFinite (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom := by
  haveI : IsProper f := h.np.isProper
  obtain ⟨L, hLi, hL, hH₀⟩ := exists_ample_inQL h.np h₀
  haveI := hLi
  obtain ⟨S, hSfin, hSc, hlink⟩ := hF
  have hS' : (S ∪ SigmaX Z ∪ (Z ∩ W)).Finite :=
    (hSfin.union (sigmaX_finite (f := f) Z)).union (finite_inter (f := f) hZ.1 hW.1 hdim)
  obtain ⟨HZ, hHZ, hdisj⟩ := exists_inQL_avoiding h L hL _ hS'
  have hHZsa : saOf X HZ H₀ := (sa_iff_inQL h.np L hL hH₀ HZ).2 hHZ
  obtain ⟨a, ha, s₀, hs₀⟩ := hHZ
  have hdS : Disjoint (PD HZ) S := hdisj.mono_right
    (Set.subset_union_left.trans Set.subset_union_left)
  have hdT : Disjoint (PD HZ) (Z ∩ W) := hdisj.mono_right Set.subset_union_right
  have hdSig : Disjoint (PD HZ) (SigmaX Z ∪ (Z ∩ W)) :=
    Set.disjoint_union_right.2 ⟨hdisj.mono_right (Set.subset_union_right.trans
      Set.subset_union_left), hdT⟩
  obtain ⟨Γz, hFG, hz⟩ := zSide_group L Z W h hL hZ hW hdim HZ hdSig
  exact cokerQRankFinite_of_torsion_mod _ Γz hFG fun σ =>
    core h hL (hlift L hL) hH₀ S hSfin Z W hZ hW hdim (wDim_of_hr h hWd) hWc hlink HZ hHZsa hdS ha s₀ hs₀ hdT Γz
      hz σ

/-- **P-8.7.7, Step 6, number fields**: with `H_Z ∩ Z` irreducible, `Γ_Z` is trivial. -/
theorem cokerTorsion_aux [CharZero k] {n r : ℕ} (h : Hr X k f n r) (hk : Module.Finite ℚ k)
    {H₀ : CodimOne X} (h₀ : saOf X H₀ H₀) (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hW : IsClosed W ∧ IsIrreducible W) (hZd : (1 : WithBot ℕ∞) ≤ topologicalKrullDim Z)
    (hWd : (r : WithBot ℕ∞) ≤ topologicalKrullDim W)
    (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ)) (hWc : GeomConn f W)
    (hF : FreeLinking (saOf X) H₀ Z W)
    (hlift : ∀ (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L), ExistsLift h L hL) :
    CokerTorsion (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom := by
  haveI : IsProper f := h.np.isProper
  have hilb : IsHilbertian k := IsHilbertian.of_finite isHilbertian_rat
  obtain ⟨L, hLi, hL, hH₀⟩ := exists_ample_inQL h.np h₀
  haveI := hLi
  obtain ⟨S, hSfin, hSc, hlink⟩ := hF
  have hT : (Z ∩ W).Finite := finite_inter (f := f) hZ.1 hW.1 hdim
  have hS' : (S ∪ SigmaX Z ∪ (Z ∩ W)).Finite :=
    (hSfin.union (sigmaX_finite (f := f) Z)).union hT
  -- an initial section not vanishing on `T`
  obtain ⟨H', hH', hdH'⟩ := exists_inQL_avoiding h L hL _ hT
  obtain ⟨a, ha, s', hs'⟩ := hH'
  -- Step 1 for `Z`: a prime divisor `H_Z` with `H_Z ∩ Z` irreducible
  obtain ⟨N, d, t, s₁, hpow, hratio, HZ, hzero, hdisj, hirr⟩ :=
    hlift L hL _ hS' Z W hZ hW hdim Z hZ (fstI Z W) (fst_comp_eq Z W)
      (by
        rcases two_le_or_eq_one hZd with h2 | h1
        · exact Or.inl h2
        · exact Or.inr ⟨h1, hilb⟩) ha s' (by unfold zeroSet; rw [hs']; exact hdH') 1
  have hd0 : 0 < d := by rw [hpow.degree_eq]; exact Nat.mul_pos ha hpow.pos
  have hHZ : InQL L HZ := ⟨d, hd0, s₁, hzero⟩
  have hHZsa : saOf X HZ H₀ := (sa_iff_inQL h.np L hL hH₀ HZ).2 hHZ
  have hdS : Disjoint (PD HZ) S := hdisj.mono_right
    (Set.subset_union_left.trans Set.subset_union_left)
  have hdT : Disjoint (PD HZ) (Z ∩ W) := hdisj.mono_right Set.subset_union_right
  have hdSig : Disjoint (PD HZ) (SigmaX Z ∪ (Z ∩ W)) :=
    Set.disjoint_union_right.2 ⟨hdisj.mono_right (Set.subset_union_right.trans
      Set.subset_union_left), hdT⟩
  have hz : ∀ (m : ℕ) (s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)),
      zeroSet L s₁ ∩ Z = PD HZ ∩ Z → zeroSet L s₂ ∩ Z = PD HZ ∩ Z →
      ∃ u ∈ (unitsMap Z W (fstI Z W)).range ⊔ ⊥, RatioT L Z W s₁ s₂ u := by
    intro m s₁ s₂ h₁ h₂
    obtain ⟨v, hv⟩ := ratio_single_orbit L Z W h hL hZ hW hdim Z hZ (fstI Z W) (fst_comp_eq Z W)
      HZ hirr hdSig m s₁ s₂ h₁ h₂
    exact ⟨_, Subgroup.mem_sup_left ⟨v, rfl⟩, hv⟩
  intro σ
  obtain ⟨M, hM, hσ⟩ := core h hL (hlift L hL) hH₀ S hSfin Z W hZ hW hdim (wDim_of_hr h hWd) hWc hlink HZ
    hHZsa hdS hd0 s₁ hzero hdT ⊥ hz σ
  rw [sup_bot_eq] at hσ
  exact ⟨M, hM, hσ⟩

/-- **P-8.7.6, `(2) ⇒ (1)`, sections form**: if `k[Z∩W]ˣ/(k[Z]ˣ k[W]ˣ)` is torsion, then
`R^Z_{Z∩W}(H_Z, L) ∩ R^W_{Z∩W}(H_W, L) ≠ ∅` for prime divisors `H_Z, H_W ∈ |ℚL|` avoiding
`Z ∩ W`; from the leaves `mem_RZ_of_unit_smul`, `mem_RW_of_unit_smul`, `ratio_exists`,
`RatioT.pow`. -/
theorem nonempty_RZ_inter_RW (L : X.Modules) [IsInvertibleModule X L] (Z W : Set X)
    (hZ : IsClosed Z) (hW : IsClosed W) (hT : UnitsTorsionQuot Z W) (HZ HW : CodimOne X) (hHZ : InQL L HZ) (hHW : InQL L HW)
    (hdZ : Disjoint (PD HZ) (Z ∩ W)) (hdW : Disjoint (PD HW) (Z ∩ W)) :
    (RZ L Z W HZ ∩ RW L Z W HW).Nonempty := by
  obtain ⟨a, ha, sZ, hsZ⟩ := hHZ
  obtain ⟨b, hb, sW, hsW⟩ := hHW
  obtain ⟨d1, p1, hp1⟩ := exists_isPow sZ b hb
  obtain ⟨d2, p2, hp2⟩ := exists_isPow sW a ha
  have e12 : d1 = d2 := by rw [hp1.degree_eq, hp2.degree_eq]; exact Nat.mul_comm _ _
  subst e12
  have z1 : zeroSet L p1 = PD HZ := by rw [hp1.zeroSet_eq]; exact hsZ
  have z2 : zeroSet L p2 = PD HW := by rw [hp2.zeroSet_eq]; exact hsW
  obtain ⟨σ, hσ⟩ := ratio_exists L hZ hW p1 p2 (by rw [z1]; exact hdZ) (by rw [z2]; exact hdW)
  obtain ⟨N, hN, hmem⟩ := hT σ
  obtain ⟨x, ⟨uZ, rfl⟩, y, ⟨uW, rfl⟩, hxy⟩ := Subgroup.mem_sup.1 hmem
  obtain ⟨d3, q1, hq1⟩ := exists_isPow p1 N hN
  obtain ⟨d4, q2, hq2⟩ := exists_isPow p2 N hN
  have e34 : d3 = d4 := by rw [hq1.degree_eq, hq2.degree_eq]
  subst e34
  have hr := hσ.pow hq1 hq2
  have zq1 : zeroSet L q1 = PD HZ := by rw [hq1.zeroSet_eq, z1]
  have zq2 : zeroSet L q2 = PD HW := by rw [hq2.zeroSet_eq, z2]
  have hd3 : 0 < d3 := by
    rw [hq1.degree_eq, hp1.degree_eq]; exact Nat.mul_pos (Nat.mul_pos ha hb) hN
  refine ⟨⟨d3, (unitsMap Z W (fstI Z W) uZ : Γ(interSch Z W, ⊤)) • resT L Z W q1⟩,
    mem_RZ_of_unit_smul L Z W hZ d3 hd3 q1 HZ (by rw [zq1]) uZ, ?_⟩
  have := mem_RW_of_unit_smul L Z W hW d3 hd3 q2 HW (by rw [zq2]) uW⁻¹
  convert this using 2
  unfold RatioT at hr
  rw [hr, map_inv, smul_smul]
  congr 1
  have hxy' : unitsMap Z W (fstI Z W) uZ * unitsMap Z W (sndI Z W) uW = σ ^ N := hxy
  rw [← hxy', Units.val_mul, mul_left_comm, Units.inv_mul, mul_one]

end KLOS.Link.LP

end
