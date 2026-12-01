module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.LiftCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Transfer
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Restrict

set_option maxSynthPendingDepth 3

/-!
# Lifting a prime divisor of a closed subscheme `S ⊂ X`

Serre surjectivity gives a section `s₀` of `L^{⊗ a}` restricting to the given section `u` on `S`;
`core_bertini'` replaces `s₀` by `s₀ + u'` (`u'` vanishing on `S`) with irreducible zero locus;
this is a prime divisor `D' ~sa H` with `D' ∩ S = Z(u)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Bertini

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem resSec_eq_pullbackGlobalSections {C : Scheme.{u}} (j : C ⟶ X) (E : X.Modules)
    (t : Γ(E, ⊤)) : resSec j E t = pullbackGlobalSections j E t := by
  rw [← Stacks.AlgebraicGeometry.ChartBaseChange.pullbackSection_top_eq_pullbackGlobalSections j
    E le_top t]
  unfold Scheme.Modules.pullbackSection resSec Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection
  change _ = ConcreteCategory.hom (((Scheme.Modules.pullback j).obj E).val.map (𝟙 _)) _
  simp
  rfl

/-- On an irreducible variety of dimension `d + 1`, a point of coheight `1` has height `d`. -/
theorem height_eq_of_coheight_eq_one' {Y : Scheme.{u}} [IrreducibleSpace Y] {g : Y ⟶ Spec (.of k)}
    [LocallyOfFiniteType g] (d : ℕ) (hdY : topologicalKrullDim Y = ((d + 1 : ℕ) : WithBot ℕ∞))
    (x : Y) (hx : coheight x = 1) : height x = d := by
  have h := height_add_coheight_eq (f := g) x
  rw [hdY, hx] at h
  have h' : ((d + 1 : ℕ) : WithBot ℕ∞) = ((height x + 1 : ℕ∞) : WithBot ℕ∞) := by
    rw [h]; rfl
  have := WithBot.coe_injective h'
  have h2 : (height x + 1 : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := this.symm
  have hne : height x ≠ ⊤ := by
    intro h; rw [h] at h2; exact ENat.top_ne_coe (d + 1) (by exact_mod_cast h2)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn] at h2 ⊢
  norm_cast at h2 ⊢
  omega

/-- The preimage of the zero locus of `s` in `S` is the zero locus of its restriction. -/
theorem preimage_zeroLocus_eq {C : Scheme.{u}} (j : C ⟶ X) [IsClosedImmersion j] (E : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E] (t : Γ(E, ⊤)) :
    j ⁻¹' (Stacks.Chow.zeroSchemeOfSection X E t).support =
      (Stacks.Chow.zeroSchemeOfSection C ((Scheme.Modules.pullback j).obj E)
        (resSec j E t)).support := by
  rw [GProofs.zeroScheme_resSec j E t, Scheme.IdealSheafData.support_comap]
  rfl

theorem exists_lift_aux [CharZero k] (H : CodimOne X) (hH : IsAmpleDiv (primeDiv H))
    (e : ℕ) (he : 1 ≤ e) (hdX : topologicalKrullDim X = ((e + 2 : ℕ) : WithBot ℕ∞))
    (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hLa : Scheme.Modules.IsAmple X L) (m : ℕ) (hm : 1 ≤ m)
    (hL : HasDivClass L (m • primeDiv H)) (hX : NPVar X k f) (I : X.IdealSheafData)
    (hint : IsIntegral I.subscheme) (hdimS : topologicalKrullDim I.subscheme = ((2 : ℕ) : WithBot ℕ∞)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ a : ℕ, N₀ ≤ a → ∀ (G : I.subscheme), coheight G = 1 →
      ∀ u : Γ((Scheme.Modules.pullback I.subschemeι).obj (Nt L a), ⊤),
      (Stacks.Chow.zeroSchemeOfSection I.subscheme _ u).support = closure {G} →
      ∃ D' : CodimOne X, LinSimilarAmple (primeDiv D') (primeDiv H) ∧
        closure {D'.1} ∩ Set.range I.subschemeι = I.subschemeι '' closure {G} := by
  haveI : IsReduced I.subscheme := inferInstance
  haveI : IsIntegral I.subscheme := hint
  haveI : IsLocallyNoetherian I.subscheme := isLocallyNoetherian_of_isClosedImmersion I.subschemeι
  obtain ⟨Ms, hMs⟩ := KLOS.Serre.exists_surjective_resSec f L hLa I
  obtain ⟨Mg, hMg⟩ := GProofs.IrredLift.exists_vanishing_generated (f := f) L hLa I
  have hne : (I.support : Set X) ≠ Set.univ := by
    intro hu
    have hrange : Set.range I.subschemeι = Set.univ := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hu
    have hhom : IsHomeomorph I.subschemeι :=
      isHomeomorph_iff_isEmbedding_surjective.mpr
        ⟨I.subschemeι.isEmbedding, Set.range_eq_univ.mp hrange⟩
    have h := IsHomeomorph.topologicalKrullDim_eq I.subschemeι hhom
    rw [hdimS, hdX] at h
    have h' := WithBot.coe_injective h
    have h'' : (2 : ℕ∞) = ((e + 2 : ℕ) : ℕ∞) := by exact_mod_cast h'
    have : 2 = e + 2 := by exact_mod_cast h''
    omega
  have h2 : ((2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    rw [hdX]; exact_mod_cast (by omega : 2 ≤ e + 2)
  obtain ⟨Mi, hMi⟩ := GProofs.IrredLift.exists_vanishing_imageDimGE' (f := f) L h2 hLa I hne
  refine ⟨max (max (max Ms Mg) Mi) 1, le_max_right _ _, fun a ha G hG u hu => ?_⟩
  have haMs : Ms ≤ a := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) ha
  have haMg : Mg ≤ a := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) ha
  have haMi : Mi ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  haveI hNinv : Stacks.Ample.IsInvertibleModule X (Nt L a) :=
    Stacks.SheafOfModules.Invertible.tensorPower_isInvertible _ _ _ _
  haveI := GProofs.IrredLift.finiteDimensional_globalSections (f := f) (Nt L a)
  haveI : CharZero k := hX.charZero
  obtain ⟨s₀', hs₀'⟩ := hMs a haMs u
  let s₀ : Γ(Nt L a, ⊤) := s₀'
  have hs₀ : resSec I.subschemeι (Nt L a) s₀ = u := hs₀'
  have hpre : I.subschemeι ⁻¹' (Stacks.Chow.zeroSchemeOfSection X (Nt L a) s₀).support =
      closure {G} := by
    rw [preimage_zeroLocus_eq, hs₀]; exact hu
  -- geometry of `G`
  haveI : IrreducibleSpace I.subscheme := inferInstance
  haveI : LocallyOfFiniteType (I.subschemeι ≫ f) := inferInstance
  have hdimS' : topologicalKrullDim I.subscheme = ((1 + 1 : ℕ) : WithBot ℕ∞) := hdimS
  have hGh : height G = 1 := by
    have := height_eq_of_coheight_eq_one' (g := I.subschemeι ≫ f) 1 hdimS' G hG
    simpa using this
  have hmob : ∀ y : CodimOne X, y.1 ∈ (I.support : Set X) →
      y.1 ∉ KLOS.Bertini.zeroLocus (Nt L a) s₀ := by
    intro y hy hyz
    obtain ⟨y', hy'⟩ : y.1 ∈ Set.range I.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hy
    have hy'G : y' ∈ closure {G} := by
      have h3 : I.subschemeι y' ∈ (Stacks.Chow.zeroSchemeOfSection X (Nt L a) s₀).support := by
        rw [hy']; exact hyz
      have h4 : y' ∈ I.subschemeι ⁻¹'
          ((Stacks.Chow.zeroSchemeOfSection X (Nt L a) s₀).support : Set X) := h3
      rwa [hpre] at h4
    have hle : y' ≤ G := Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 hy'G)
    have h1 : height y' ≤ 1 := hGh ▸ Order.height_mono hle
    have h2 : height y.1 = e + 1 := by
      have := height_eq_of_coheight_eq_one hX (e + 1) (by rw [hdX]) y.1 y.2
      exact_mod_cast this
    rw [← hy', height_map] at h2
    rw [h2] at h1
    have : (e + 1 : ℕ∞) ≤ 1 := h1
    have : e + 1 ≤ 1 := by exact_mod_cast this
    omega
  have hT : ∃ x ∈ (I.support : Set X), x ∉ KLOS.Bertini.zeroLocus (Nt L a) s₀ := by
    refine ⟨I.subschemeι (genericPoint I.subscheme), ?_, fun hz => ?_⟩
    · rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨_, rfl⟩
    · have : genericPoint I.subscheme ∈ closure {G} := by
        rw [← hpre]; exact hz
      have h1 : G ⤳ genericPoint I.subscheme := specializes_iff_mem_closure.2 this
      have h3 : G = genericPoint I.subscheme := (h1.antisymm (genericPoint_specializes _)).eq
      have h4 : coheight (genericPoint I.subscheme) = 0 :=
        Order.coheight_eq_zero.2 fun b _ => genericPoint_specializes b
      rw [h3, h4] at hG
      exact zero_ne_one hG
  obtain ⟨u', hu'mem, hu'⟩ := GProofs.IrredLift.core_bertini' (f := f) (Nt L a) I
    (fun x hx => hMg a haMg x hx) (hMi a haMi) s₀ hmob hT
  set t' : Γ(Nt L a, ⊤) := s₀ + KLOS.Link.Lift.secA (f := f) u' with ht'
  have hu'0 : pullbackGlobalSections I.subschemeι (Nt L a) (KLOS.Link.Lift.secA (f := f) u') = 0 :=
    (GProofs.IrredLift.mem_Vvan_iff I (Nt L a) u').1 hu'mem
  have hres : resSec I.subschemeι (Nt L a) t' = u := by
    rw [resSec_eq_pullbackGlobalSections, ht', map_add, hu'0, add_zero,
      ← resSec_eq_pullbackGlobalSections]
    exact hs₀
  have hcl_ne : closure ({G} : Set I.subscheme) ≠ Set.univ := by
    intro h
    have := GProofs.IrredLift.coheight_eq_zero_of_closure_eq_univ h
    rw [hG] at this
    exact one_ne_zero this
  have ht'0 : t' ≠ 0 := by
    intro h0
    rw [h0] at hres
    have hu0 : u = 0 := by
      rw [← hres, resSec_eq_pullbackGlobalSections, map_zero]
    have hbot : Stacks.Chow.zeroSchemeOfSection I.subscheme
        ((Scheme.Modules.pullback I.subschemeι).obj (Nt L a)) 0 = ⊥ :=
      Stacks.Divisors.zeroScheme_zero_eq_bot _
    rw [hu0, hbot] at hu
    apply hcl_ne
    rw [← hu]
    simp
  have hzl : zeroSetOf (Nt L a) t' = KLOS.Bertini.zeroLocus (Nt L a) t' :=
    Link.Lift.compl_nonvanishingLocus_eq (Nt L a) t'
  have hirr' : IsIrreducible (zeroSetOf (Nt L a) t') := by rw [hzl]; exact hu'
  obtain ⟨D', hD', hsim⟩ := exists_prime_of_irreducible_zero hX H hH L hLa m hm hL a ha1 t' ht'0 hirr'
  refine ⟨D', hsim, ?_⟩
  have hpre' : I.subschemeι ⁻¹' (KLOS.Bertini.zeroLocus (Nt L a) t') = closure {G} := by
    show I.subschemeι ⁻¹' ((Stacks.Chow.zeroSchemeOfSection X (Nt L a) t').support : Set X) = _
    rw [preimage_zeroLocus_eq, hres]; exact hu
  have hD'z : closure {D'.1} = KLOS.Bertini.zeroLocus (Nt L a) t' := hD'.symm.trans hzl
  rw [hD'z]
  ext x
  constructor
  · rintro ⟨hx, y, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rw [← hpre']; exact hx
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, y, rfl⟩
    rw [← hpre'] at hy; exact hy
