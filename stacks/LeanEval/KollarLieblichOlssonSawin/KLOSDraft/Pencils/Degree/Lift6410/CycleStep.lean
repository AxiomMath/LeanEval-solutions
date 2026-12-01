module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CartierRestriction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RestrictionMixed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CycleStepHeight
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CycleStepSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CycleStepVertical
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Misc

set_option maxSynthPendingDepth 3

/-!
# Decomposition of `CC.cycle_step` (book 6.4.10)

Sorried sub-lemmas (all EXTERNAL / standard algebraic geometry), from which `cycle_step_of_parts`
(in this file) derives the one-step statement:

* `exists_good_section` (i)+(iii): for `L` ample there are `n > 0` and `σ ∈ Γ(L^n)` not vanishing at
  `z`, at the generic points of the components of `Z ∩ B` and such that no component of `Z ∩ V(σ)`
  lies in a member of `𝒟` (a general section of `L^n` avoids finitely many points by global
  generation + infinite field; it avoids the one-parameter family of vertical divisors of `Z`
  since the sections vanishing on a fixed such `W_λ` have codimension `≥ 2` in `Γ(L^n)` for `n ≫ 0`).
* `interCompsI_height` (Krull's principal ideal theorem + catenarity of varieties).
* `interCompsI_gp_B`: `W ∩ B` has codimension `≥ 2` in `W`.
* `interCompsI_finite` (Noetherian space).
* `restriction_formula_mixed` (ii): the mixed version of `CR.restriction_formula`, with the
  homogeneity `(L^n · N · L^{s-1} · Z) = n (N · L^s · Z)` of the intersection number built in.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.CS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- The points of `closure {z} ∩ B` of height `s - 1` (generic points of the top-dimensional
components of `Z ∩ B`, which has dimension `≤ s - 1`); there are finitely many. -/
def bComps (B : Set X) (z : X) (s : ℕ) : Set X :=
  {t | t ∈ closure ({z} : Set X) ∩ B ∧ height t + 1 = (s : ℕ∞)}

/-- The `n`-th tensor power of `L`, bundled. -/
def powMod (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℕ) : InvMod X :=
  ⟨Stacks.Ample.tensorPowModule X L (n : ℤ)⟩

/-- `bComps B z s` is finite: its points are generic points of components of the closed set
`closure {z} ∩ B` (a Noetherian space has finitely many). -/
theorem bComps_finite (hX : NPVar X k f) (B : Set X) (hBc : IsClosed B) (s : ℕ) (z : X)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hzB : ∀ b ∈ closure {z} ∩ B, ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b) :
    (bComps B z s).Finite := by
  haveI := noeth' f
  refine (KLOS.Bertini.S16.finite_maximal_points (closure ({z} : Set X) ∩ B)
    (isClosed_closure.inter hBc)).subset ?_
  rintro t ⟨htS, hth⟩
  refine ⟨htS, fun w' hw' htw' => ?_⟩
  by_contra hne
  have hlt : t < w' := lt_of_le_not_ge (show t ≤ w' from specializes_iff_mem_closure.2 htw')
    (fun h => hne (((specializes_iff_mem_closure.2 htw').antisymm
      (show t ⤳ w' from h)).eq))
  have h1 := height_add_two_le B s z hz hzB w' hw'
  obtain ⟨nt, hnt⟩ := ENat.ne_top_iff_exists.1 (show height t ≠ ⊤ by
    intro h; rw [h] at hth; simp at hth)
  have hwlt : height t < height w' := Order.height_strictMono hlt (by rw [← hnt]; exact ENat.coe_lt_top _)
  have h2 : height t + 1 ≤ height w' := Order.add_one_le_of_lt hwlt
  have h3 : height t + 1 + 2 ≤ ((s + 1 : ℕ) : ℕ∞) := le_trans (add_le_add_left h2 2) (by
    rw [add_comm (height w') 2] at *; exact (by simpa [add_comm] using h1))
  rw [hth] at h3
  have : (s : ℕ∞) + 2 ≤ s + 1 := by simpa using h3
  have : s + 2 ≤ s + 1 := by exact_mod_cast this
  omega

/-- (E1) **Bertini irreducibility** (book 10.1.15): for `Y = closure {z}` of dimension `≥ 2`,
`L` ample and `n ≫ 0`, a general section `σ` of `L^n` has `Y ∩ V(σ)` irreducible
(`isGeneral_irreducible_of_dim`; `Y` need not be geometrically irreducible). -/
theorem isGeneral_irreducible_section (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (s : ℕ) (hs : 1 ≤ s) (z : X)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞)) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n →
      haveI : FiniteDimensional k (KLOS.Bertini.Step.VS f L (∅ : Set X) n) :=
        Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L n
      KLOS.Bertini.IsGeneral (k := k) (V := KLOS.Bertini.Step.VS f L (∅ : Set X) n)
        (fun σ => IsIrreducible (closure ({z} : Set X) ∩
          KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X L n) (KLOS.Bertini.sec σ))) := by
  haveI := hX.charZero
  refine isGeneral_irreducible_of_dim (f := f) L ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL)
    z ?_
  rw [KLOS.DegFacts.dim_closure_eq_height, hz]
  exact (WithBot.coe_le_coe.2 (by exact_mod_cast (by omega : 2 ≤ s + 1) :
    (2 : ℕ∞) ≤ ((s + 1 : ℕ) : ℕ∞)) : ((2 : ℕ∞) : WithBot ℕ∞) ≤ _)

/-- (E2; ampleness) A section `σ` of `L^n` (`n > 0`, `L` ample) that does not vanish at `w'` of
positive height `s` has a zero on `closure {w'}`.  Proof: otherwise `Z ∩ V(σ)` is empty for
`Z = closure {w'}`, so the restriction formula gives `(L^n · L^{s-1} · Z) = 0`, whereas
`(L^n · L^{s-1} · Z) = n · deg_L(Z) > 0` (positivity of an ample degree). -/
theorem exists_zero_on_closure (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (n : ℕ) (hn : 0 < n)
    (σ : Γ(Stacks.Ample.tensorPowModule X L (n : ℤ), ⊤)) (s : ℕ) (hs : 1 ≤ s) (w' : X)
    (hw' : height w' = (s : ℕ∞))
    (hσ : w' ∉ ((Stacks.Chow.zeroSchemeOfSection X (Stacks.Ample.tensorPowModule X L (n : ℤ)) σ).support : Set X)) :
    ∃ u ∈ closure ({w'} : Set X),
      u ∈ ((Stacks.Chow.zeroSchemeOfSection X (Stacks.Ample.tensorPowModule X L (n : ℤ)) σ).support : Set X) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  have hz : height w' = ((r + 1 : ℕ) : ℕ∞) := hw'
  have hempty : CR.interCompsI (Stacks.Chow.zeroSchemeOfSection X (powMod L n).M σ) w' = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hw
    have := hw.1.2 (subset_closure rfl)
    exact hcon w this.1 this.2
  have hrf := CR.restriction_formula (k := k) (f := f) (powMod L n) σ L r w' hz hσ
  rw [hempty] at hrf
  simp only [finsum_mem_empty] at hrf
  -- homogeneity in the first slot
  have hd := CR.Rf.dim_integralComponentAt w' r hz
  have hd' : topologicalKrullDim (Stacks.Chow.integralComponentAt w').subscheme ≤
      ((r + 1 : ℕ) : WithBot ℕ∞) := hd.le
  let G : Fin (r + 1) → X.Modules := fun _ => L
  haveI hG : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (G j) := fun _ => inferInstance
  have hmul := intersectionNumber_update_tensorPower k f
    (Stacks.Chow.integralComponentAt w').subschemeι (r + 1) hd' G 0 n
  haveI hU : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Function.update G 0 (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
        X.ringCatSheaf.2 (G 0) (n : ℤ)) q) := isInvertible_update G 0 _
  haveI hF : ∀ j : Fin (r + 1), SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((fun j : Fin (r + 1) => if (j : ℕ) = 0 then (powMod L n).M else L) j) := by
    intro j; dsimp only; split_ifs <;> infer_instance
  have e2 : intersectionNumber k f (Stacks.Chow.integralComponentAt w').subschemeι (r + 1) hd'
      (fun j : Fin (r + 1) => if (j : ℕ) = 0 then (powMod L n).M else L) =
      intersectionNumber k f (Stacks.Chow.integralComponentAt w').subschemeι (r + 1) hd'
        (Function.update G 0 (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
          X.ringCatSheaf.2 (G 0) (n : ℤ))) := by
    refine intersectionNumber_eq_of_forall_iso k f _ (r + 1) hd' _ _ (fun q => ?_)
    by_cases hq : q = 0
    · subst hq
      exact ⟨(Stacks.PowerFamilyBridge.tensorPowerModuleIso X L (n : ℤ)).symm ≪≫
        eqToIso (Function.update_self (0 : Fin (r + 1))
          (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 (G 0) (n : ℤ))
          G).symm⟩
    · exact ⟨eqToIso (by
        have : (q : ℕ) ≠ 0 := fun h => hq (Fin.ext h)
        have h1 := Function.update_of_ne hq (Stacks.SheafOfModules.Invertible.tensorPower
          X.presheaf X.ringCatSheaf.2 (G 0) (n : ℤ)) G
        rw [h1]
        simp [G, this])⟩
  have hmd : mixedDeg k f (powMod L n).M L w' r =
      intersectionNumber k f (Stacks.Chow.integralComponentAt w').subschemeι (r + 1) hd'
        (fun j : Fin (r + 1) => if (j : ℕ) = 0 then (powMod L n).M else L) := by
    unfold mixedDeg; rw [dif_pos hd']
  haveI hFL : ∀ j : Fin (r + 1), SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((fun j : Fin (r + 1) => if (j : ℕ) = 0 then L else L) j) := by
    intro j; dsimp only; split_ifs <;> infer_instance
  have hmdL : mixedDeg k f L L w' r =
      intersectionNumber k f (Stacks.Chow.integralComponentAt w').subschemeι (r + 1) hd' G := by
    unfold mixedDeg; rw [dif_pos hd']
    refine intersectionNumber_eq_of_forall_iso k f _ (r + 1) hd' _ _ (fun q => ⟨eqToIso ?_⟩)
    by_cases hq : (q : ℕ) = 0 <;> simp [G, hq]
  have hint : mixedDeg k f (powMod L n).M L w' r = (n : ℤ) * mixedDeg k f L L w' r := by
    rw [hmd, e2, hmul, hmdL]
  have hself : mixedDeg k f L L w' r = cycleDegree k f L w' := mixedDeg_self L w' r hz
  have hpos := DegFacts.cycleDegree_pos' hX L hL w'
  rw [hint, hself] at hrf
  have : (0 : ℝ) < (n : ℝ) * (cycleDegree k f L w' : ℝ) := by
    have : (0 : ℝ) < (cycleDegree k f L w' : ℝ) := by exact_mod_cast hpos
    positivity
  push_cast at hrf
  linarith

/-- A general section of `L^n` (`n ≫ 0`) avoids any finite set of points. -/
theorem isGeneral_avoid_finite (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (T : Set X) (hT : T.Finite) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n →
      haveI : FiniteDimensional k (KLOS.Bertini.Step.VS f L (∅ : Set X) n) :=
        Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L n
      KLOS.Bertini.IsGeneral (k := k) (V := KLOS.Bertini.Step.VS f L (∅ : Set X) n)
        (fun σ => ∀ t ∈ T, t ∉ KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X L n)
          (KLOS.Bertini.sec σ)) := by
  classical
  have hnz : ∀ x : X, ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n →
      haveI : FiniteDimensional k (KLOS.Bertini.Step.VS f L (∅ : Set X) n) :=
        Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L n
      KLOS.Bertini.IsGeneral (k := k) (V := KLOS.Bertini.Step.VS f L (∅ : Set X) n)
        (fun σ => x ∉ KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X L n) (KLOS.Bertini.sec σ)) :=
    fun x => isGeneral_nonvanishing (f := f) L ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL) x
  choose N hN using hnz
  haveI : Finite T := hT.to_subtype
  haveI := Fintype.ofFinite T
  refine ⟨∑ t : T, |N t.1|, fun n hn => ?_⟩
  haveI : FiniteDimensional k (KLOS.Bertini.Step.VS f L (∅ : Set X) n) :=
    Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L n
  have hle : ∀ t : T, N t.1 ≤ n := fun t => by
    have h1 : |N t.1| ≤ ∑ t : T, |N t.1| :=
      Finset.single_le_sum (f := fun t : T => |N t.1|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
    exact (le_abs_self _).trans (h1.trans hn)
  have hG := KLOS.Bertini.IsGeneral.forall_finite (k := k)
    (V := KLOS.Bertini.Step.VS f L (∅ : Set X) n) (ι := T)
    (P := fun t σ => t.1 ∉ KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X L n) (KLOS.Bertini.sec σ))
    (fun t => hN t.1 n (hle t))
  exact hG.mono fun σ h t ht => h ⟨t, ht⟩

/-- (iii) **Good sections are general.**  For `n ≫ 0`, a general section `σ` of `L^n` does not
vanish at `z` nor at the points of `bComps B z s`, and no component of `Z ∩ V(σ)` lies in a member
of `𝒟` (`vertical_free`, from Bertini irreducibility `isGeneral_irreducible_section` and the
ampleness fact `exists_zero_on_closure`). -/
theorem isGeneral_good (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟)
    (B : Set X) (hB : IsTPencilWith 𝒟 B) (s : ℕ) (hs : 1 ≤ s) (z : X)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞)) (hzD : ∀ D ∈ 𝒟, z ∉ tSupp D)
    (hzB : ∀ b ∈ closure {z} ∩ B, ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n →
      haveI : FiniteDimensional k (KLOS.Bertini.Step.VS f L (∅ : Set X) n) :=
        Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L n
      KLOS.Bertini.IsGeneral (k := k) (V := KLOS.Bertini.Step.VS f L (∅ : Set X) n)
        (fun σ => (∀ t ∈ insert z (bComps B z s), t ∉ KLOS.Bertini.zeroLocus
            (Stacks.Ample.tensorPowModule X L n) (KLOS.Bertini.sec σ)) ∧
          ∀ w ∈ CR.interCompsI (Stacks.Chow.zeroSchemeOfSection X
            (Stacks.Ample.tensorPowModule X L n) (KLOS.Bertini.sec σ)) z,
            ∀ D ∈ 𝒟, w ∉ tSupp D) := by
  classical
  have hfin := bComps_finite hX B hB.codimTwo.1 s z hz hzB
  obtain ⟨n1, h1⟩ := isGeneral_avoid_finite (f := f) L hL (insert z (bComps B z s)) (hfin.insert z)
  obtain ⟨n2, h2⟩ := isGeneral_irreducible_section hX L hL s hs z hz
  refine ⟨max (max n1 n2) 1, fun n hn => ?_⟩
  haveI : FiniteDimensional k (KLOS.Bertini.Step.VS f L (∅ : Set X) n) :=
    Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L n
  have hn1 : n1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n2 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 1 ≤ n := (le_max_right _ _).trans hn
  refine ((h1 n hn1).and (h2 n hn2)).mono fun σ ⟨ha, hb⟩ => ⟨ha, ?_⟩
  lift n to ℕ using (by omega)
  have hnpos : 0 < n := by omega
  have hbσ : ∀ t ∈ closure ({z} : Set X) ∩ B, height t + 1 = (s : ℕ∞) →
      t ∉ ((Stacks.Chow.zeroSchemeOfSection X (powMod L n).M (KLOS.Bertini.sec σ)).support : Set X) :=
    fun t ht hh => ha t (Set.mem_insert_of_mem _ ⟨ht, hh⟩)
  exact vertical_free hX 𝒟 hQ B hB s hs z hz hzD hzB (powMod L n) (KLOS.Bertini.sec σ) hbσ hb
    (fun w' hw'h hw'V => exists_zero_on_closure hX L hL n hnpos _ s hs w' hw'h hw'V)

/-- (i)+(iii) A good section of a large power of an ample `L`: a general section of `L^n` for
`n ≫ 0` avoids the finitely many points `z`, `bComps B z s`, and no component of `Z ∩ V(σ)` lies
in a member of `𝒟`. -/
theorem exists_good_section (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟)
    (B : Set X) (hB : IsTPencilWith 𝒟 B) (s : ℕ) (hs : 1 ≤ s) (z : X)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞)) (hzD : ∀ D ∈ 𝒟, z ∉ tSupp D)
    (hzB : ∀ b ∈ closure {z} ∩ B, ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b) :
    ∃ (n : ℕ) (σ : Γ((powMod L n).M, ⊤)), 0 < n ∧
      z ∉ ((Stacks.Chow.zeroSchemeOfSection X (powMod L n).M σ).support : Set X) ∧
      (∀ t ∈ bComps B z s,
        t ∉ ((Stacks.Chow.zeroSchemeOfSection X (powMod L n).M σ).support : Set X)) ∧
      ∀ w ∈ CR.interCompsI (Stacks.Chow.zeroSchemeOfSection X (powMod L n).M σ) z,
        ∀ D ∈ 𝒟, w ∉ tSupp D := by
  classical
  haveI := hX.charZero
  haveI : Infinite k := inferInstance
  obtain ⟨n₀, hn₀⟩ := isGeneral_good hX L hL 𝒟 hQ B hB s hs z hz hzD hzB
  let n : ℕ := (max n₀ 1).toNat
  have hn : max n₀ 1 ≤ (n : ℤ) := by simp only [n]; omega
  haveI : FiniteDimensional k (KLOS.Bertini.Step.VS f L (∅ : Set X) (n : ℤ)) :=
    Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L (n : ℤ)
  obtain ⟨σ, hσ1, hσ2⟩ := (hn₀ (n : ℤ) ((le_max_left _ _).trans hn)).exists
  refine ⟨n, KLOS.Bertini.sec σ, by have := (le_max_right n₀ 1).trans hn; omega, ?_, ?_, hσ2⟩
  · exact hσ1 z (Set.mem_insert _ _)
  · intro t ht
    exact hσ1 t (Set.mem_insert_of_mem _ ht)

/-- `W ∩ B` has codimension `≥ 2` in `W` for the components `W` of `Z ∩ V(σ)`, when `σ`
avoids the points of `Z ∩ B` of height `s - 1`. -/
theorem interCompsI_gp_B (hX : NPVar X k f) (B : Set X) (s : ℕ) (hs : 1 ≤ s) (z : X)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hzB : ∀ b ∈ closure {z} ∩ B, ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b)
    (N : InvMod X) (σ : Γ(N.M, ⊤))
    (hzσ : z ∉ ((Stacks.Chow.zeroSchemeOfSection X N.M σ).support : Set X))
    (hbσ : ∀ t ∈ bComps B z s,
      t ∉ ((Stacks.Chow.zeroSchemeOfSection X N.M σ).support : Set X)) :
    ∀ w ∈ CR.interCompsI (Stacks.Chow.zeroSchemeOfSection X N.M σ) z,
      ∀ b ∈ closure {w} ∩ B, ∃ w' : X, w ⤳ w' ∧ w' ⤳ b ∧ w' ≠ w ∧ w' ≠ b := by
  intro w hw b hb
  have hwht : height w = (s : ℕ∞) :=
    interCompsI_height (f := f) _ s z hz hzσ ⟨N, σ, rfl⟩ w hw
  have hwz := hw.1.2
  have hbs : b ∈ closure ({z} : Set X) ∩
      ((Stacks.Chow.zeroSchemeOfSection X N.M σ).support : Set X) := hwz hb.1
  obtain ⟨v, hzv, hvb, hvz, hvb'⟩ := hzB b ⟨hbs.1, hb.2⟩
  have h1 : v < z := lt_of_le_not_ge (show v ≤ z from hzv)
    (fun h => hvz ((hzv.antisymm (show v ⤳ z from h)).symm.eq))
  have h2 : b < v := lt_of_le_not_ge (show b ≤ v from hvb)
    (fun h => hvb' ((show v ⤳ b from hvb).antisymm (show b ⤳ v from h)).eq)
  have hzlt : height z < ⊤ := by rw [hz]; exact ENat.coe_lt_top _
  have hvlt : height v < ⊤ := lt_of_le_of_lt (Order.height_mono h1.le) hzlt
  have hblt : height b < ⊤ := lt_of_le_of_lt (Order.height_mono h2.le) hvlt
  have e1 : height v < height z := Order.height_strictMono h1 hvlt
  have e2 : height b < height v := Order.height_strictMono h2 hblt
  have e3 : height b + 2 ≤ height z := by
    have a1 : height b + 1 ≤ height v := Order.add_one_le_of_lt e2
    have a2 : height v + 1 ≤ height z := Order.add_one_le_of_lt e1
    calc height b + 2 = (height b + 1) + 1 := by rw [add_assoc]; rfl
      _ ≤ height v + 1 := add_le_add_left a1 _
      _ ≤ height z := a2
  rw [hz] at e3
  have e4 : height b + 2 ≤ (s : ℕ∞) := by
    by_contra hlt
    push Not at hlt
    have hb1 : height b + 1 = (s : ℕ∞) := by
      obtain ⟨nb, hnb⟩ := ENat.ne_top_iff_exists.1 hblt.ne
      rw [← hnb] at e3 hlt ⊢
      have : nb + 2 ≤ s + 1 := by exact_mod_cast e3
      have : (s : ℕ∞) < nb + 2 := hlt
      have : s < nb + 2 := by exact_mod_cast this
      have : nb + 1 = s := by omega
      exact_mod_cast this
    exact hbσ b ⟨⟨hbs.1, hb.2⟩, hb1⟩ hbs.2
  have hwb : w ⤳ b := specializes_iff_mem_closure.2 hb.1
  exact exists_between (f := f) b w hwb (by rw [hwht]; exact e4) (by rw [hwht]; exact ENat.coe_ne_top _)

/-- Finitely many components of `Z ∩ V(I)`. -/
theorem interCompsI_finite (hX : NPVar X k f) (I : X.IdealSheafData) (z : X) :
    (CR.interCompsI I z).Finite := by
  haveI := noeth' f
  exact finite_aux _ ((isClosed_closure).inter I.support.isClosed)

/-- (ii, proved) mixed restriction formula for a section of `L^n`:
`n (N · L^s · Z) = Σ_w length(𝒪_{Z,w}/σ) (N · L^{s-1} · W)`.  Derived from the generalisation of
`CR.restriction_formula` to `(M · N · L^{s-1} · Z)` and `intersectionNumber_tensorPowers`. -/
theorem restriction_formula_mixed (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℕ)
    (σ : Γ((powMod L n).M, ⊤)) (s : ℕ) (hs : 1 ≤ s) (z : X)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hzσ : z ∉ ((Stacks.Chow.zeroSchemeOfSection X (powMod L n).M σ).support : Set X))
    (N : InvMod X) :
    (n : ℝ) * (mixedDeg k f N.M L z s : ℝ) =
      ∑ᶠ w ∈ CR.interCompsI (Stacks.Chow.zeroSchemeOfSection X (powMod L n).M σ) z,
        ((CR.restrLen (Stacks.Chow.zeroSchemeOfSection X (powMod L n).M σ)
          (Stacks.Chow.integralComponentAt z) w).toNat : ℝ) *
          (mixedDeg k f N.M L w (s - 1) : ℝ) := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  have hs' : r + 1 - 1 = r := rfl
  let T : Fin (r + 1) → X.Modules := fun j => if (j : ℕ) = 0 then N.M else L
  haveI hT : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (T j) := by
    intro j; dsimp only [T]; split_ifs <;> infer_instance
  obtain ⟨hd, hmix⟩ := CR.Rf.mixed_formula (k := k) (f := f) (powMod L n).M σ z r T hz hzσ
  have hdim := CR.Rf.dim_integralComponentAt z (r + 1) hz
  -- homogeneity and symmetry
  let G : Fin (r + 2) → X.Modules := Fin.cons (α := fun _ => X.Modules) L T
  haveI hG : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (G j) :=
    fun j => P648.Step.finCons_inv' L T j
  have hperm := intersectionNumber_comp_perm k f (Stacks.Chow.integralComponentAt z).subschemeι
    (r + 2) hd G (Equiv.swap 0 1)
  have hmul := intersectionNumber_update_tensorPower k f
    (Stacks.Chow.integralComponentAt z).subschemeι (r + 2) hd G 0 n
  haveI hU : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Function.update G 0 (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
        X.ringCatSheaf.2 (G 0) (n : ℤ)) q) := isInvertible_update G 0 _
  haveI hF : ∀ j : Fin (r + 2), SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((fun j : Fin (r + 1 + 1) => if (j : ℕ) = 0 then N.M else L) j) := by
    intro j; dsimp only; split_ifs <;> infer_instance
  have e1 : intersectionNumber k f (Stacks.Chow.integralComponentAt z).subschemeι (r + 2) hd
      (fun j : Fin (r + 1 + 1) => if (j : ℕ) = 0 then N.M else L) =
      intersectionNumber k f (Stacks.Chow.integralComponentAt z).subschemeι (r + 2) hd
        (fun j => G (Equiv.swap 0 1 j)) := by
    refine intersectionNumber_eq_of_forall_iso k f _ (r + 2) hd _ _ (fun q => ⟨eqToIso ?_⟩)
    refine Fin.cases ?_ (fun q' => ?_) q
    · simp [G, T]
    · refine Fin.cases ?_ (fun q'' => ?_) q'
      · simp [G, T]
      · have h1 : (Equiv.swap (0 : Fin (r + 2)) 1) q''.succ.succ = q''.succ.succ :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (fun h => Fin.succ_ne_zero q'' (Fin.succ_injective _ (by simpa using h)))
        rw [h1]; simp [G, T]
  have e2 : intersectionNumber k f (Stacks.Chow.integralComponentAt z).subschemeι (r + 2) hd
      (Fin.cons (α := fun _ => X.Modules) (powMod L n).M T) =
      intersectionNumber k f (Stacks.Chow.integralComponentAt z).subschemeι (r + 2) hd
        (Function.update G 0 (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
          X.ringCatSheaf.2 (G 0) (n : ℤ))) := by
    refine intersectionNumber_eq_of_forall_iso k f _ (r + 2) hd _ _ (fun q => ?_)
    refine Fin.cases ?_ (fun q' => ?_) q
    · exact ⟨(Stacks.PowerFamilyBridge.tensorPowerModuleIso X L (n : ℤ)).symm ≪≫
        eqToIso (Function.update_self (0 : Fin (r + 2))
          (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 (G 0) (n : ℤ))
          G).symm⟩
    · exact ⟨eqToIso (Function.update_of_ne (Fin.succ_ne_zero q') _ G).symm⟩
  have hmd : mixedDeg k f N.M L z (r + 1) =
      intersectionNumber k f (Stacks.Chow.integralComponentAt z).subschemeι (r + 2) hd
        (fun j : Fin (r + 1 + 1) => if (j : ℕ) = 0 then N.M else L) := by
    unfold mixedDeg; rw [dif_pos hd]
  have hint : (n : ℤ) * mixedDeg k f N.M L z (r + 1) =
      intersectionNumber k f (Stacks.Chow.integralComponentAt z).subschemeι (r + 2) hd
        (Fin.cons (α := fun _ => X.Modules) (powMod L n).M T) := by
    rw [hmd, e1, hperm, e2, hmul]
  rw [hs']
  have hcast : ((n : ℝ) * (mixedDeg k f N.M L z (r + 1) : ℝ)) =
      (intersectionNumber k f (Stacks.Chow.integralComponentAt z).subschemeι (r + 2) hd
        (Fin.cons (α := fun _ => X.Modules) (powMod L n).M T) : ℝ) := by
    rw [← hint]; push_cast; rfl
  rw [hcast, hmix]
  refine finsum_mem_congr rfl fun w _ => ?_
  rfl

/-- One step, from the parts. -/
theorem cycle_step_of_parts (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟)
    (B : Set X)
    (hB : IsTPencilWith 𝒟 B) (s : ℕ) (hs : 1 ≤ s) (z : X) (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hzD : ∀ D ∈ 𝒟, z ∉ tSupp D)
    (hzB : ∀ b ∈ closure {z} ∩ B, ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b) :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (w : ι → X) (m : ι → ℕ), 0 < n ∧
      (∀ i, height (w i) = (s : ℕ∞) ∧ InGeneralPosition 𝒟 B (w i)) ∧
      ∀ N : InvMod X, (n : ℤ) * mixedDeg k f N.M L z s =
        ∑ i, (m i : ℤ) * mixedDeg k f N.M L (w i) (s - 1) := by
  obtain ⟨n, σ, hn, hzσ, hbσ, hD⟩ := exists_good_section hX L hL 𝒟 hQ B hB s hs z hz hzD hzB
  set I := Stacks.Chow.zeroSchemeOfSection X (powMod L n).M σ with hI
  have hfin := interCompsI_finite hX I z
  have hht := interCompsI_height (f := f) I s z hz hzσ ⟨_, σ, rfl⟩
  have hgp := interCompsI_gp_B hX B s hs z hz hzB (powMod L n) σ hzσ hbσ
  let e : Fin hfin.toFinset.card ≃ hfin.toFinset := (hfin.toFinset.equivFin).symm
  have hmem : ∀ i, (e i).1 ∈ CR.interCompsI I z := fun i => hfin.mem_toFinset.mp (e i).2
  refine ⟨n, Fin hfin.toFinset.card, inferInstance, fun i => (e i).1,
    fun i => (CR.restrLen I (Stacks.Chow.integralComponentAt z) (e i).1).toNat, hn, ?_, ?_⟩
  · intro i
    exact ⟨hht _ (hmem i), fun _ D hD' => hD _ (hmem i) D hD', hgp _ (hmem i)⟩
  · intro N
    have h := restriction_formula_mixed (k := k) (f := f) L n σ s hs z hz hzσ N
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h
    have h3 : ((n : ℤ) * mixedDeg k f N.M L z s : ℤ) = ∑ w ∈ hfin.toFinset,
        ((CR.restrLen I (Stacks.Chow.integralComponentAt z) w).toNat : ℤ) *
          mixedDeg k f N.M L w (s - 1) := by
      exact_mod_cast h
    rw [h3, ← Finset.sum_coe_sort hfin.toFinset]
    exact (Fintype.sum_equiv e _ _ fun i => rfl).symm

end KLOS.Lift6410.CS

end
