module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafC3Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafC3Chart

set_option maxSynthPendingDepth 3

/-!
# Step C3: instantiation of the pair chart

Instantiates the family of divisors `|V_m(P)|` on `X_K ∖ P` and proves the geometric heart (C3c)
of the residue-field argument: for `m ≫ 0` every point of the off-diagonal locus `Y₀` lies in the
image of a pair chart for the vanishing predicates `fst y ∈ Z(s)`, `snd y ∈ Z(s)`.

## Main results
* `KLOS.Link.Res.C3.Dfam` : the family of divisors `|V_m(P)|`.
* `KLOS.Link.Res.C3.exists_basicOpen_of_ne_residue` : distinct `K`-structures at a point are
  separated by some basic open.
* `KLOS.Link.Res.C3.mem_openComplement_of_notMem` : a point outside a closed `P` lies in the open
  complement of `redIdeal P`.
* `KLOS.Link.Res.C3.exists_pairChart` : the pair chart statement (C3c).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme
open scoped CategoryTheory.Limits
open CategoryTheory.Limits (pullback)
open TopologicalSpace

universe u

namespace KLOS.Link.Res.C3

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- The family of divisors `|V_m(P)|` on `X_K ∖ P`. -/
abbrev Dfam (p q : X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q) (L' : (Xres f p).Modules)
    [IsInvertibleModule (Xres f p) L'] (m : ℤ)
    [FiniteDimensional (KK p) (VP (resG' f p) L' (PP f p q φ hφ) m)] :
    Stacks.Bertini.FamilyDivisors.{u, u} :=
  familyDivisors (KK p) (resG' f p) (redIdeal (PP f p q φ hφ)) (L := L') m

/-- If the two `K`-structures `S → Spec K` differ at the point `z` (on the residue field), then some
`σ₁(t) - σ₂(t)` does not vanish at `z`. -/
theorem exists_basicOpen_of_ne_residue {K : Type u} [Field K] {S : Scheme.{u}}
    (h₁ h₂ : S ⟶ Spec (.of K)) (z : S)
    (hne : S.fromSpecResidueField z ≫ h₁ ≠ S.fromSpecResidueField z ≫ h₂) :
    ∃ t : K, z ∈ S.basicOpen (sig h₁ t - sig h₂ t) := by
  by_contra H
  push Not at H
  apply hne
  rw [← specMap_residueAlg (f := h₁), ← specMap_residueAlg (f := h₂)]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun t => ?_))
  have := (Scheme.evaluation_eq_zero_iff_notMem_basicOpen S (U := ⊤) z trivial
    (sig h₁ t - sig h₂ t)).2 (H t)
  have h3 : S.Γevaluation z (sig h₁ t - sig h₂ t) = 0 := this
  rw [map_sub, sub_eq_zero] at h3
  exact h3

/-- A point outside the closed set `P` lies in the open complement of `redIdeal P`. -/
theorem mem_openComplement_of_notMem {X : Scheme.{u}} {P : Set X} (hP : IsClosed P) {x : X}
    (hx : x ∉ P) : x ∈ openComplement (redIdeal P) := by
  show x ∉ ((redIdeal P).support : Set X)
  unfold redIdeal
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  simpa [hP.closure_eq] using hx

/-- **C3c (the geometric heart).**  For `m ≫ 0` every point `y` of `Y₀` lies in the image of a
pair chart for the vanishing predicates `fst y ∈ Z(s)`, `snd y ∈ Z(s)` (`s ∈ V_m(P)`).

Proof plan.  (i) `Y₀` is open (`δ` clopen, `P` finite closed) and `Y` is locally of finite type over
`k`, so `y` has an affine open neighbourhood `Spec A = W ⊂ Y₀`, `A = Γ(W, 𝒪)` a f.g. `k`-algebra, on
which `fst`, `snd` land in opens `U₁, U₂` of `X_K` trivialising `L'^m` (FamilyDivisors charts for
`D_K = (X_K, L', V_m(P), K)`; shrinking `W`); set `φ₁ v = fst^# (chartFunction ch₁ v)`,
`φ₂ v = snd^# (chartFunction ch₂ v)`.  Then `mem₁, mem₂` is `mem_divisorSet_iff`
(`BertiniPoint/DimCountChart.lean`).  (ii) *Rank.*  Fix a prime `𝔭 ↔ y' ∈ W`, `κ = Frac (A/𝔭)`.  Since
`V_m(P)` generates `L'^m` off `P` for `m ≥ m₀` (`bpDim_generates`), there are `v, w` with
`φ₁ v ∉ 𝔭`, `φ₂ w ∉ 𝔭`.  The maps `φ_i` are semilinear for the two `K`-algebra structures
`σ₁, σ₂ : K → A` (via `fst`, `snd` and `X_K → Spec K`).  If `σ₁ ≢ σ₂ (mod 𝔭)` the elementary
algebra `C3.rank_of_semilinear` gives `v', w'` with nonzero minor.  If `σ₁ ≡ σ₂` mod `𝔭` then the
two maps `Spec κ(y') → X_K` agree after `π` and after `X_K → Spec K`, hence agree (`X_K = X ×_k Spec K`),
so `y'` lies on the diagonal, contradicting `y' ∈ Y₀`. -/
theorem exists_pairChart {n : ℕ} (hX : NPVar X k f) (hdim : topologicalKrullDim X = n)
    (hn : 3 ≤ n) (p q : X) (hp : IsClosed {p}) (hq : IsClosed {q})
    (hpns : p ∈ nonsingularLocus X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q)
    (L' : (Xres f p).Modules) [IsInvertibleModule (Xres f p) L']
    (hL' : Scheme.Modules.IsAmple (Xres f p) L') :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → letI : Algebra k (KK p) := residueAlg f p;
      ∀ [FiniteDimensional (KK p) (VP (resG' f p) L' (PP f p q φ hφ) m)]
        [Module k (VP (resG' f p) L' (PP f p q φ hφ) m)]
        [IsScalarTower k (KK p) (VP (resG' f p) L' (PP f p q φ hφ) m)]
        [FiniteDimensional k (VP (resG' f p) L' (PP f p q φ hφ) m)],
      ∀ y ∈ Y0 f p q φ hφ,
        ∃ ch : PairChart k (VP (resG' f p) L' (PP f p q φ hφ) m)
          (fun v => {y | pullback.fst (resPr f p) (resPr f p) y ∈
            KLOS.Bertini.zeroLocus (tensorPowModule (Xres f p) L' m) (sec v)})
          (fun v => {y | pullback.snd (resPr f p) (resPr f p) y ∈
            KLOS.Bertini.zeroLocus (tensorPowModule (Xres f p) L' m) (sec v)})
          (Y0 f p q φ hφ), y ∈ Set.range ch.g := by
  classical
  haveI : CharZero k := hX.charZero
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI := isFinite_resPr' f hX p hp
  have hXK := npvar_Xres f hX p hp
  haveI := hXK.isProper
  obtain ⟨hPc, hPf, -⟩ := Xres_points f hX p q hp hq hpns φ hφ
  have hPcl : IsClosed (PP f p q φ hφ) := by
    rw [← Set.biUnion_of_singleton (PP f p q φ hφ)]
    exact hPf.isClosed_biUnion (fun x hx => hPc x hx)
  obtain ⟨m₀, hm₀⟩ := BP.bpDim_generates (resG' f p) L' hL' (PP f p q φ hφ)
  refine ⟨m₀, fun m hm => ?_⟩
  intro _ _ _ _
  letI : Algebra k (KK p) := residueAlg f p
  have hgen := hm₀ m hm
  intro y hy
  let I := redIdeal (PP f p q φ hφ)
  let Y0o : (Y f p).Opens := ⟨Y0 f p q φ hφ, isOpen_Y0 f hX p q hp hq hpns φ hφ⟩
  have hr₁ : Set.range (Y0o.ι ≫ pullback.fst (resPr f p) (resPr f p)) ⊆
      Set.range (openComplement I).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact mem_openComplement_of_notMem hPcl z.2.2.1
  have hr₂ : Set.range (Y0o.ι ≫ pullback.snd (resPr f p) (resPr f p)) ⊆
      Set.range (openComplement I).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact mem_openComplement_of_notMem hPcl z.2.2.2
  let a₁ : Y0o.toScheme ⟶ (openComplement I).toScheme :=
    IsOpenImmersion.lift (openComplement I).ι (Y0o.ι ≫ pullback.fst (resPr f p) (resPr f p)) hr₁
  let a₂ : Y0o.toScheme ⟶ (openComplement I).toScheme :=
    IsOpenImmersion.lift (openComplement I).ι (Y0o.ι ≫ pullback.snd (resPr f p) (resPr f p)) hr₂
  have ha₁ : a₁ ≫ (openComplement I).ι = Y0o.ι ≫ pullback.fst (resPr f p) (resPr f p) :=
    IsOpenImmersion.lift_fac _ _ _
  have ha₂ : a₂ ≫ (openComplement I).ι = Y0o.ι ≫ pullback.snd (resPr f p) (resPr f p) :=
    IsOpenImmersion.lift_fac _ _ _
  let s : Y0o.toScheme ⟶ Spec (.of k) := Y0o.ι ≫ pullback.fst (resPr f p) (resPr f p) ≫
    resPr f p ≫ f
  haveI : LocallyOfFiniteType s := by unfold s; infer_instance
  have hres : (CommRingCat.ofHom (algebraMap k (KK p)) : CommRingCat.of k ⟶ _) = resHom f p := rfl
  have hcond : resG' f p ≫ Spec.map (CommRingCat.ofHom (algebraMap k (KK p))) =
      resPr f p ≫ f := by
    rw [hres]
    exact (Limits.pullback.condition (f := f) (g := Spec.map (resHom f p))).symm
  letI : Algebra k (Dfam f p q φ hφ L' m).k := inferInstanceAs (Algebra k (KK p))
  letI : Module k (Dfam f p q φ hφ L' m).V := inferInstanceAs (Module k (VP (resG' f p) L' (PP f p q φ hφ) m))
  haveI : IsScalarTower k (Dfam f p q φ hφ L' m).k (Dfam f p q φ hφ L' m).V :=
    inferInstanceAs (IsScalarTower k (KK p) (VP (resG' f p) L' (PP f p q φ hφ) m))
  have h₁ : a₁ ≫ (Dfam f p q φ hφ L' m).toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Dfam f p q φ hφ L' m).k)) = s := by
    show a₁ ≫ ((openComplement I).ι ≫ resG' f p) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (KK p))) = s
    rw [Category.assoc, hcond, ← Category.assoc, ha₁]
    simp [s]
  have h₂ : a₂ ≫ (Dfam f p q φ hφ L' m).toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Dfam f p q φ hφ L' m).k)) = s := by
    show a₂ ≫ ((openComplement I).ι ≫ resG' f p) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (KK p))) = s
    rw [Category.assoc, hcond, ← Category.assoc, ha₂]
    simp only [s, Category.assoc]
    rw [← Category.assoc (pullback.snd _ _), ← pullback.condition, Category.assoc]
  have hN : ∀ z : Y0o.toScheme, ∃ t : (Dfam f p q φ hφ L' m).k,
      z ∈ Y0o.toScheme.basicOpen (sig (a₁ ≫ (Dfam f p q φ hφ L' m).toBase) t -
        sig (a₂ ≫ (Dfam f p q φ hφ L' m).toBase) t) := by
    intro z
    refine exists_basicOpen_of_ne_residue _ _ z fun heq => ?_
    have hψ : (Y0o.toScheme.fromSpecResidueField z ≫ Y0o.ι) ≫
          pullback.fst (resPr f p) (resPr f p) ≫ resG' f p =
        (Y0o.toScheme.fromSpecResidueField z ≫ Y0o.ι) ≫
          pullback.snd (resPr f p) (resPr f p) ≫ resG' f p := by
      have e1 : Y0o.ι ≫ pullback.fst (resPr f p) (resPr f p) ≫ resG' f p =
          a₁ ≫ (Dfam f p q φ hφ L' m).toBase := by
        show _ = a₁ ≫ (openComplement I).ι ≫ resG' f p
        rw [← Category.assoc a₁, ha₁, Category.assoc]
      have e2 : Y0o.ι ≫ pullback.snd (resPr f p) (resPr f p) ≫ resG' f p =
          a₂ ≫ (Dfam f p q φ hφ L' m).toBase := by
        show _ = a₂ ≫ (openComplement I).ι ≫ resG' f p
        rw [← Category.assoc a₂, ha₂, Category.assoc]
      rw [Category.assoc, Category.assoc, e1, e2]
      exact heq
    let t0 : Spec (Y0o.toScheme.residueField z) :=
      Classical.arbitrary (PrimeSpectrum (Y0o.toScheme.residueField z))
    have hd := mem_range_diagonal_of_eq f _ hψ t0
    have hpt : (Y0o.toScheme.fromSpecResidueField z ≫ Y0o.ι) t0 = Y0o.ι z := by
      rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    rw [hpt] at hd
    exact z.2.1 hd
  obtain ⟨ch, hch⟩ := exists_pairChart_of_family (D := Dfam f p q φ hφ L' m) (k := k)
    (S := Y0o.toScheme) s a₁ a₂ h₁ h₂ hgen hN ⟨y, hy⟩
  have hpt₁ : ∀ z : Y0o.toScheme, pullback.fst (resPr f p) (resPr f p) (Y0o.ι z) =
      (openComplement I).ι (a₁ z) := by
    intro z
    have := congrArg (fun g : Y0o.toScheme ⟶ Xres f p => g z) ha₁
    simpa using this.symm
  have hpt₂ : ∀ z : Y0o.toScheme, pullback.snd (resPr f p) (resPr f p) (Y0o.ι z) =
      (openComplement I).ι (a₂ z) := by
    intro z
    have := congrArg (fun g : Y0o.toScheme ⟶ Xres f p => g z) ha₂
    simpa using this.symm
  refine ⟨PairChart.comap (Y := Y f p) Y0o.ι Y0o.ι.isOpenEmbedding ?_ ?_ ?_ ch, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact z.2
  · intro v z
    simp only [Set.mem_setOf_eq]
    rw [hpt₁ z]
    exact BP.bpDim_zeroLocus_iff (resG' f p) L' (PP f p q φ hφ) m v (a₁ z)
  · intro v z
    simp only [Set.mem_setOf_eq]
    rw [hpt₂ z]
    exact BP.bpDim_zeroLocus_iff (resG' f p) L' (PP f p q φ hφ) m v (a₂ z)
  · obtain ⟨𝔭, h𝔭⟩ := hch
    exact ⟨𝔭, congrArg Y0o.ι h𝔭⟩


end KLOS.Link.Res.C3

end
