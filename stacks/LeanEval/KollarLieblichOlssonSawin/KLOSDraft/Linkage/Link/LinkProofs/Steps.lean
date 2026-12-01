module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.SecAPI
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Gen.PullbackSecMul
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.External
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
public import StacksFrontier.AlgebraicGeometry.AmpleThickeningAscent.LocalGenerator
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.OrbitAlong

set_option maxSynthPendingDepth 3

/-!
# The geometric steps of P-8.7.7 (book 8.7.7, Steps 1–5) as proved leaves

Notation.  `L` is an ample line bundle, `Z, W` closed irreducible with `dim (Z ∩ W) = 0`,
`T = interSch Z W` (the finite scheme `Z ∩ W`), `B = Γ(T, 𝒪)`, `A = Γ(Z, 𝒪)`.  For global sections
`s₁ s₂ ∈ Γ(X, L^m)` that do not vanish on `T`, `RatioT s₁ s₂ u` says `s₂|_T = u · s₁|_T` with
`u ∈ Bˣ` (the ratio of the restrictions; it exists and is unique by `ratio_exists`/`ratio_unique`
because `L|_T` is trivial on the semilocal scheme `T`).

The leaves, with the book step they formalize:

* `ratio_exists`, `ratio_unique`, `RatioT.pow` — elementary properties of the ratio (`L|_T` trivial).
* `zSide_group` (now in `ZSide.lean`) — Step 4 on `Z` (8.3.7 (2), (3)): the ratios of sections with the same support
  `B' = H_Z ∩ Z` lie in `k[Z]ˣ · Γ_Z` for a finitely generated `Γ_Z ≤ Bˣ`.
* `ratio_single_orbit` — Step 4 on `W` (8.3.7 (1) / 8.3.10 (1)): if `H_Y ∩ Y` is irreducible the ratio
  lies in the image of `Γ(Y)ˣ`.
* `exists_lift`        — Step 2 (L-8.6.2, L-7.5.15): lifts of prescribed nowhere vanishing restriction
  to `T`, with `H ∩ Y` irreducible, avoiding an arbitrary finite set of *points* (the
  statements `exists_goodLift`/`exists_goodLift_curve` only allow closed points `S`; to avoid `Σ(Y)`
  — whose points are not closed — one needs the version for arbitrary finite `S`, which is true
  because the open condition "`s(p) ≠ 0`" is nonempty for every point `p`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.LP

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)} (L : X.Modules) [IsInvertibleModule X L] (Z W : Set X)

/-- Restriction of a global section of `L^m` to `T = Z ∩ W`. -/
def resT {m : ℕ} (s : Γ(tensorPowModule X L (m : ℤ), ⊤)) : SecAlong (ιT Z W) L m :=
  (pullbackGlobalSections (ιT Z W) _) s

/-- `s₂|_T = u · s₁|_T`: `u ∈ Γ(T, 𝒪)ˣ` is the ratio of the restrictions to `Z ∩ W`. -/
def RatioT {m : ℕ} (s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)) (u : Γ(interSch Z W, ⊤)ˣ) :
    Prop :=
  resT L Z W s₂ = (u : Γ(interSch Z W, ⊤)) • resT L Z W s₁

/-- The projection `T = Z ∩ W ⟶ Z`. -/
def fstI : interSch Z W ⟶ redSub Z := Limits.pullback.fst (redSubι Z) (redSubι W)

/-- The projection `T = Z ∩ W ⟶ W`. -/
def sndI : interSch Z W ⟶ redSub W := Limits.pullback.snd (redSubι Z) (redSubι W)

/-- Restriction of units along `g : T ⟶ Y`. -/
def unitsMap {Y : Set X} (g : interSch Z W ⟶ redSub Y) : Γ(redSub Y, ⊤)ˣ →* Γ(interSch Z W, ⊤)ˣ :=
  Units.map g.appTop.hom.toMonoidHom

/-- The image in `X` of `Σ(Y)` (book 8.3.2), for the reduced subscheme on `Y`. -/
def SigmaX (Y : Set X) : Set X := redSubι Y '' KLOS.Sigma (redSub Y)

variable {L Z W}

theorem RatioT.refl {m : ℕ} (s : Γ(tensorPowModule X L (m : ℤ), ⊤)) : RatioT L Z W s s 1 := by
  unfold RatioT; simp

theorem RatioT.trans {m : ℕ} {s₁ s₂ s₃ : Γ(tensorPowModule X L (m : ℤ), ⊤)}
    {u v : Γ(interSch Z W, ⊤)ˣ} (h₁ : RatioT L Z W s₁ s₂ u) (h₂ : RatioT L Z W s₂ s₃ v) :
    RatioT L Z W s₁ s₃ (v * u) := by
  unfold RatioT at *
  rw [h₂, h₁, smul_smul]
  rfl

theorem RatioT.symm {m : ℕ} {s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)}
    {u : Γ(interSch Z W, ⊤)ˣ} (h : RatioT L Z W s₁ s₂ u) : RatioT L Z W s₂ s₁ u⁻¹ := by
  unfold RatioT at *
  rw [h, smul_smul]
  simp

theorem nv_resT {m : ℕ} (s : Γ(tensorPowModule X L (m : ℤ), ⊤)) :
    nonvanishingLocus _ (resT L Z W s) = (ιT Z W).base ⁻¹' nonvanishingLocus _ s :=
  (Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections (ιT Z W) _ s).symm

theorem nv_smul_unit {T : Scheme.{u}} (M : T.Modules) (u : Γ(T, ⊤)ˣ) (τ : Γ(M, ⊤)) :
    nonvanishingLocus M ((u : Γ(T, ⊤)) • τ) = nonvanishingLocus M τ := by
  rw [nonvanishingLocus_smul, T.basicOpen_of_isUnit u.isUnit]
  simp

/-- A point of `Z ∩ W` is a zero of `s` iff its preimage in `T` is a zero of `s|_T`. -/
theorem mem_zeroSet_iff_resT {m : ℕ} (s : Γ(tensorPowModule X L (m : ℤ), ⊤)) (y : interSch Z W) :
    (ιT Z W).base y ∈ zeroSet L s ↔ y ∉ nonvanishingLocus _ (resT L Z W s) := by
  rw [nv_resT]
  simp [zeroSet]

theorem nv_resT_eq_univ {Z W : Set X} (hZ : IsClosed Z) (hW : IsClosed W) {m : ℕ}
    (s : Γ(tensorPowModule X L (m : ℤ), ⊤)) (hT : Disjoint (zeroSet L s) (Z ∩ W)) :
    nonvanishingLocus _ (resT L Z W s) = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  rw [nv_resT, Set.mem_preimage]
  have hy : (ιT Z W).base y ∈ Z ∩ W := by rw [← range_ιT hZ hW]; exact ⟨y, rfl⟩
  by_contra hc
  exact Set.disjoint_left.1 hT (by simpa [zeroSet] using hc) hy

/-- A section of `L^m` not vanishing on `T` restricts to a generator of the free rank one
`Γ(T, 𝒪)`-module of sections of `L^m|_T`. -/
theorem bijective_smul_resT {Z W : Set X} (hZ : IsClosed Z) (hW : IsClosed W) {m : ℕ}
    (s : Γ(tensorPowModule X L (m : ℤ), ⊤)) (hT : Disjoint (zeroSet L s) (Z ∩ W)) :
    Function.Bijective fun a : Γ(interSch Z W, ⊤) => a • resT L Z W s := by
  haveI : IsInvertibleModule (interSch Z W)
      ((Scheme.Modules.pullback (ιT Z W)).obj (tensorPowModule X L (m : ℤ))) :=
    Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback (ιT Z W) _
  refine Stacks.AmpleThickeningAscent.bijective_smul_of_nonvanishing
    ((Scheme.Modules.pullback (ιT Z W)).obj (tensorPowModule X L (m : ℤ))) (W := ⊤)
    (resT L Z W s) ?_
  rw [Stacks.NonvanishingLocusRestrict.nonvanishingLocusOn_top, nv_resT_eq_univ hZ hW s hT]
  intro x _
  exact Set.mem_univ x

variable (L Z W)

/-! ### Elementary properties of the ratio -/

/-- **Uniqueness of the ratio**: a section of `L^m|_T` that does not vanish on `T` generates the
free rank one `Γ(T, 𝒪)`-module (`bijective_smul_resT`), so `u • τ = u' • τ` forces `u = u'`. -/
theorem ratio_unique {Z W : Set X} (hZ : IsClosed Z) (hW : IsClosed W) {m : ℕ}
    (s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤))
    (hT : Disjoint (zeroSet L s₁) (Z ∩ W)) {u u' : Γ(interSch Z W, ⊤)ˣ}
    (h : RatioT L Z W s₁ s₂ u) (h' : RatioT L Z W s₁ s₂ u') : u = u' := by
  have hinj := (bijective_smul_resT hZ hW s₁ hT).1
  exact Units.ext (hinj (by simp only; rw [← h, ← h']))

/-- **Existence of the ratio** (`L|_T` is trivial on the semilocal scheme `T`): two sections of
`L^m` that do not vanish on `T` have restrictions differing by a unit of `Γ(T, 𝒪)`. -/
theorem ratio_exists {Z W : Set X} (hZ : IsClosed Z) (hW : IsClosed W) {m : ℕ}
    (s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤))
    (hT₁ : Disjoint (zeroSet L s₁) (Z ∩ W)) (hT₂ : Disjoint (zeroSet L s₂) (Z ∩ W)) :
    ∃ u : Γ(interSch Z W, ⊤)ˣ, RatioT L Z W s₁ s₂ u := by
  obtain ⟨c, hc⟩ := (bijective_smul_resT hZ hW s₁ hT₁).2 (resT L Z W s₂)
  obtain ⟨d, hd⟩ := (bijective_smul_resT hZ hW s₂ hT₂).2 (resT L Z W s₁)
  simp only at hc hd
  have hdc : d * c = 1 := by
    apply (bijective_smul_resT hZ hW s₁ hT₁).1
    simp only
    rw [mul_smul, hc, hd, one_smul]
  refine ⟨⟨c, d, by rw [mul_comm]; exact hdc, hdc⟩, ?_⟩
  exact hc.symm

/-- A unit multiple of a section vanishing nowhere on `T` vanishes nowhere on `T`: if
`s₂|_T = u • s₁|_T` and `s₁` is nonvanishing on `T`, so is `s₂`.  Leaf. -/
theorem disjoint_zeroSet_of_ratio {m : ℕ} {s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)}
    {u : Γ(interSch Z W, ⊤)ˣ} (h : RatioT L Z W s₁ s₂ u)
    (hT : Disjoint (zeroSet L s₁) (Z ∩ W)) : Disjoint (zeroSet L s₂) (Z ∩ W) := by
  rw [Set.disjoint_left] at hT ⊢
  intro x hx2 hxT
  obtain ⟨y, rfl⟩ := inter_subset_range_ιT Z W hxT
  refine hT ?_ hxT
  rw [mem_zeroSet_iff_resT] at hx2 ⊢
  intro hy
  apply hx2
  rw [h, nv_smul_unit]
  exact hy

variable {L Z W}

/-- **Ratios of powers** (restriction to `T` is multiplicative): if `s₂|_T = u · s₁|_T` then
`(s₂^N)|_T = u^N · (s₁^N)|_T`.  Leaf (compatibility of `pullbackGlobalSections` with the
product of sections). -/
theorem IsPow.one_inv' {a e : ℕ} {s : Γ(tensorPowModule X L (a : ℤ), ⊤)}
    {t : Γ(tensorPowModule X L (e : ℤ), ⊤)} (h : IsPow L s 1 t) : e = a ∧ HEq t s := by
  cases h with
  | one => exact ⟨rfl, HEq.rfl⟩
  | succ h' => exact absurd h'.pos (by omega)

theorem IsPow.succ_inv' {a N e : ℕ} {s : Γ(tensorPowModule X L (a : ℤ), ⊤)}
    {t : Γ(tensorPowModule X L (e : ℤ), ⊤)} (h : IsPow L s (N + 1) t) (hN : 0 < N) :
    ∃ (d' : ℕ) (t' : Γ(tensorPowModule X L (d' : ℤ), ⊤)) (_ : d' + a = e), IsPow L s N t' ∧
      HEq t (secMul L t' s) := by
  cases h with
  | one => omega
  | succ h' => exact ⟨_, _, rfl, h', HEq.rfl⟩

theorem RatioT.pow {m N d : ℕ} {s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)}
    {u : Γ(interSch Z W, ⊤)ˣ} (h : RatioT L Z W s₁ s₂ u)
    {t₁ t₂ : Γ(tensorPowModule X L (d : ℤ), ⊤)} (h₁ : IsPow L s₁ N t₁) (h₂ : IsPow L s₂ N t₂) :
    RatioT L Z W t₁ t₂ (u ^ N) := by
  induction h₁ with
  | one =>
    obtain ⟨-, h2⟩ := IsPow.one_inv' h₂
    have := eq_of_heq h2
    subst this
    simpa using h
  | @succ N d₁ t₁' hprev ih =>
    obtain ⟨d₂', t₂', he, h₂', hheq⟩ := IsPow.succ_inv' h₂ hprev.pos
    have hd := Nat.add_right_cancel he
    subst hd
    have ht₂ := eq_of_heq hheq
    subst ht₂
    have h' := ih h₂'
    unfold RatioT resT at *
    rw [KLOS.Gen.pullbackGlobalSections_secMul_smul (ι := ιT Z W) L h' h, pow_succ]
    simp only [Units.val_mul]

variable (L Z W)

/-! ### Step 4 on `Z` and on `W` (L-sim 8.3.7, 8.3.10) -/

/-- Restriction along `g : T ⟶ S` is semilinear over `g^♯`. -/
theorem resAlong_unit_smul {S T : Scheme.{u}} (ιS : S ⟶ X) (g : T ⟶ S) {m : ℕ}
    (q : Γ(tensorPowModule X L (m : ℤ), ⊤)) (u : Γ(S, ⊤)) :
    resAlong ιS g L m (u • pullbackGlobalSections ιS _ q) =
      g.appTop u • pullbackGlobalSections (g ≫ ιS) _ q := by
  unfold resAlong
  rw [AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul]
  have h1 := Scheme.Modules.Hom.app_smul
    ((Scheme.Modules.pullbackComp g ιS).hom.app (tensorPowModule X L (m : ℤ))) (g.appTop u)
    (pullbackGlobalSections g ((Scheme.Modules.pullback ιS).obj (tensorPowModule X L (m : ℤ)))
      (pullbackGlobalSections ιS _ q))
  refine h1.trans ?_
  rw [AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp]

/-- **Step 4 on an irreducible trace** (8.3.7 (1) / 8.3.10 (1), via 8.3.4): let `Y ∈ {Z, W}`
(`g : T ⟶ Y` the inclusion) and `H_Y` a prime divisor with `H_Y ∩ Y` irreducible and avoiding `Σ(Y)`
and `T`.  Then any two sections `s₁, s₂ ∈ Γ(X, L^m)` with `Z(sᵢ) ∩ Y = H_Y ∩ Y` have
`s₂|_T = g^♯(v) · s₁|_T` for a unit `v ∈ Γ(Y, 𝒪)ˣ`.  EXTERNAL (L-sim `assocSec_of_mem_gammaEq`,
`rSet_single_orbit`, plus the same bridges). -/
theorem ratio_single_orbit {n r : ℕ} (h : Hr X k f n r) (hL : IsAmple X L)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hW : IsClosed W ∧ IsIrreducible W)
    (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ)) (Y : Set X)
    (hY : IsClosed Y ∧ IsIrreducible Y) (g : interSch Z W ⟶ redSub Y)
    (hg : g ≫ redSubι Y = ιT Z W) (HY : CodimOne X) (hirr : IsIrreducible (Y ∩ PD HY))
    (hHY : Disjoint (PD HY) (SigmaX Y ∪ (Z ∩ W))) (m : ℕ)
    (s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)) (h₁ : zeroSet L s₁ ∩ Y = PD HY ∩ Y)
    (h₂ : zeroSet L s₂ ∩ Y = PD HY ∩ Y) :
    ∃ v : Γ(redSub Y, ⊤)ˣ, RatioT L Z W s₁ s₂ (unitsMap Z W g v) := by
  classical
  by_cases hT : IsEmpty (interSch Z W)
  · refine ⟨1, ?_⟩
    haveI : Subsingleton Γ(interSch Z W, ⊤) := inferInstance
    haveI : Subsingleton (SecAlong (ιT Z W) L m) := Module.subsingleton Γ(interSch Z W, ⊤) _
    exact Subsingleton.elim _ _
  rw [not_isEmpty_iff] at hT
  obtain ⟨t⟩ := hT
  -- the point `ιT t` lies in `Y ∩ (Z ∩ W)`, so `Y ⊄ PD HY`
  have htY : ιT Z W t ∈ Y := by
    rw [← hg]
    exact (range_redSubι hY.1).subset ⟨g t, rfl⟩
  have htZW : ιT Z W t ∈ Z ∩ W := by
    rw [← range_ιT hZ.1 hW.1]; exact ⟨t, rfl⟩
  have hne : ¬ Y ⊆ PD HY := fun hsub =>
    Set.disjoint_left.1 hHY (hsub htY) (Or.inr htZW)
  have hSig : Disjoint (PD HY) (redSubι Y '' Sigma (redSub Y)) :=
    hHY.mono_right Set.subset_union_left
  have key : ∀ v : Γ(redSub Y, ⊤)ˣ, pullbackGlobalSections (redSubι Y) _ s₂ =
      (v : Γ(redSub Y, ⊤)) • pullbackGlobalSections (redSubι Y) _ s₁ →
      RatioT L Z W s₁ s₂ (unitsMap Z W g v) := by
    intro v hv
    have e := resAlong_unit_smul L (redSubι Y) g s₁ (v : Γ(redSub Y, ⊤))
    have e2 : resAlong (redSubι Y) g L m (pullbackGlobalSections (redSubι Y) _ s₂) =
        pullbackGlobalSections (g ≫ redSubι Y) _ s₂ :=
      AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp g (redSubι Y) _ s₂
    rw [← hv, e2] at e
    have gen : ∀ (ι' : interSch Z W ⟶ X) (e' : g ≫ redSubι Y = ι'),
        pullbackGlobalSections ι' _ s₂ = g.appTop (v : Γ(redSub Y, ⊤)) •
          pullbackGlobalSections ι' _ s₁ := by
      intro ι' e'; subst e'; exact e
    exact gen (ιT Z W) hg
  haveI : IsProper f := h.np.isProper
  haveI : LocallyOfFiniteType f := inferInstance
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨v, hv⟩ := exists_unit_smul_zero (f := f) L Y hY.1 hY.2 HY hirr s₁ s₂ h₁ h₂
    exact ⟨v, key v hv⟩
  · obtain ⟨v, hv⟩ := exists_unit_smul_of_zeroSet_eq (f := f) L Y hY.1 HY hirr hne hSig m hm s₁ s₂ h₁ h₂
    exact ⟨v, key v hv⟩

/-! ### Step 2: lifts (L-8.6.2, L-7.5.15) -/

/-- **Step 2** (book 8.7.7; L-8.6.2 for `dim Y ≥ 2`, L-7.5.15 for the curve `Y` over a Hilbertian
field), as a proposition (proved in `LinkProofs/Lift.lean` from `exists_goodLift` and
`exists_goodLift_curve`, which are defined in `Nodes.lean` — hence the hypothesis form here).
Let `s₀ ∈ Γ(X, L^a)`, `a > 0`, not vanishing on `T`, and `σ ∈ Γ(T, 𝒪)ˣ`.  For suitable `N` there is
`s₁ ∈ Γ(X, L^{aN})` with `s₁|_T = σ^N · (s₀^N)|_T` whose zero set is a prime divisor `H` avoiding
the finite set `S` of points such that `Y ∩ H` is irreducible (`Y ∈ {Z, W}`, `dim Y ≥ 2`, or
`dim Y = 1` and `k` Hilbertian). -/
def ExistsLift {n r : ℕ} (_h : Hr X k f n r) (L : X.Modules) [IsInvertibleModule X L]
    (_hL : IsAmple X L) : Prop :=
  ∀ (S : Set X), S.Finite → ∀ (Z W : Set X), IsClosed Z ∧ IsIrreducible Z →
    IsClosed W ∧ IsIrreducible W → topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ) →
    ∀ (Y : Set X), IsClosed Y ∧ IsIrreducible Y → ∀ (g : interSch Z W ⟶ redSub Y),
    g ≫ redSubι Y = ιT Z W →
    ((2 : WithBot ℕ∞) ≤ topologicalKrullDim Y ∨ (topologicalKrullDim Y = 1 ∧ IsHilbertian k)) →
    ∀ {a : ℕ}, 0 < a → ∀ (s₀ : Γ(tensorPowModule X L (a : ℤ), ⊤)),
    Disjoint (zeroSet L s₀) (Z ∩ W) → ∀ (σ : Γ(interSch Z W, ⊤)ˣ),
    ∃ (N d : ℕ) (t s₁ : Γ(tensorPowModule X L (d : ℤ), ⊤)), IsPow L s₀ N t ∧
      RatioT L Z W t s₁ (σ ^ N) ∧ ∃ H : CodimOne X, zeroSet L s₁ = PD H ∧ Disjoint (PD H) S ∧
        IsIrreducible (Y ∩ PD H)

/-! ### Sections of `L^m` on `Z`, `W` whose restriction to `T` is a unit multiple (8.7.6) -/

/-- Zero set of the pullback to a closed `Y` of a section, scaled by a unit. -/
theorem zeroAlong_unit_smul {Y : Set X} (hY : IsClosed Y) {m : ℕ}
    (q : Γ(tensorPowModule X L (m : ℤ), ⊤)) (u : Γ(redSub Y, ⊤)ˣ) :
    zeroAlong (redSubι Y) L m
      ((u : Γ(redSub Y, ⊤)) • pullbackGlobalSections (redSubι Y) _ q) = zeroSet L q ∩ Y := by
  have hnv : nonvanishingLocus _ ((u : Γ(redSub Y, ⊤)) • pullbackGlobalSections (redSubι Y) _ q) =
      (redSubι Y).base ⁻¹' nonvanishingLocus _ q := by
    rw [nv_smul_unit,
      ← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
  unfold zeroAlong
  rw [hnv, ← Set.preimage_compl, Set.image_preimage_eq_inter_range, range_redSubι hY]
  rfl

/-- **8.7.6**: if `q ∈ Γ(X, L^m)` has `Z(q) ∩ Z = H ∩ Z` and `u ∈ Γ(Z, 𝒪)ˣ`, then
`u|_T · q|_T ∈ R^Z_{Z∩W}(H, L)`. -/
theorem mem_RZ_of_unit_smul (hZ : IsClosed Z) (m : ℕ) (hm : 0 < m)
    (q : Γ(tensorPowModule X L (m : ℤ), ⊤))
    (H : CodimOne X) (hq : zeroSet L q ∩ Z = PD H ∩ Z) (u : Γ(redSub Z, ⊤)ˣ) :
    (⟨m, ((unitsMap Z W (fstI Z W) u : Γ(interSch Z W, ⊤))) • resT L Z W q⟩ :
      Σ m : ℕ, SecAlong (ιT Z W) L m) ∈ RZ L Z W H := by
  refine ⟨hm, (u : Γ(redSub Z, ⊤)) • pullbackGlobalSections (redSubι Z) _ q,
    (zeroAlong_unit_smul L hZ q u).trans hq, ?_⟩
  exact resAlong_unit_smul L (redSubι Z) (Limits.pullback.fst (redSubι Z) (redSubι W)) q u

theorem resW_unit_smul_aux (ι : interSch Z W ⟶ X) (e : Limits.pullback.snd (redSubι Z) (redSubι W) ≫
    redSubι W = ι) {m : ℕ} (q : Γ(tensorPowModule X L (m : ℤ), ⊤)) (u : Γ(redSub W, ⊤)) :
    (congrArg (fun ι => SecAlong ι L m) e).mp
      (resAlong (redSubι W) (Limits.pullback.snd (redSubι Z) (redSubι W)) L m
        (u • pullbackGlobalSections (redSubι W) _ q)) =
      (sndI Z W).appTop u • pullbackGlobalSections ι _ q := by
  subst e
  exact resAlong_unit_smul L (redSubι W) (Limits.pullback.snd (redSubι Z) (redSubι W)) q u

/-- **8.7.6**, the same on `W`. -/
theorem mem_RW_of_unit_smul (hW : IsClosed W) (m : ℕ) (hm : 0 < m)
    (q : Γ(tensorPowModule X L (m : ℤ), ⊤))
    (H : CodimOne X) (hq : zeroSet L q ∩ W = PD H ∩ W) (u : Γ(redSub W, ⊤)ˣ) :
    (⟨m, ((unitsMap Z W (sndI Z W) u : Γ(interSch Z W, ⊤))) • resT L Z W q⟩ :
      Σ m : ℕ, SecAlong (ιT Z W) L m) ∈ RW L Z W H := by
  refine ⟨hm, (u : Γ(redSub W, ⊤)) • pullbackGlobalSections (redSubι W) _ q,
    (zeroAlong_unit_smul L hW q u).trans hq, ?_⟩
  exact resW_unit_smul_aux L Z W (ιT Z W) (snd_comp_eq Z W) q u

end KLOS.Link.LP

end
