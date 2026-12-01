module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Steps

set_option maxSynthPendingDepth 3

/-!
# `ExistsLift` from `exists_goodLift` / `exists_goodLift_curve` (book 8.7.7, Step 2)

`exists_goodLift` and `exists_goodLift_curve` (Nodes.lean) avoid a finite set `S` disjoint from `T`;
points of `S` inside `T` are avoided automatically since `s|_T` vanishes nowhere, so we apply them
to `S \ T`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.LP

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

/-- The statement of `exists_goodLift` (with `IsGoodLift` unfolded). -/
def GoodLiftStmt {n r : ℕ} (_h : Hr X k f n r) (L : X.Modules) [IsInvertibleModule X L]
    (_hL : IsAmple X L) : Prop :=
  ∀ (S : Set X), S.Finite → ∀ {T : Scheme.{u}} (ι : T ⟶ X)
    [IsClosedImmersion ι] [IsFinite (ι ≫ f)], Disjoint S (Set.range ι) →
    ∀ (Ws : Set (Set X)), Ws.Finite →
    (∀ W ∈ Ws, IsClosed W ∧ IsIrreducible W ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim W) →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ τ : SecAlong ι L m, nonvanishingLocus _ τ = Set.univ →
      ∃ (H : CodimOne X) (s : Γ(tensorPowModule X L (m : ℤ), ⊤)),
        (pullbackGlobalSections ι _) s = τ ∧ (nonvanishingLocus _ s)ᶜ = PD H ∧
          Disjoint (PD H) S ∧ ∀ W ∈ Ws, IsIrreducible (W ∩ PD H)

/-- The statement of `exists_goodLift_curve` (with `IsGoodLift` unfolded). -/
def GoodLiftCurveStmt {n r : ℕ} (_h : Hr X k f n r) (L : X.Modules) [IsInvertibleModule X L]
    (_hL : IsAmple X L) : Prop :=
  ∀ (S : Set X), S.Finite → ∀ (C : Set X), IsClosed C ∧ IsIrreducible C →
    topologicalKrullDim C = 1 → ∀ {T : Scheme.{u}} (g : T ⟶ redSub C)
    [IsClosedImmersion g] [IsFinite (g ≫ redSubι C ≫ f)],
    Disjoint S (Set.range (g ≫ redSubι C)) → ∀ (Ws : Set (Set X)), Ws.Finite →
    (∀ W ∈ Ws, IsClosed W ∧ IsIrreducible W ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim W) →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ τ : SecAlong (g ≫ redSubι C) L m,
      nonvanishingLocus _ τ = Set.univ →
      ∃ (H : CodimOne X) (s : Γ(tensorPowModule X L (m : ℤ), ⊤)),
        ((pullbackGlobalSections (g ≫ redSubι C) _) s = τ ∧ (nonvanishingLocus _ s)ᶜ = PD H ∧
          Disjoint (PD H) S ∧ ∀ W ∈ Ws, IsIrreducible (W ∩ PD H)) ∧ ∃ c : X, C ∩ PD H = {c}

theorem avoid_of_diff {T0 S : Set X} (H : CodimOne X) (hHT : Disjoint (PD H) T0)
    (hHS : Disjoint (PD H) (S \ T0)) : Disjoint (PD H) S := by
  rw [Set.disjoint_left] at hHT hHS ⊢
  intro p hpH hpS
  by_cases hp : p ∈ T0
  · exact hHT hpH hp
  · exact hHS hpH ⟨hpS, hp⟩

theorem cast_pullbackGlobalSections {T : Scheme.{u}} {ι₁ ι₂ : T ⟶ X} (e : ι₁ = ι₂)
    (L : X.Modules) [IsInvertibleModule X L] {m : ℕ} (s : Γ(tensorPowModule X L (m : ℤ), ⊤)) :
    (congrArg (fun ι => SecAlong ι L m) e).mp (pullbackGlobalSections ι₁ _ s) =
      pullbackGlobalSections ι₂ _ s := by
  subst e; rfl

theorem nonvanishingLocus_cast {T : Scheme.{u}} {ι₁ ι₂ : T ⟶ X} (e : ι₁ = ι₂)
    (L : X.Modules) [IsInvertibleModule X L] {m : ℕ} (x : SecAlong ι₁ L m) :
    nonvanishingLocus _ ((congrArg (fun ι => SecAlong ι L m) e).mp x) = nonvanishingLocus _ x := by
  subst e; rfl

theorem cast_cancel {T : Scheme.{u}} {ι₁ ι₂ : T ⟶ X} (e : ι₁ = ι₂)
    (L : X.Modules) [IsInvertibleModule X L] {m : ℕ} (x : SecAlong ι₂ L m) :
    (congrArg (fun ι => SecAlong ι L m) e).mp ((congrArg (fun ι => SecAlong ι L m) e.symm).mp x) =
      x := by
  subst e; rfl

/-- **Step 2 of 8.7.7** from `exists_goodLift` and `exists_goodLift_curve`. -/
theorem exists_lift_of_goodLift {n r : ℕ} (h : Hr X k f n r) (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L) (hgl : GoodLiftStmt h L hL)
    (hglc : IsHilbertian k → GoodLiftCurveStmt h L hL) : ExistsLift h L hL := by
  intro S hS Z W hZ hW hdim Y hY g hg hYdim a ha s₀ h₀ σ
  haveI : IsProper f := h.np.isProper
  haveI : IsFinite (ιT Z W ≫ f) := isFinite_interSch hZ.1 hW.1 hdim
  set S₁ : Set X := S \ (Z ∩ W) with hS₁def
  have hS₁ : S₁.Finite := hS.diff
  have hS₁H : ∀ H : CodimOne X, Disjoint (PD H) (Z ∩ W) → Disjoint (PD H) S₁ →
      Disjoint (PD H) S := fun H hT hS' => avoid_of_diff H hT hS'
  have hdisj : Disjoint S₁ (Set.range (ιT Z W)) := by
    rw [range_ιT hZ.1 hW.1, Set.disjoint_left]
    exact fun p hp => hp.2
  -- the finishing step, once a good lift in degree `d ≥ m₀` is produced
  have hz0 : ∀ (N d : ℕ) (t : Γ(tensorPowModule X L (d : ℤ), ⊤)), IsPow L s₀ N t →
      Disjoint (zeroSet L t) (Z ∩ W) := fun N d t ht => by
    rw [ht.zeroSet_eq]; exact h₀
  have finish : ∀ (N d : ℕ) (t s : Γ(tensorPowModule X L (d : ℤ), ⊤)) (H : CodimOne X),
      IsPow L s₀ N t → pullbackGlobalSections (ιT Z W) _ s =
        ((σ ^ N : Γ(interSch Z W, ⊤)ˣ) : Γ(interSch Z W, ⊤)) • resT L Z W t →
      (nonvanishingLocus _ s)ᶜ = PD H → Disjoint (PD H) S₁ → IsIrreducible (Y ∩ PD H) →
      ∃ (N d : ℕ) (t s₁ : Γ(tensorPowModule X L (d : ℤ), ⊤)), IsPow L s₀ N t ∧
        RatioT L Z W t s₁ (σ ^ N) ∧ ∃ H : CodimOne X, zeroSet L s₁ = PD H ∧ Disjoint (PD H) S ∧
          IsIrreducible (Y ∩ PD H) := by
    intro N d t s H ht hres hzero hdS hirr
    have hratio : RatioT L Z W t s (σ ^ N) := hres
    have hT : Disjoint (PD H) (Z ∩ W) := by
      have := disjoint_zeroSet_of_ratio L Z W hratio (hz0 N d t ht)
      rwa [show zeroSet L s = PD H from hzero] at this
    exact ⟨N, d, t, s, ht, hratio, H, hzero, hS₁H H hT hdS, hirr⟩
  rcases hYdim with h2 | ⟨hdim1, hk⟩
  · -- surface case
    obtain ⟨m₀, hm₀⟩ := hgl S₁ hS₁ (ιT Z W) hdisj {Y} (Set.finite_singleton Y) (by
      intro W' hW'
      rw [Set.mem_singleton_iff] at hW'
      subst hW'
      exact ⟨hY.1, hY.2, h2⟩)
    obtain ⟨d, t, ht⟩ := exists_isPow s₀ (m₀ + 1) (by omega)
    have hd : m₀ ≤ d := by
      rw [ht.degree_eq]; nlinarith
    have hnv : nonvanishingLocus _ (((σ ^ (m₀ + 1) : Γ(interSch Z W, ⊤)ˣ) :
        Γ(interSch Z W, ⊤)) • resT L Z W t) = Set.univ := by
      rw [nv_smul_unit]
      exact nv_resT_eq_univ hZ.1 hW.1 t (hz0 _ _ t ht)
    obtain ⟨H, s, hs1, hs2, hs3, hs4⟩ := hm₀ d hd _ hnv
    exact finish _ d t s H ht hs1 hs2 hs3 (hs4 Y (Set.mem_singleton Y))
  · -- curve case
    haveI : IsClosedImmersion (g ≫ redSubι Y) := by rw [hg]; infer_instance
    haveI : IsClosedImmersion g := IsClosedImmersion.of_comp g (redSubι Y)
    haveI : IsFinite (g ≫ redSubι Y ≫ f) := by rw [← Category.assoc, hg]; infer_instance
    have hdisj' : Disjoint S₁ (Set.range (g ≫ redSubι Y)) := by rw [hg]; exact hdisj
    obtain ⟨m₀, hm₀⟩ := hglc hk S₁ hS₁ Y hY hdim1 g hdisj' ∅ Set.finite_empty (by simp)
    obtain ⟨d, t, ht⟩ := exists_isPow s₀ (m₀ + 1) (by omega)
    have hd : m₀ ≤ d := by
      rw [ht.degree_eq]; nlinarith
    set τ : SecAlong (ιT Z W) L d := ((σ ^ (m₀ + 1) : Γ(interSch Z W, ⊤)ˣ) :
        Γ(interSch Z W, ⊤)) • resT L Z W t with hτ
    have hnv : nonvanishingLocus _ τ = Set.univ := by
      rw [hτ, nv_smul_unit]
      exact nv_resT_eq_univ hZ.1 hW.1 t (hz0 _ _ t ht)
    obtain ⟨H, s, ⟨hs1, hs2, hs3, hs4⟩, c, hc⟩ := hm₀ d hd
      ((congrArg (fun ι => SecAlong ι L d) hg.symm).mp τ)
      (by rw [nonvanishingLocus_cast hg.symm L τ]; exact hnv)
    refine finish _ d t s H ht ?_ hs2 hs3 ?_
    · have := cast_pullbackGlobalSections hg L s
      rw [hs1, cast_cancel hg L τ] at this
      exact this.symm
    · rw [hc]; exact isIrreducible_singleton

end KLOS.Link.LP

end
