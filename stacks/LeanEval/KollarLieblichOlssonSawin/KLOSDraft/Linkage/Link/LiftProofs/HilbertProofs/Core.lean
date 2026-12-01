module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.Lin
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.Top
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Geometry

set_option maxSynthPendingDepth 3

/-!
# Core of `exists_hilbert_member` (wiring)

Pencil `a₁ + c b` in the affine translate: `a₁ = a₀ + w₀` with `P` holding cofinitely often along every
line through `a₁` in `W` (`exists_line_cofinite`); `b ∈ W` nonvanishing at the finitely many zeros of
`a₁` on `C` (prime avoidance, `exists_not_mem_finite_union`); the affine chart `C ∩ D(b) = Spec B` with
coordinate `ψ = a₁/b` (`exists_pencil_chart`); Hilbert irreducibility for `B / k[ψ]` (`fibre_single`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift.HP

open KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- Sections of `M` vanishing at every point of `Y` (a `k`-subspace). -/
def vanishOn (M : X.Modules) [IsInvertibleModule X M] (Y : Set X) :
    Submodule k (Stacks.Bertini.globalSections k f M) where
  carrier := {v | ∀ x ∈ Y, x ∉ Stacks.Ample.nonvanishingLocus M (secA v)}
  zero_mem' := by
    intro x _ hx
    have : Stacks.Ample.nonvanishingLocus M (secA (0 : Stacks.Bertini.globalSections k f M)) = ∅ :=
      Stacks.Ample.nonvanishingLocus_zero M
    rw [this] at hx
    exact hx
  add_mem' := by
    intro a b ha hb x hx hxab
    rcases Stacks.Ample.nonvanishingLocus_add_subset M (secA a) (secA b) hxab with h | h
    · exact ha x hx h
    · exact hb x hx h
  smul_mem' := by
    intro c a ha x hx hxc
    have key : Stacks.Ample.nonvanishingLocus M (secA (c • a)) ⊆
        Stacks.Ample.nonvanishingLocus M (secA a) :=
      Stacks.Ample.nonvanishingLocus_smul_subset M (Stacks.Bertini.baseRingHom k f c) (secA a)
    exact ha x hx (key hxc)

theorem mem_vanishOn {M : X.Modules} [IsInvertibleModule X M] {Y : Set X}
    {v : Stacks.Bertini.globalSections k f M} :
    v ∈ vanishOn (f := f) M Y ↔ ∀ x ∈ Y, x ∉ Stacks.Ample.nonvanishingLocus M (secA v) :=
  Iff.rfl

theorem isGeneral_notMem {A : Type*} [AddCommGroup A] [Module k A] (U K : Submodule k A)
    [FiniteDimensional k U] (hK : ¬ U ≤ K) :
    IsGeneral (k := k) (V := U) (fun v => (v : A) ∉ K) := by
  obtain ⟨u, huU, huK⟩ := Set.not_subset.1 hK
  let K' : Submodule k U := K.comap U.subtype
  have hu : (⟨u, huU⟩ : U) ∉ K' := huK
  obtain ⟨φ, hφ, hφK⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  have hφ0 : φ ≠ 0 := fun h => hφ (by simp [h])
  refine (isGeneral_linearForm φ hφ0).mono ?_
  intro v hv hvK
  apply hv
  have : φ v ∈ K'.map φ := ⟨v, hvK, rfl⟩
  rw [hφK] at this
  simpa using this

theorem hilbert_core (h : NPVar X k f) (hk : IsHilbertian k) (M : X.Modules)
    [IsInvertibleModule X M] [FiniteDimensional k (Stacks.Bertini.globalSections k f M)]
    (hM : IsAmple X M)
    (C : Set X) (hC : IsClosed C ∧ IsIrreducible C) (hCdim : topologicalKrullDim C = 1)
    {T : Scheme.{u}} (ι : T ⟶ X) (hCne : ∃ x ∈ C, x ∉ Set.range ι)
    (hgen : ∀ x : X, x ∉ Set.range ι → ∃ s : Γ(M, ⊤), pullbackGlobalSections ι M s = 0 ∧
      x ∈ Stacks.Ample.nonvanishingLocus M s)
    (a₀ : Stacks.Bertini.globalSections k f M)
    (hnv : ∀ y : T, ι y ∈ Stacks.Ample.nonvanishingLocus M (secA a₀))
    (P : Stacks.Bertini.globalSections k f M → Prop)
    (hP : IsGeneral (k := k)
          (V := (LinearMap.ker (resLin (f := f) ι M) ⊔ Submodule.span k {a₀} : Submodule k _))
          (fun v => P v))
    (hscale : ∀ c : k, c ≠ 0 → ∀ v, P v → P (c • v)) :
    ∃ w ∈ LinearMap.ker (resLin (f := f) ι M), P (a₀ + w) ∧
      ∃ c : X, C ∩ KLOS.Bertini.zeroLocus M (secA (a₀ + w)) = {c} := by
  classical
  haveI := h.charZero
  haveI := h.isProper
  haveI := h.isLocallyNoetherian
  haveI : CompactSpace X :=
    QuasiCompact.compactSpace_of_compactSpace f (Y := Spec (.of k))
  set W : Submodule k (Stacks.Bertini.globalSections k f M) := LinearMap.ker (resLin (f := f) ι M)
    with hWdef
  set U : Submodule k (Stacks.Bertini.globalSections k f M) := W ⊔ Submodule.span k {a₀} with hUdef
  set K : Submodule k (Stacks.Bertini.globalSections k f M) := vanishOn (f := f) M C with hKdef
  have hUK : ¬ U ≤ K := by
    obtain ⟨x, hxC, hxι⟩ := hCne
    obtain ⟨s, hs0, hsx⟩ := hgen x hxι
    intro hle
    have hsW : (s : Stacks.Bertini.globalSections k f M) ∈ W := hs0
    exact hle (Submodule.mem_sup_left hsW) x hxC hsx
  have hP₁ : IsGeneral (k := k) (V := U) (fun v => P v ∧ (v : Stacks.Bertini.globalSections k f M) ∉ K) :=
    hP.and (isGeneral_notMem U K hUK)
  have hscale₁ : ∀ c : k, c ≠ 0 → ∀ v : Stacks.Bertini.globalSections k f M,
      (P v ∧ v ∉ K) → (P (c • v) ∧ c • v ∉ K) := by
    intro c hc v hv
    refine ⟨hscale c hc v hv.1, fun hcv => hv.2 ?_⟩
    have := K.smul_mem c⁻¹ hcv
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  obtain ⟨w₀, hw₀W, hline⟩ := exists_line_cofinite U W a₀ rfl (fun v => P v ∧ v ∉ K) hP₁ hscale₁
  set a₁ : Stacks.Bertini.globalSections k f M := a₀ + w₀ with ha₁
  have hP₁a : P a₁ ∧ a₁ ∉ K := by
    have hfin := hline 0 (Submodule.zero_mem _)
    by_contra hc
    have hsub : (Set.univ : Set k) ⊆ {c : k | ¬ (P (a₀ + w₀ + c • (0 : Stacks.Bertini.globalSections k f M)) ∧
        a₀ + w₀ + c • (0 : Stacks.Bertini.globalSections k f M) ∉ K)} := fun c _ => by
      simpa using hc
    exact Set.infinite_univ (hfin.subset hsub)
  have hres : resLin (f := f) ι M a₁ = resLin (f := f) ι M a₀ := by
    have hw0 : resLin (f := f) ι M w₀ = 0 := hw₀W
    rw [ha₁, map_add, hw0, add_zero]
  have ha₁nv : ∀ y : T, ι y ∈ Stacks.Ample.nonvanishingLocus M (secA a₁) := by
    intro y
    have hy : y ∈ Stacks.Ample.nonvanishingLocus _ (pullbackGlobalSections ι M (secA a₀)) := by
      rw [nonvanishingLocus_pullbackGlobalSections]; exact hnv y
    have : pullbackGlobalSections ι M (secA a₁) = pullbackGlobalSections ι M (secA a₀) := hres
    rw [← this, nonvanishingLocus_pullbackGlobalSections] at hy
    exact hy
  -- the zeros of a₁ on C
  set S : Set X := C ∩ (Stacks.Ample.nonvanishingLocus M (secA a₁))ᶜ with hS
  have hSclosed : IsClosed S := by
    rw [hS, compl_nonvanishingLocus_eq M]
    exact hC.1.inter (KLOS.Bertini.Jouanolou.isClosed_zeroLocus _)
  have hSne : S ≠ C := by
    intro hSC
    have hx : ¬ ∀ x ∈ C, x ∉ Stacks.Ample.nonvanishingLocus M (secA a₁) := hP₁a.2
    push Not at hx
    obtain ⟨x, hxC, hxD⟩ := hx
    have : x ∈ S := hSC ▸ hxC
    exact this.2 hxD
  have hSfin : S.Finite :=
    finite_of_proper_closed C S hC hCdim hSclosed Set.inter_subset_left hSne
  obtain ⟨b, hbW, hb⟩ := exists_not_mem_finite_union W hSfin.toFinset
    (fun x => vanishOn (f := f) M {x}) (by
      intro x hx hle
      have hxS : x ∈ S := hSfin.mem_toFinset.1 hx
      have hxι : x ∉ Set.range ι := by
        rintro ⟨y, rfl⟩
        exact hxS.2 (ha₁nv y)
      obtain ⟨s, hs0, hsx⟩ := hgen x hxι
      have hsW : (s : Stacks.Bertini.globalSections k f M) ∈ W := hs0
      exact hle hsW x rfl hsx)
  have hbpf : ∀ x ∈ C, x ∈ Stacks.Ample.nonvanishingLocus M (secA a₁) ∨
      x ∈ Stacks.Ample.nonvanishingLocus M (secA b) := by
    intro x hxC
    by_cases hx : x ∈ Stacks.Ample.nonvanishingLocus M (secA a₁)
    · exact Or.inl hx
    · refine Or.inr ?_
      have hxS : x ∈ S := ⟨hxC, hx⟩
      have := hb x (hSfin.mem_toFinset.2 hxS)
      by_contra hxb
      exact this (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hxb)
  have hs : ∃ x ∈ C, x ∈ Stacks.Ample.nonvanishingLocus M (secA a₁) := by
    have hx : ¬ ∀ x ∈ C, x ∉ Stacks.Ample.nonvanishingLocus M (secA a₁) := hP₁a.2
    push Not at hx
    exact hx
  have hz : ∃ x ∈ C, x ∉ Stacks.Ample.nonvanishingLocus M (secA a₁) := by
    obtain ⟨x, hx, hxC⟩ := Gen.section_meets f M hM (secA a₁) C hC.1 hC.2 (by rw [hCdim])
    exact ⟨x, hxC, hx⟩
  obtain ⟨B, _, _, _, _, ψ, π, hψ0, hψu, hBdim, hfib⟩ :=
    exists_pencil_chart h M hM C hC hCdim.le a₁ b hbpf hs hz
  have hψ : Transcendental k ψ := transcendental_of_nonunit ψ hψ0 hψu
  have hinf := fibre_single hk ψ hψ hBdim
  obtain ⟨a, haS, haP⟩ := (hinf.diff (hline b hbW)).nonempty
  refine ⟨w₀ + a • b, W.add_mem hw₀W (W.smul_mem a hbW), ?_, ?_⟩
  · have : P (a₀ + w₀ + a • b) ∧ a₀ + w₀ + a • b ∉ K := by simpa using haP
    rw [← add_assoc]; exact this.1
  · obtain ⟨p, hp, huniq⟩ := haS
    refine ⟨π p, ?_⟩
    have hset : {q : PrimeSpectrum B | ψ + algebraMap k B a ∈ q.asIdeal} = {p} := by
      ext q
      exact ⟨fun hq => huniq q hq, fun hq => by rw [Set.mem_singleton_iff.1 hq]; exact hp⟩
    have := hfib a
    rw [hset, Set.image_singleton, compl_nonvanishingLocus_eq M] at this
    rw [← add_assoc]
    exact this.symm

end KLOS.Link.Lift.HP

end
