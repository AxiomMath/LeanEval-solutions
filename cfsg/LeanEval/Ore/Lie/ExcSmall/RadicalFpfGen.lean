module

public import LeanEval.Ore.Lie.ExcSmall.RadicalFpf
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfGenLead

/-!
# Fixed-point-freeness on the radical for an arbitrary Levi element

`c ∈ parabolicLevi` centralises no non-trivial element of the (opposite) radical as soon as the
only elements of `adGraded d = span {pinnedE α : level α = d}` commuting with `c` are `0`,
for `1 ≤ d ≤ m`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

/-- `W_d`: span of the root operators `pinnedE α` of parabolic level `d`. -/
@[expose] def adGraded (τ : Tag) (K : Type) [Field K] (J : Set (Fin τ.rank)) (d : ℤ) :
    Submodule K (Module.End K (RootModule τ K)) :=
  Submodule.span K {A | ∃ α, IsRoot τ α ∧ parabolicDegree τ J α = d ∧ A = pinnedE τ K α}

end CFSG.LeanEval.Ore.ExcSmall

namespace CFSG.LeanEval.Ore.ExcSmall.Fpf

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

theorem entry_of_apply {f : Module.End K (RootModule τ K)} {u : RootModule τ K} {a : Label τ}
    (h : f u a ≠ 0) : ∃ b, u b ≠ 0 ∧ f (Finsupp.single b 1) a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  conv_lhs => rw [← Finsupp.sum_single u]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [← mul_one (u b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
    smul_eq_mul]
  by_cases hub : u b = 0
  · simp [hub]
  · rw [hcon b hub, mul_zero]

theorem sh_apply {φ : Label τ → ℤ} {k d : ℤ} {f : Module.End K (RootModule τ K)}
    (hf : Sh φ k f) {u : RootModule τ K}
    (hu : u ∈ Finsupp.supported K K {a | φ a = d}) {a : Label τ} (h : f u a ≠ 0) :
    d + k ≤ φ a := by
  obtain ⟨b, hb, hfb⟩ := entry_of_apply h
  have := hf a b hfb
  have hb' := (Finsupp.mem_supported K u).1 hu (Finsupp.mem_support_iff.2 hb)
  simp only [Set.mem_setOf_eq] at hb'
  omega

theorem hom_apply {φ : Label τ → ℤ} {k d : ℤ} {f : Module.End K (RootModule τ K)}
    (hf : HomDeg φ k f) {u : RootModule τ K}
    (hu : u ∈ Finsupp.supported K K {a | φ a = d}) :
    f u ∈ Finsupp.supported K K {a | φ a = d + k} := by
  rw [Finsupp.mem_supported]
  intro a ha
  obtain ⟨b, hb, hfb⟩ := entry_of_apply (Finsupp.mem_support_iff.1 ha)
  have := hf a b hfb
  have hb' := (Finsupp.mem_supported K u).1 hu (Finsupp.mem_support_iff.2 hb)
  simp only [Set.mem_setOf_eq] at hb' ⊢
  omega

/-- If `c` preserves the grading and commutes with `n = A + R`, `A` homogeneous of degree `h` and
`R` of shift `> h`, then `c` commutes with `A`. -/
theorem commute_of_lead (φ : Label τ → ℤ) (c n A R : Module.End K (RootModule τ K)) (h : ℤ)
    (hcP : ∀ i, c (Finsupp.single i 1) ∈ Finsupp.supported K K {a | φ a = φ i})
    (hnc : c * n = n * c) (hA : HomDeg φ h A) (hR : Sh φ (h + 1) R) (hn : n = A + R) :
    c * A = A * c := by
  have hcom := proj_comm φ c hcP
  have key : ∀ (d : ℤ) (u : RootModule τ K), u ∈ Finsupp.supported K K {a | φ a = d} →
      proj K φ (d + h) (n u) = A u := by
    intro d u hu
    rw [hn, LinearMap.add_apply, map_add]
    have h1 : proj K φ (d + h) (A u) = A u := by
      have := proj_eq_of_mem_supported φ (d + h) (d + h) (hom_apply hA hu)
      simpa using this
    have h2 : proj K φ (d + h) (R u) = 0 := by
      ext a
      rw [proj_apply, Finsupp.zero_apply]
      split_ifs with ha
      · by_contra hne
        have := sh_apply hR hu hne
        omega
      · rfl
    rw [h1, h2, add_zero]
  refine lin_ext fun i => ?_
  have hv : (Finsupp.single i 1 : RootModule τ K) ∈ Finsupp.supported K K {a | φ a = φ i} :=
    Finsupp.single_mem_supported K 1 rfl
  have hcv := hcP i
  have hpc : ∀ x, proj K φ (φ i + h) (c x) = c (proj K φ (φ i + h) x) := fun x =>
    congrArg (fun f : Module.End K (RootModule τ K) => f x) (hcom (φ i + h))
  rw [Module.End.mul_apply, Module.End.mul_apply, ← key _ _ hv, ← key _ _ hcv, ← hpc,
    ← Module.End.mul_apply c n, hnc, Module.End.mul_apply]

theorem fpf_of_rep_graded (ρ : (Fin τ.rank → ℤ) → ℤ)
    (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v) (m : ℕ)
    (S : Set (Fin τ.rank → ℤ))
    (hS : ∀ α ∈ S, IsRoot τ α ∧ 1 ≤ ρ α ∧ ρ α ≤ m)
    (Q : Subgroup (ModGL τ K))
    (hrep : ∀ y ∈ Q, ∃ L : List ((Fin τ.rank → ℤ) × K), (L.map Prod.fst).Nodup ∧
      (∀ p ∈ L, p.1 ∈ S) ∧ y = (L.map fun p => pinnedX τ K p.1 p.2).prod)
    (c : ModGL τ K)
    (hc : ∀ i : Label τ, (c : Module.End K (RootModule τ K)) (Finsupp.single i 1) ∈
      Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = ρ (labelWt τ i)})
    (hW : ∀ d : ℤ, 1 ≤ d → d ≤ m → ∀ A ∈ Submodule.span K
        {B : Module.End K (RootModule τ K) | ∃ α, IsRoot τ α ∧ ρ α = d ∧ B = pinnedE τ K α},
      (c : Module.End K (RootModule τ K)) * A = A * (c : Module.End K (RootModule τ K)) → A = 0) :
    ∀ y ∈ Q, c * y = y * c → y = 1 := by
  intro y hy hcomm
  obtain ⟨L, hnd, hLS, rfl⟩ := hrep y hy
  by_cases hne : ∃ p ∈ L, p.2 ≠ 0
  swap
  · push Not at hne
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rw [hne p hp, pinnedX_zero]
  exfalso
  obtain ⟨h, h1, hm, A, hAs, hRs, a, b, hAab⟩ := lead_gen (K := K) ρ hρ (m : ℤ) L hnd
    (fun p hp => ⟨(hS _ (hLS p hp)).1, (hS _ (hLS p hp)).2.1, (hS _ (hLS p hp)).2.2⟩) hne
  set Y : Module.End K (RootModule τ K) :=
    (((L.map fun p => pinnedX τ K p.1 p.2).prod : ModGL τ K) : Module.End K (RootModule τ K))
    with hY
  have hYe : Y = (L.map fun p => (pinnedX τ K p.1 p.2 : Module.End K (RootModule τ K))).prod := by
    rw [hY]
    exact map_list_prod (Units.coeHom (Module.End K (RootModule τ K))) _ |>.trans (by
      rw [List.map_map]; rfl)
  rw [← hYe] at hRs
  have hcn : (c : Module.End K (RootModule τ K)) * (Y - 1) = (Y - 1) * c := by
    have := congrArg (fun u : ModGL τ K => (u : Module.End K (RootModule τ K))) hcomm
    have hc' : Commute (c : Module.End K (RootModule τ K)) Y := this
    exact (hc'.sub_right (Commute.one_right _)).eq
  have hcA := commute_of_lead (fun a => ρ (labelWt τ a)) c (Y - 1) A ((Y - 1) - A) h hc hcn
    (homDeg_of_mem_span ρ hρ h hAs) hRs (by abel)
  have := hW h h1 (by exact_mod_cast hm) A hAs hcA
  rw [this] at hAab
  simp at hAab

end CFSG.LeanEval.Ore.ExcSmall.Fpf

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

theorem radical_fpf_of_graded (J : Set (Fin τ.rank)) (m : ℕ)
    (hm : ∀ α ∈ parabolicRadicalRoots τ J, parabolicDegree τ J α ≤ m)
    (c : ModGL τ K) (hc : c ∈ parabolicLevi τ K J)
    (hgr : ∀ d : ℤ, 1 ≤ d → d ≤ m → ∀ A ∈ adGraded τ K J d,
      (c : Module.End K (RootModule τ K)) * A = A * (c : Module.End K (RootModule τ K)) →
        A = 0) :
    ∀ y ∈ parabolicRadical τ K J, c * y = y * c → y = 1 := by
  have hfin : (parabolicRadicalRoots τ J).Finite :=
    (finite_setOf_isRoot τ).subset (by intro _ hα; exact hα.1.1)
  refine Fpf.fpf_of_rep_graded (fun w => parabolicDegree τ J w)
    (fun u v => parabolicDegree_add J u v) m (parabolicRadicalRoots τ J)
    (fun α hα => ⟨hα.1.1, one_le_parabolicDegree_of_mem hα, hm α hα⟩) _ ?_ c ?_ hgr
  · intro y hy
    obtain ⟨l, hl, hlm⟩ := exists_list_of_finite hfin
    obtain ⟨c, hc⟩ := exists_list_prod_pinnedX_eq K (by intro _ hα; exact hα.1)
      (by intro α hα β hβ a b ha hb hr; exact add_mem_parabolicRadicalRoots hα.1 hβ ha hb hr)
      hl (fun α => hlm α) hy
    refine ⟨l.map fun α => (α, c α), ?_, ?_, ?_⟩
    · simpa [Function.comp_def] using hl
    · intro p hp
      obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hp
      exact (hlm α).1 hα
    · rw [← hc, List.map_map]; rfl
  · intro i
    have h1 := parabolicLevi_preserves hc _ (Fpf.single_mem_graded (K := K) J i)
    rw [parabolicGraded_eq_supported] at h1
    refine Finsupp.supported_mono (fun a ha => ?_) h1
    simp only [gradedLabels, Set.mem_ofPred_eq] at ha
    simp only [Set.mem_setOf_eq, ha]

theorem oppRadical_fpf_of_graded (J : Set (Fin τ.rank)) (m : ℕ)
    (hm : ∀ α ∈ parabolicRadicalRoots τ J, parabolicDegree τ J α ≤ m)
    (c : ModGL τ K) (hc : c ∈ parabolicLevi τ K J)
    (hgr : ∀ d : ℤ, 1 ≤ d → d ≤ m → ∀ A ∈ adGraded τ K J (-d),
      (c : Module.End K (RootModule τ K)) * A = A * (c : Module.End K (RootModule τ K)) →
        A = 0) :
    ∀ y ∈ oppRadical τ K J, c * y = y * c → y = 1 := by
  refine Fpf.fpf_of_rep_graded (fun w => -parabolicDegree τ J w)
    (fun u v => by simp only [parabolicDegree_add J u v]; ring) m (Fpf.oppRoots τ J) (fun α hα => ?_)
    (oppRadical τ K J) (fun y hy => Fpf.opp_rep J y hy) c ?_ ?_
  · have h1 := one_le_parabolicDegree_of_mem hα.2
    have h2 := hm _ hα.2
    rw [parabolicDegree_neg] at h1 h2
    exact ⟨hα.1, by linarith, by linarith⟩
  · intro i
    have h1 := parabolicLevi_preserves hc _ (Fpf.single_mem_graded (K := K) J i)
    rw [parabolicGraded_eq_supported] at h1
    refine Finsupp.supported_mono (fun a ha => ?_) h1
    simp only [gradedLabels, Set.mem_ofPred_eq] at ha
    simp only [Set.mem_setOf_eq, ha]
  · intro d hd1 hdm A hA hcomm
    refine hgr d hd1 hdm A ?_ hcomm
    unfold adGraded
    refine Submodule.span_mono (fun B hB => ?_) hA
    obtain ⟨α, hα, hd, rfl⟩ := hB
    exact ⟨α, hα, by omega, rfl⟩

end CFSG.LeanEval.Ore.ExcSmall
