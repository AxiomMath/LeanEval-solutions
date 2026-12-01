module

public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfGenLead
public import CFSG.LieType.Chevalley.RootCommutator
public import CFSG.LieType.Chevalley.ParabolicGradedAction

/-!
# Conjugation of a root operator by a Levi root element

For `γ` a Levi root (parabolic degree `0`) and `α` a root of positive parabolic degree in a
simply-laced type,
`pinnedX γ s * pinnedE α * (pinnedX γ s)⁻¹ = pinnedE α + ε s • pinnedE (γ + α)` (second term
absent if `γ + α` is not a root), where `ε = ±1` is the Chevalley commutator constant.

Proof: compare the shift-`h` parts (`h = degree α`) of the commutator formula
`⁅pinnedX γ s, pinnedX α 1⁆ = pinnedX (γ+α) (ε s)`; no Lie bracket is used.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall.Fpf

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

theorem homDeg_mul {φ : Label τ → ℤ} {j k : ℤ} {f g : Module.End K (RootModule τ K)}
    (hf : HomDeg φ j f) (hg : HomDeg φ k g) : HomDeg φ (j + k) (f * g) := by
  intro a b h
  rw [Module.End.mul_apply, ← Finsupp.sum_single (g (Finsupp.single b 1)), Finsupp.sum, map_sum,
    Finsupp.finsetSum_apply] at h
  obtain ⟨c, hc, hc'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul] at hc'
  have h1 := hf a c (right_ne_zero_of_mul hc')
  have h2 := hg c b (Finsupp.mem_support_iff.mp hc)
  omega

theorem homDeg_add {φ : Label τ → ℤ} {k : ℤ} {f g : Module.End K (RootModule τ K)}
    (hf : HomDeg φ k f) (hg : HomDeg φ k g) : HomDeg φ k (f + g) := by
  intro a b h
  rw [LinearMap.add_apply, Finsupp.add_apply] at h
  by_cases h1 : f (Finsupp.single b 1) a = 0
  · rw [h1, zero_add] at h; exact hg a b h
  · exact hf a b h1

theorem homDeg_smul {φ : Label τ → ℤ} {k : ℤ} {f : Module.End K (RootModule τ K)} (c : K)
    (hf : HomDeg φ k f) : HomDeg φ k (c • f) := fun a b h => by
  rw [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul] at h
  exact hf a b (right_ne_zero_of_mul h)

theorem homDeg_neg {φ : Label τ → ℤ} {k : ℤ} {f : Module.End K (RootModule τ K)}
    (hf : HomDeg φ k f) : HomDeg φ k (-f) := fun a b h => by
  rw [LinearMap.neg_apply, Finsupp.neg_apply] at h
  exact hf a b (neg_ne_zero.1 h)

theorem homDeg_zero (φ : Label τ → ℤ) (k : ℤ) : HomDeg φ k (0 : Module.End K (RootModule τ K)) :=
  fun a b h => absurd (by simp) h

theorem homDeg_one (φ : Label τ → ℤ) : HomDeg φ 0 (1 : Module.End K (RootModule τ K)) := by
  intro a b h
  have : a = b := by
    by_contra hab
    apply h
    simp [Finsupp.single_apply, hab]
  simp [this]

theorem homDeg_pinnedE (ρ : (Fin τ.rank → ℤ) → ℤ)
    (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v) {α : Fin τ.rank → ℤ}
    (hα : IsRoot τ α) : HomDeg (fun a => ρ (labelWt τ a)) (ρ α) (pinnedE τ K α) := by
  intro a b hab
  have := pinnedE_entry hα hab
  simp only [this, hρ]

theorem homDeg_pinnedX_zero (ρ : (Fin τ.rank → ℤ) → ℤ)
    (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v) {γ : Fin τ.rank → ℤ}
    (hγ : IsRoot τ γ) (h0 : ρ γ = 0) (c : K) :
    HomDeg (fun a => ρ (labelWt τ a)) 0 (pinnedX τ K γ c : Module.End K (RootModule τ K)) := by
  rw [pinnedX_eq_sum]
  have hk : ∀ k : ℕ, HomDeg (fun a => ρ (labelWt τ a)) 0 (c ^ k • pinnedCoeff τ K γ k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [pinnedCoeff_zero] using homDeg_one (K := K) (τ := τ) (fun a => ρ (labelWt τ a))
    · refine homDeg_smul _ (fun a b hab => ?_)
      have := mapsLabelWt_pinnedCoeff (τ := τ) (K := K) hγ hk a b hab
      simp only [this, hρ, rho_nsmul ρ hρ, h0]
      simp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact homDeg_add (homDeg_add (homDeg_add (hk 0) (hk 1)) (hk 2)) (hk 3)

theorem eq_zero_of_hom_sh {φ : Label τ → ℤ} {k : ℤ} {f : Module.End K (RootModule τ K)}
    (hh : HomDeg φ k f) (hs : Sh φ (k + 1) f) : f = 0 := by
  refine lin_ext fun b => ?_
  ext a
  by_contra hne
  have h1 := hh a b hne
  have h2 := hs a b hne
  simp only [LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply] at hne
  omega

theorem sh_one (φ : Label τ → ℤ) : Sh φ 0 (1 : Module.End K (RootModule τ K)) :=
  fun a b h => le_of_eq (by have := homDeg_one (K := K) (τ := τ) φ a b h; omega)


theorem sh_of_hom {φ : Label τ → ℤ} {k : ℤ} {f : Module.End K (RootModule τ K)}
    (hf : HomDeg φ k f) : Sh φ k f :=
  fun a b h => le_of_eq (by have := hf a b h; omega)

open Classical in
theorem ad_pinnedX_pinnedE_rho (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8)
    (ρ : (Fin τ.rank → ℤ) → ℤ) (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v)
    {γ α : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) (hα : IsRoot τ α)
    (hγ0 : ρ γ = 0) (hα1 : 1 ≤ ρ α) (s : K) :
    (pinnedX τ K γ s : Module.End K (RootModule τ K)) * pinnedE τ K α *
        (((pinnedX τ K γ s)⁻¹ : (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) =
      pinnedE τ K α + (if IsRoot τ (γ + α) then
        (((commConst τ γ α (1, 1) : ℤ) : K) * s) • pinnedE τ K (γ + α) else 0) := by
  classical
  set φ : Label τ → ℤ := fun a => ρ (labelWt τ a) with hφ
  set F := filt_Sh (τ := τ) (K := K) φ
  have hne : γ ≠ α := fun h => by
    rw [h] at hγ0; omega
  have hne' : γ ≠ -α := fun h => by
    have h2 := hρ α (-α)
    have h0 : ρ (α + -α) = 0 := by
      have := hρ 0 0
      rw [add_zero] at this
      rw [add_neg_cancel]; omega
    have : ρ γ = - ρ α := by rw [h]; omega
    omega
  obtain ⟨hC, hF⟩ := simply_laced_root_commutator_unit τ hτ hγ hα hne hne'
  have hdeg : ρ (γ + α) = ρ α := by rw [hρ, hγ0, zero_add]
  -- group-level identity
  set g := pinnedX τ K γ s with hg
  set x := pinnedX τ K α 1 with hx
  set P : Module.End K (RootModule τ K) := if IsRoot τ (γ + α) then
        (((commConst τ γ α (1, 1) : ℤ) : K) * s) • pinnedE τ K (γ + α) else 0 with hP
  set z : (Module.End K (RootModule τ K))ˣ := if h : IsRoot τ (γ + α) then
      pinnedX τ K (γ + α) (((commConst τ γ α (1, 1) : ℤ) : K) * s) else 1 with hz
  have hgx : g * x * g⁻¹ = z * x := by
    by_cases hr : IsRoot τ (γ + α)
    · have h1 := (hC hr).2 K s 1
      rw [commutatorElement_def] at h1
      simp only [hz, dif_pos hr]
      rw [mul_one] at h1
      calc g * x * g⁻¹ = (g * x * g⁻¹ * x⁻¹) * x := by group
        _ = _ := by rw [h1]
    · have hcm := hF hr K g (mem_rootSubgroup.2 ⟨s, rfl⟩) x (mem_rootSubgroup.2 ⟨1, rfl⟩)
      simp only [hz, dif_neg hr, one_mul]
      exact hcm.mul_inv_cancel
  set G : Module.End K (RootModule τ K) := (g : Module.End K (RootModule τ K)) with hG
  set Gi : Module.End K (RootModule τ K) :=
    ((g⁻¹ : (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) with hGi
  set X : Module.End K (RootModule τ K) := (x : Module.End K (RootModule τ K)) with hX
  set Zo : Module.End K (RootModule τ K) := (z : Module.End K (RootModule τ K)) with hZo
  set E := pinnedE τ K α with hE
  have key : G * X * Gi = Zo * X := by
    have := congrArg (fun u : (Module.End K (RootModule τ K))ˣ => (u : Module.End K (RootModule τ K))) hgx
    simpa only [Units.val_mul] using this
  have hGGi : G * Gi = 1 := by simp only [hG, hGi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  -- shift data
  obtain ⟨hXa, hXb⟩ := pinned_parts ρ hρ hα hα1 (1 : K)
  rw [one_smul] at hXb
  have hXsh0 : Sh φ 0 X := by
    have : X = 1 + (X - 1) := by abel
    rw [this]
    exact F.add (sh_one φ) (F.mono (by omega) hXa)
  obtain ⟨hPh, hPs, hZ⟩ : HomDeg φ (ρ α) P ∧ Sh φ (ρ α) P ∧ Sh φ (ρ α + 1) (Zo - 1 - P) := by
    by_cases hr : IsRoot τ (γ + α)
    · have hroot := hr
      have hP' : P = (((commConst τ γ α (1, 1) : ℤ) : K) * s) • pinnedE τ K (γ + α) := by
        simp only [hP, if_pos hr]
      have hZo' : Zo = (pinnedX τ K (γ + α) (((commConst τ γ α (1, 1) : ℤ) : K) * s) :
          Module.End K (RootModule τ K)) := by simp only [hZo, hz, dif_pos hr]
      have hh : HomDeg φ (ρ α) P := by
        rw [hP']
        refine homDeg_smul _ ?_
        have := homDeg_pinnedE (K := K) ρ hρ hr
        rwa [hdeg] at this
      refine ⟨hh, sh_of_hom hh, ?_⟩
      have := (pinned_parts (K := K) ρ hρ hr (by rw [hdeg]; exact hα1)
        (((commConst τ γ α (1, 1) : ℤ) : K) * s)).2
      rw [hdeg] at this
      rwa [hZo', hP']
    · have hP0 : P = 0 := by simp only [hP, if_neg hr]
      have hZo1 : Zo = 1 := by simp only [hZo, hz, dif_neg hr, Units.val_one]
      refine ⟨hP0 ▸ homDeg_zero _ _, hP0 ▸ F.zero _, ?_⟩
      rw [hZo1, hP0]; simpa using F.zero _
  have hHE : HomDeg φ (ρ α) E := homDeg_pinnedE ρ hρ hα
  have hHG : HomDeg φ 0 G := homDeg_pinnedX_zero ρ hρ hγ hγ0 s
  have hHGi : HomDeg φ 0 Gi := by
    have : Gi = (pinnedX τ K γ (-s) : Module.End K (RootModule τ K)) := by
      simp only [hGi, hg, pinnedX_neg]
    rw [this]; exact homDeg_pinnedX_zero ρ hρ hγ hγ0 (-s)
  have e1 : G * (X - 1 - E) * Gi = Zo * X - 1 - G * E * Gi := by
    rw [show G * (X - 1 - E) * Gi = G * X * Gi - G * Gi - G * E * Gi by noncomm_ring, key, hGGi]
  have hΔ : G * E * Gi - E - P = (X - 1 - E) + P * E + P * (X - 1 - E) + (Zo - 1 - P) * X -
      G * (X - 1 - E) * Gi := by
    rw [e1]; noncomm_ring
  have hsh : Sh φ (ρ α + 1) (G * E * Gi - E - P) := by
    rw [hΔ]
    refine F.sub (F.add (F.add (F.add hXb ?_) ?_) ?_) ?_
    · exact F.mono (by omega) (F.mul hPs (sh_of_hom hHE))
    · exact F.mono (by omega) (F.mul hPs hXb)
    · have := F.mul hZ hXsh0
      simpa using this
    · have := F.mul (F.mul (sh_of_hom hHG) hXb) (sh_of_hom hHGi)
      simpa using this
  have hhom : HomDeg φ (ρ α) (G * E * Gi - E - P) := by
    have h3 : HomDeg φ (0 + ρ α + 0) (G * E * Gi) := homDeg_mul (homDeg_mul hHG hHE) hHGi
    rw [zero_add, add_zero] at h3
    simp only [sub_eq_add_neg]
    exact homDeg_add (homDeg_add h3 (homDeg_neg hHE)) (homDeg_neg hPh)
  have := eq_zero_of_hom_sh hhom hsh
  rw [sub_sub, sub_eq_zero] at this
  exact this


open Classical in
theorem ad_pinnedX_pinnedE (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8)
    (J : Set (Fin τ.rank)) {γ α : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) (hα : IsRoot τ α)
    (hγ0 : parabolicDegree τ J γ = 0) (hα1 : 1 ≤ parabolicDegree τ J α) (s : K) :
    (pinnedX τ K γ s : Module.End K (RootModule τ K)) * pinnedE τ K α *
        (((pinnedX τ K γ s)⁻¹ : (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) =
      pinnedE τ K α + (if IsRoot τ (γ + α) then
        (((commConst τ γ α (1, 1) : ℤ) : K) * s) • pinnedE τ K (γ + α) else 0) :=
  ad_pinnedX_pinnedE_rho hτ (fun w => parabolicDegree τ J w)
    (fun u v => parabolicDegree_add J u v) hγ hα hγ0 hα1 s

open Classical in
/-- Negative levels. -/
theorem ad_pinnedX_pinnedE_neg (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8)
    (J : Set (Fin τ.rank)) {γ α : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) (hα : IsRoot τ α)
    (hγ0 : parabolicDegree τ J γ = 0) (hα1 : parabolicDegree τ J α ≤ -1) (s : K) :
    (pinnedX τ K γ s : Module.End K (RootModule τ K)) * pinnedE τ K α *
        (((pinnedX τ K γ s)⁻¹ : (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) =
      pinnedE τ K α + (if IsRoot τ (γ + α) then
        (((commConst τ γ α (1, 1) : ℤ) : K) * s) • pinnedE τ K (γ + α) else 0) :=
  ad_pinnedX_pinnedE_rho hτ (fun w => - parabolicDegree τ J w)
    (fun u v => by simp only [parabolicDegree_add J u v]; ring) hγ hα (by simp [hγ0])
    (show 1 ≤ -parabolicDegree τ J α by omega) s

end CFSG.LeanEval.Ore.ExcSmall.Fpf
