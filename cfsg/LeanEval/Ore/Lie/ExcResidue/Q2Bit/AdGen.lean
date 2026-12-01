module

public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfEquiv
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.F4Comm

/-!
# Conjugation of `pinnedE α` by a Levi root element: general commutator-factor form

`ad_core`: if `⁅x_γ(s), x_α(1)⁆ = z` with `z - 1 - P ∈ Sh(ρα+1)` (`P` homogeneous of degree `ρ α`)
then `Ad(x_γ(s)) E_α = E_α + P`.  `ad_list`: the case `z` a list product of root elements of degree
`q ρ α`, `q ≥ 1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall.Fpf

variable {τ : Tag} {K : Type} [Field K]

theorem ad_core (ρ : (Fin τ.rank → ℤ) → ℤ) (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v)
    {γ α : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) (hα : IsRoot τ α) (hγ0 : ρ γ = 0) (hα1 : 1 ≤ ρ α)
    (s : K) (P Zo : Module.End K (RootModule τ K))
    (hPh : HomDeg (fun a => ρ (labelWt τ a)) (ρ α) P)
    (hPs : Sh (fun a => ρ (labelWt τ a)) (ρ α) P)
    (hZ : Sh (fun a => ρ (labelWt τ a)) (ρ α + 1) (Zo - 1 - P))
    (key : (pinnedX τ K γ s : Module.End K (RootModule τ K)) *
        (pinnedX τ K α 1 : Module.End K (RootModule τ K)) *
        (((pinnedX τ K γ s)⁻¹ : (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) =
      Zo * (pinnedX τ K α 1 : Module.End K (RootModule τ K))) :
    (pinnedX τ K γ s : Module.End K (RootModule τ K)) * pinnedE τ K α *
        (((pinnedX τ K γ s)⁻¹ : (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) =
      pinnedE τ K α + P := by
  classical
  set φ : Label τ → ℤ := fun a => ρ (labelWt τ a) with hφ
  set F := filt_Sh (τ := τ) (K := K) φ
  set g := pinnedX τ K γ s with hg
  set x := pinnedX τ K α 1 with hx
  set G : Module.End K (RootModule τ K) := (g : Module.End K (RootModule τ K)) with hG
  set Gi : Module.End K (RootModule τ K) :=
    ((g⁻¹ : (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) with hGi
  set X : Module.End K (RootModule τ K) := (x : Module.End K (RootModule τ K)) with hX
  set E := pinnedE τ K α with hE
  have hGGi : G * Gi = 1 := by simp only [hG, hGi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨hXa, hXb⟩ := pinned_parts ρ hρ hα hα1 (1 : K)
  rw [one_smul] at hXb
  have hXsh0 : Sh φ 0 X := by
    have : X = 1 + (X - 1) := by abel
    rw [this]
    exact F.add (sh_one φ) (F.mono (by omega) hXa)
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


/-- Product of the root elements of a factor list `(β, c, q)`. -/
@[expose] def facProd (τ : Tag) (K : Type) [Field K] (F : List ((Fin τ.rank → ℤ) × K × ℕ)) :
    Module.End K (RootModule τ K) :=
  (F.map fun f => (pinnedX τ K f.1 f.2.1 : Module.End K (RootModule τ K))).prod

/-- The leading part: the `q = 1` terms `c • E_β`. -/
@[expose] def facLead (τ : Tag) (K : Type) [Field K] (F : List ((Fin τ.rank → ℤ) × K × ℕ)) :
    Module.End K (RootModule τ K) :=
  (F.map fun f => if f.2.2 = 1 then f.2.1 • pinnedE τ K f.1 else 0).sum

theorem facProd_parts (ρ : (Fin τ.rank → ℤ) → ℤ) (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v)
    {α : Fin τ.rank → ℤ} (hα1 : 1 ≤ ρ α) :
    ∀ F : List ((Fin τ.rank → ℤ) × K × ℕ),
      (∀ f ∈ F, IsRoot τ f.1 ∧ 1 ≤ f.2.2 ∧ ρ f.1 = f.2.2 * ρ α) →
      Sh (fun a => ρ (labelWt τ a)) (ρ α) (facProd τ K F - 1) ∧
      Sh (fun a => ρ (labelWt τ a)) (ρ α + 1) (facProd τ K F - 1 - facLead τ K F) ∧
      HomDeg (fun a => ρ (labelWt τ a)) (ρ α) (facLead τ K F) := by
  intro F
  induction F with
  | nil =>
    intro _
    simp only [facProd, facLead, List.map_nil, List.prod_nil, List.sum_nil, sub_self]
    exact ⟨(filt_Sh (τ := τ) (K := K) _).zero _, (filt_Sh (τ := τ) (K := K) _).zero _,
      homDeg_zero _ _⟩
  | cons f F ih =>
    intro hF
    obtain ⟨ihA, ihB, ihC⟩ := ih (fun g hg => hF g (List.mem_cons_of_mem _ hg))
    obtain ⟨hroot, hq, hdeg⟩ := hF f (List.mem_cons_self ..)
    set φ : Label τ → ℤ := fun a => ρ (labelWt τ a) with hφ
    set FF := filt_Sh (τ := τ) (K := K) φ
    have hρβ : ρ α ≤ ρ f.1 := by rw [hdeg]; nlinarith
    have hρβ1 : 1 ≤ ρ f.1 := by omega
    obtain ⟨hXa, hXb⟩ := pinned_parts (K := K) ρ hρ hroot hρβ1 f.2.1
    set X : Module.End K (RootModule τ K) := (pinnedX τ K f.1 f.2.1 : Module.End K (RootModule τ K))
    set Pf : Module.End K (RootModule τ K) := if f.2.2 = 1 then f.2.1 • pinnedE τ K f.1 else 0 with hPf
    have hA : Sh φ (ρ α) (X - 1) := FF.mono hρβ hXa
    have hB : Sh φ (ρ α + 1) (X - 1 - Pf) := by
      by_cases hq1 : f.2.2 = 1
      · rw [hPf, if_pos hq1]
        have : ρ f.1 = ρ α := by rw [hdeg, hq1]; simp
        rw [this] at hXb
        exact hXb
      · rw [hPf, if_neg hq1, sub_zero]
        have hq2 : 2 ≤ f.2.2 := by omega
        have : ρ α + 1 ≤ ρ f.1 := by rw [hdeg]; nlinarith
        exact FF.mono this hXa
    have hPh : HomDeg φ (ρ α) Pf := by
      by_cases hq1 : f.2.2 = 1
      · rw [hPf, if_pos hq1]
        have : ρ f.1 = ρ α := by rw [hdeg, hq1]; simp
        have h := homDeg_pinnedE (K := K) ρ hρ hroot
        rw [this] at h
        exact homDeg_smul _ h
      · rw [hPf, if_neg hq1]; exact homDeg_zero _ _
    have hprod : facProd τ K (f :: F) = X * facProd τ K F := by
      simp only [facProd, List.map_cons, List.prod_cons]; rfl
    have hlead : facLead τ K (f :: F) = Pf + facLead τ K F := by simp [facLead, hPf]
    rw [hprod, hlead]
    refine ⟨?_, ?_, homDeg_add hPh ihC⟩
    · have e : X * facProd τ K F - 1 = (X - 1) + (facProd τ K F - 1) +
          (X - 1) * (facProd τ K F - 1) := by noncomm_ring
      rw [e]
      exact FF.add (FF.add hA ihA) (FF.mono (by omega) (FF.mul hA ihA))
    · have e : X * facProd τ K F - 1 - (Pf + facLead τ K F) = (X - 1 - Pf) +
          (facProd τ K F - 1 - facLead τ K F) + (X - 1) * (facProd τ K F - 1) := by noncomm_ring
      rw [e]
      exact FF.add (FF.add hB ihB) (FF.mono (by omega) (FF.mul hA ihA))

theorem ad_list (ρ : (Fin τ.rank → ℤ) → ℤ) (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v)
    {γ α : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) (hα : IsRoot τ α) (hγ0 : ρ γ = 0) (hα1 : 1 ≤ ρ α)
    (s : K) (F : List ((Fin τ.rank → ℤ) × K × ℕ))
    (hF : ∀ f ∈ F, IsRoot τ f.1 ∧ 1 ≤ f.2.2 ∧ ρ f.1 = f.2.2 * ρ α)
    (key : (pinnedX τ K γ s : Module.End K (RootModule τ K)) *
        (pinnedX τ K α 1 : Module.End K (RootModule τ K)) *
        (((pinnedX τ K γ s)⁻¹ : (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) =
      facProd τ K F * (pinnedX τ K α 1 : Module.End K (RootModule τ K))) :
    (pinnedX τ K γ s : Module.End K (RootModule τ K)) * pinnedE τ K α *
        (((pinnedX τ K γ s)⁻¹ : (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) =
      pinnedE τ K α + facLead τ K F := by
  obtain ⟨h1, h2, h3⟩ := facProd_parts ρ hρ hα1 F hF
  exact ad_core ρ hρ hγ hα hγ0 hα1 s _ _ h3 (sh_of_hom h3) h2 key

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
