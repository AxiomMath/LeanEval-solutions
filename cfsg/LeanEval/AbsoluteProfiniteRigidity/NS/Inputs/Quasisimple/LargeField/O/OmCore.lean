module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Assembly
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Main

/-!
# The orthogonal core `om_core` (node `om_lf_omcore`)

Nine blocks `R⁺, d(SL_m), R⁺, R⁻, R⁺, R⁻, R⁺, R⁻, R⁺` from Bruhat and the small Levi lemma.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem stdLev_one_eq (δ ν : Kˣ) (H : GL κ K) :
    stdLev (m := m) 1 1 δ ν H = levGL (stdA δ) (fun j => ν * (stdA δ j)⁻¹) H := by
  unfold stdLev
  congr 1 <;> funext j <;> simp

theorem omCov_Rp (κ : Type) [Fintype κ] [DecidableEq κ] : ∃ K₀ L : ℕ, ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (m : ℕ) (M₀ : Matrix κ κ K),
    OCov m κ K M₀ (Rp m M₀ : Set (GL (OI m κ) K)) (Rp m M₀ : Set (GL (OI m κ) K)) L := by
  obtain ⟨K₀, L, h⟩ := om_coverRp_CS κ
  refine ⟨K₀, L, fun K _ _ hK m M₀ σ δ ν H hsim => ?_⟩
  exact h K hK m M₀ σ δ ν H (fun i u hu => by
    rw [stdLev_one_eq]
    exact levGL_pres_Rp M₀ _ _ _ _ (by rw [← stdLev_one_eq]; exact hsim i) hu)

theorem omCov_Rm (κ : Type) [Fintype κ] [DecidableEq κ] : ∃ K₀ L : ℕ, ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (m : ℕ) (M₀ : Matrix κ κ K),
    OCov m κ K M₀ (Rm m M₀ : Set (GL (OI m κ) K)) (Rm m M₀ : Set (GL (OI m κ) K)) L := by
  obtain ⟨K₀, L, h⟩ := om_coverRm_CS κ
  refine ⟨K₀, L, fun K _ _ hK m M₀ σ δ ν H hsim => ?_⟩
  exact h K hK m M₀ σ δ ν H (fun i u hu => by
    rw [stdLev_one_eq]
    exact levGL_pres_Rm M₀ _ _ _ _ (by rw [← stdLev_one_eq]; exact hsim i) hu)

theorem omCov_Levi : ∃ K₀ L : ℕ, ∀ (m : ℕ), 3 ≤ m → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (K : Type) [Field K] [Finite K], K₀ < Nat.card K → ∀ (M₀ : Matrix κ κ K),
    OCov m κ K M₀ (Set.range (dSL m κ K) : Set (GL (OI m κ) K))
      (Set.range (dSL m κ K) : Set (GL (OI m κ) K)) L := by
  obtain ⟨K₀, L, h⟩ := om_coverLevi_CS
  exact ⟨K₀, L, fun m hm κ _ _ K _ _ hK M₀ σ δ ν H _ => h m hm κ K hK M₀ σ δ ν H⟩

theorem om_prod_nine {G : Type*} [Group G] (u l p1 m1 p2 m2 p3 r u' : G) :
    prodFin ![u, l, p1, m1, p2, m2, p3, r, u'] = u * l * p1 * m1 * p2 * m2 * p3 * r * u' := by
  simp only [prodFin, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
  simp [mul_assoc]

/-- The small Levi lemma for the admissible matrices `adm`. -/
@[expose] def OSmall (κ : Type) [Fintype κ] [DecidableEq κ]
    (adm : (K : Type) → [Field K] → Matrix κ κ K → Prop) : Prop :=
  ∃ K₄ : ℕ, ∀ (K : Type) [Field K] [Finite K], K₄ < Nat.card K → ∀ (m : ℕ), 3 ≤ m →
    ∀ (M₀ : Matrix κ κ K), adm K M₀ → ∀ l ∈ Lg m M₀, l ∈ OmG m M₀ →
      ∃ (a : Matrix.SpecialLinearGroup (Fin m) K) (u₁ u₃ u₅ u₂ u₄ : GL (OI m κ) K),
        u₁ ∈ Rp m M₀ ∧ u₃ ∈ Rp m M₀ ∧ u₅ ∈ Rp m M₀ ∧ u₂ ∈ Rm m M₀ ∧ u₄ ∈ Rm m M₀ ∧
        l = dSL m κ K a * (u₁ * u₂ * u₃ * u₄ * u₅)

theorem om_core (κ : Type) [Fintype κ] [DecidableEq κ] (hκ : Nonempty κ)
    (adm : (K : Type) → [Field K] → Matrix κ κ K → Prop)
    (hnd : ∀ (K : Type) [Field K] [Finite K] (M₀ : Matrix κ κ K), adm K M₀ → (M₀ + M₀ᵀ).det ≠ 0)
    (hsmall : OSmall κ adm) :
    ∃ K₀ L : ℕ, ∀ (K : Type) [Field K] [Finite K], K₀ < Nat.card K →
    ∀ (m : ℕ), 3 ≤ m → ∀ (M₀ : Matrix κ κ K), adm K M₀ →
    OCov m κ K M₀ (OmG m M₀ : Set (GL (OI m κ) K)) (OmG m M₀ : Set (GL (OI m κ) K)) L := by
  obtain ⟨K₁, L₁, hP⟩ := omCov_Rp κ
  obtain ⟨K₂, L₂, hM⟩ := omCov_Rm κ
  obtain ⟨K₃, L₃, hL⟩ := omCov_Levi
  obtain ⟨K₄, hSL⟩ := hsmall
  refine ⟨max (max K₁ K₂) (max K₃ K₄), 9 * (L₁ + L₂ + L₃), fun K _ _ hK m hm M₀ hadm => ?_⟩
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (by omega) hK
  have hK2 : K₂ < Nat.card K := lt_of_le_of_lt (by omega) hK
  have hK3 : K₃ < Nat.card K := lt_of_le_of_lt (by omega) hK
  have hK4 : K₄ < Nat.card K := lt_of_le_of_lt (by omega) hK
  have hX : ∀ S : Set (GL (OI m κ) K), S ⊆ (OmG m M₀ : Set (GL (OI m κ) K)) →
      OCov m κ K M₀ S S (L₁ + L₂ + L₃) → OCov m κ K M₀ S (OmG m M₀ : Set (GL (OI m κ) K)) (L₁ + L₂ + L₃) :=
    fun S hS h => h.mono_set subset_rfl hS
  have hRp : Rp m M₀ ≤ OmG m M₀ := fun r hr => (om_Rp_isCommProd M₀ hm hr).1
  have hRm : Rm m M₀ ≤ OmG m M₀ := fun r hr => (om_Rm_isCommProd M₀ hm hr).1
  have hdS : Set.range (dSL m κ K) ⊆ (OmG m M₀ : Set (GL (OI m κ) K)) := by
    rintro _ ⟨a, rfl⟩; exact dSL_mem_OmG M₀ hm a
  have c1 : OCov m κ K M₀ (Rp m M₀ : Set _) (OmG m M₀ : Set _) (L₁ + L₂ + L₃) :=
    ((hP K hK1 m M₀).mono_set subset_rfl hRp).mono (one_mem (OmG m M₀)) (by omega)
  have c2 : OCov m κ K M₀ (Rm m M₀ : Set _) (OmG m M₀ : Set _) (L₁ + L₂ + L₃) :=
    ((hM K hK2 m M₀).mono_set subset_rfl hRm).mono (one_mem (OmG m M₀)) (by omega)
  have c3 : OCov m κ K M₀ (Set.range (dSL m κ K) : Set _) (OmG m M₀ : Set _) (L₁ + L₂ + L₃) :=
    ((hL m hm κ K hK3 M₀).mono_set subset_rfl hdS).mono (one_mem (OmG m M₀)) (by omega)
  let S : Fin 9 → Set (GL (OI m κ) K) := ![(Rp m M₀ : Set _), Set.range (dSL m κ K), (Rp m M₀ : Set _),
    (Rm m M₀ : Set _), (Rp m M₀ : Set _), (Rm m M₀ : Set _), (Rp m M₀ : Set _), (Rm m M₀ : Set _),
    (Rp m M₀ : Set _)]
  have hS : ∀ k, OCov m κ K M₀ (S k) (OmG m M₀ : Set _) (L₁ + L₂ + L₃) := by
    intro k; fin_cases k
    · exact c1
    · exact c3
    · exact c1
    · exact c2
    · exact c1
    · exact c2
    · exact c1
    · exact c2
    · exact c1
  refine (OCov.blocks hS).mono_set ?_ subset_rfl
  intro g hg
  obtain ⟨u, hu, l, hl, r, hr, u', hu', rfl⟩ := om_bruhat M₀ (hnd K M₀ hadm) hκ (OmG_le_OG M₀ hg)
  have hlΩ : l ∈ OmG m M₀ := by
    have : l = u⁻¹ * (u * l * r * u') * u'⁻¹ * r⁻¹ := by group
    rw [this]
    exact mul_mem (mul_mem (mul_mem (inv_mem (hRp hu)) hg) (inv_mem (hRp hu'))) (inv_mem (hRm hr))
  obtain ⟨a, u₁, u₃, u₅, u₂, u₄, h1, h3, h5, h2, h4, hle⟩ :=
    hSL K hK4 m hm M₀ hadm l hl hlΩ
  refine ⟨![u, dSL m κ K a, u₁, u₂, u₃, u₄, u₅, r, u'], ?_, ?_⟩
  · intro k; fin_cases k <;> simp [S, h1, h2, h3, h4, h5, hu, hu', hr]
  · rw [om_prod_nine, hle]; simp only [mul_assoc]

end NikolovSegal.Quasisimple.LargeField.O
