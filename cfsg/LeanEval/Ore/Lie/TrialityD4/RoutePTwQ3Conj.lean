module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Short

/-!
# ³D₄(3) route P: the Levi element is conjugate to a torus element over `L`

`tor4 s₂ s₀ s₁ s₃ = h₂(s₂) h₀(s₀) h₁(s₁) h₃(s₃)` in `D₄(L)` acts on `X_α` by
`s₂^{⟨α,α₂^∨⟩} s₀^{⟨α,α₀^∨⟩} s₁^{⟨α,α₁^∨⟩} s₃^{⟨α,α₃^∨⟩}` (`tor4_char`).  With `μ² = -1`,
`z' = tor4 (-1) μ⁻¹ μ⁻¹ μ⁻¹` centralises the outer `SL₂`s, and if `HSL μ · Bᵢ = Qᵢ HSL νᵢ Qᵢ⁻¹`
then `h₂(-1) psi₀(B₀) psi₁(B₁) psi₃(B₃) = p · tor4 (-1) (μ⁻¹ν₀) (μ⁻¹ν₁) (μ⁻¹ν₃) · p⁻¹`
(`conj_tor4`), `p = psi₀(Q₀) psi₁(Q₁) psi₃(Q₃)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Adjoint CFSG.LieType.Steinberg.TwistedD4 CFSG.LeanEval.Ore.TrialityD4Core.UW
  CFSG.LieType.Steinberg.CentralExt.TrialityClosed

variable {L : Type} [Field L]

local notation "𝕩" => xPar (rootOperatorFamily d4)
local notation "hh" => torusElement d4 L

theorem HSL_mul' (a b : Lˣ) : HSL (a * b) = HSL a * HSL b := by
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_HSL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem hh_mul (i : Fin d4.rank) (a b : Lˣ) : hh i (a * b) = hh i a * hh i b := by
  rw [← psi_HSL, ← psi_HSL, ← psi_HSL, HSL_mul', map_mul]

/-- a torus element of `D₄(L)` -/
@[expose] def tor4 (s2 s0 s1 s3 : Lˣ) : adjointGroup d4 L :=
  hh (nd 2) s2 * (hh (nd 0) s0 * hh (nd 1) s1 * hh (nd 3) s3)

/-- its character -/
@[expose] def chi4 (s2 s0 s1 s3 : Lˣ) (α : Fin d4.rank → ℤ) : Lˣ :=
  s2 ^ pr (nd 2) α * s0 ^ pr (nd 0) α * s1 ^ pr (nd 1) α * s3 ^ pr (nd 3) α

theorem tor4_char (s2 s0 s1 s3 : Lˣ) :
    IsTorusChar (tor4 s2 s0 s1 s3) (fun α => ((chi4 s2 s0 s1 s3 α : Lˣ) : L)) := by
  intro α hα c
  have e : ∀ a b d g x : adjointGroup d4 L, a * (b * d * g) * x * (a * (b * d * g))⁻¹ =
      a * (b * (d * (g * x * g⁻¹) * d⁻¹) * b⁻¹) * a⁻¹ := fun _ _ _ _ _ => by group
  rw [tor4, e, torusElement_conj_xPar _ _ hα, torusElement_conj_xPar _ _ hα,
    torusElement_conj_xPar _ _ hα, torusElement_conj_xPar _ _ hα]
  congr 1
  simp only [chi4, Units.val_mul]
  ring

theorem tor4_mul (s2 s0 s1 s3 u0 u1 u3 : Lˣ) :
    tor4 s2 s0 s1 s3 * (hh (nd 0) u0 * hh (nd 1) u1 * hh (nd 3) u3) =
      tor4 s2 (s0 * u0) (s1 * u1) (s3 * u3) := by
  have c : ∀ i j (a b : Lˣ), Commute (hh i a) (hh j b) := fun i j a b => torusElement_commute i j a b
  simp only [tor4, hh_mul]
  calc hh (nd 2) s2 * (hh (nd 0) s0 * hh (nd 1) s1 * hh (nd 3) s3) *
        (hh (nd 0) u0 * hh (nd 1) u1 * hh (nd 3) u3)
      = hh (nd 2) s2 * (hh (nd 0) s0 * (hh (nd 1) s1 * (hh (nd 3) s3 * hh (nd 0) u0)) *
          hh (nd 1) u1 * hh (nd 3) u3) := by group
    _ = hh (nd 2) s2 * (hh (nd 0) s0 * hh (nd 0) u0 * (hh (nd 1) s1 * (hh (nd 3) s3 *
          hh (nd 1) u1)) * hh (nd 3) u3) := by
        rw [(c (nd 3) (nd 0) s3 u0).eq, ← mul_assoc (hh (nd 1) s1), (c (nd 1) (nd 0) s1 u0).eq]
        group
    _ = _ := by rw [(c (nd 3) (nd 1) s3 u1).eq]; group

theorem chi4_eval (s2 s0 s1 s3 : Lˣ) (α : Fin d4.rank → ℤ) :
    chi4 s2 s0 s1 s3 α = s2 ^ (2 * α (nd 2) - α (nd 0) - α (nd 1) - α (nd 3)) *
      s0 ^ (2 * α (nd 0) - α (nd 2)) * s1 ^ (2 * α (nd 1) - α (nd 2)) *
      s3 ^ (2 * α (nd 3) - α (nd 2)) := by
  obtain ⟨h0, h1, h2, h3⟩ := pr_eq α
  rw [chi4, h0, h1, h2, h3]

theorem chi4_vals {s2 s0 s1 s3 : Lˣ} {α : Fin d4.rank → ℤ} {a0 a1 a2 a3 : ℤ}
    (h0 : α (nd 0) = a0) (h1 : α (nd 1) = a1) (h2 : α (nd 2) = a2) (h3 : α (nd 3) = a3) :
    chi4 s2 s0 s1 s3 α = s2 ^ (2 * a2 - a0 - a1 - a3) * s0 ^ (2 * a0 - a2) *
      s1 ^ (2 * a1 - a2) * s3 ^ (2 * a3 - a2) := by
  rw [chi4_eval, h0, h1, h2, h3]

theorem chi_zprime_single {μ : Lˣ} (hμ : μ * μ = -1) {a : Fin d4.rank} (ha : a ≠ nd 2)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    chi4 (-1) μ⁻¹ μ⁻¹ μ⁻¹ (s • Pi.single a 1) = 1 := by
  have hm : μ⁻¹ * μ⁻¹ = -1 := by rw [← mul_inv, hμ, inv_neg, inv_one]
  have hm2 : μ⁻¹ ^ (2 : ℤ) = -1 := by rw [zpow_two, hm]
  have hm2' : μ⁻¹ ^ (-2 : ℤ) = -1 := by rw [zpow_neg, hm2, inv_neg, inv_one]
  have hn : (-1 : Lˣ) ^ (-1 : ℤ) = -1 := by rw [zpow_neg_one, inv_neg, inv_one]
  fin_cases a
  · rcases hs with rfl | rfl
    · rw [chi4_vals (a0 := 1) (a1 := 0) (a2 := 0) (a3 := 0) (by decide) (by decide)
        (by decide) (by decide)]
      norm_num [hm2, hn, hm2']
    · rw [chi4_vals (a0 := -1) (a1 := 0) (a2 := 0) (a3 := 0) (by decide) (by decide)
        (by decide) (by decide)]
      norm_num [hm2, hn, hm2']
  · rcases hs with rfl | rfl
    · rw [chi4_vals (a0 := 0) (a1 := 1) (a2 := 0) (a3 := 0) (by decide) (by decide)
        (by decide) (by decide)]
      norm_num [hm2, hn, hm2']
    · rw [chi4_vals (a0 := 0) (a1 := -1) (a2 := 0) (a3 := 0) (by decide) (by decide)
        (by decide) (by decide)]
      norm_num [hm2, hn, hm2']
  · exact absurd rfl ha
  · rcases hs with rfl | rfl
    · rw [chi4_vals (a0 := 0) (a1 := 0) (a2 := 0) (a3 := 1) (by decide) (by decide)
        (by decide) (by decide)]
      norm_num [hm2, hn, hm2']
    · rw [chi4_vals (a0 := 0) (a1 := 0) (a2 := 0) (a3 := -1) (by decide) (by decide)
        (by decide) (by decide)]
      norm_num [hm2, hn, hm2']

theorem zprime_commute {μ : Lˣ} (hμ : μ * μ = -1) {a : Fin d4.rank} (ha : a ≠ nd 2)
    (A : Matrix.SpecialLinearGroup (Fin 2) L) :
    Commute (tor4 (-1) μ⁻¹ μ⁻¹ μ⁻¹) (psi d4 L a A) := by
  have key : ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ c : L,
      tor4 (-1) μ⁻¹ μ⁻¹ μ⁻¹ * 𝕩 (s • Pi.single a 1) c = 𝕩 (s • Pi.single a 1) c *
        tor4 (-1) μ⁻¹ μ⁻¹ μ⁻¹ := fun s hs c => by
    have hr : IsRoot d4 (s • Pi.single a 1) := by
      rcases hs with rfl | rfl
      · rw [one_smul]; exact isRoot_single d4 a
      · rw [neg_one_smul]; exact isRoot_neg_single d4 a
    refine (tor4_char _ _ _ _).commute hr ?_ (xPar_mem hr c)
    rw [chi_zprime_single hμ ha hs, Units.val_one]
  have h := psi_mem_of a (Subgroup.centralizer {tor4 (-1) μ⁻¹ μ⁻¹ μ⁻¹})
    (fun c => Subgroup.mem_centralizer_singleton_iff.2 (by
      have := key 1 (Or.inl rfl) c; rw [one_smul] at this; exact this.symm))
    (fun c => Subgroup.mem_centralizer_singleton_iff.2 (by
      have := key (-1) (Or.inr rfl) c; rw [neg_one_smul] at this; exact this.symm)) A
  exact (Subgroup.mem_centralizer_singleton_iff.1 h).symm

theorem comm_conj {G : Type*} [Group G] {x y w : G} (hy : Commute x y) (hw : Commute x w) :
    Commute x (y * w * y⁻¹) :=
  (hy.mul_right hw).mul_right hy.inv_right

/-- abstract rearrangement -/
theorem rearr {G : Type*} [Group G] {T a0 a1 a3 Y0 Y1 Y3 H0 H1 H3 : G}
    (c1 : ∀ x ∈ ({a0, Y0, H0} : Set G), ∀ y ∈ ({a1, Y1, H1} : Set G), Commute x y)
    (c2 : ∀ x ∈ ({a0, Y0, H0} : Set G), ∀ y ∈ ({a3, Y3, H3} : Set G), Commute x y)
    (c3 : ∀ x ∈ ({a1, Y1, H1} : Set G), ∀ y ∈ ({a3, Y3, H3} : Set G), Commute x y)
    (hz0 : Commute (T * a0 * a1 * a3) Y0) (hz1 : Commute (T * a0 * a1 * a3) Y1)
    (hz3 : Commute (T * a0 * a1 * a3) Y3) :
    T * (a0 * (Y0 * H0 * Y0⁻¹)) * (a1 * (Y1 * H1 * Y1⁻¹)) * (a3 * (Y3 * H3 * Y3⁻¹)) =
      (Y0 * Y1 * Y3) * (T * a0 * a1 * a3 * (H0 * H1 * H3)) * (Y0 * Y1 * Y3)⁻¹ := by
  have cW1 : ∀ y ∈ ({a1, Y1, H1} : Set G), Commute y (Y0 * H0 * Y0⁻¹) := fun y hy =>
    comm_conj (c1 _ (by simp) y hy).symm (c1 _ (by simp) y hy).symm
  have cW3 : ∀ y ∈ ({a3, Y3, H3} : Set G), Commute y (Y0 * H0 * Y0⁻¹) := fun y hy =>
    comm_conj (c2 _ (by simp) y hy).symm (c2 _ (by simp) y hy).symm
  have cW13 : ∀ y ∈ ({a3, Y3, H3} : Set G), Commute y (Y1 * H1 * Y1⁻¹) := fun y hy =>
    comm_conj (c3 _ (by simp) y hy).symm (c3 _ (by simp) y hy).symm
  have cY0W1 : Commute Y0 (Y1 * H1 * Y1⁻¹) :=
    comm_conj (c1 _ (by simp) _ (by simp)) (c1 _ (by simp) _ (by simp))
  have cY0W3 : Commute Y0 (Y3 * H3 * Y3⁻¹) :=
    comm_conj (c2 _ (by simp) _ (by simp)) (c2 _ (by simp) _ (by simp))
  have cY1W3 : Commute Y1 (Y3 * H3 * Y3⁻¹) :=
    comm_conj (c3 _ (by simp) _ (by simp)) (c3 _ (by simp) _ (by simp))
  have e1 : T * (a0 * (Y0 * H0 * Y0⁻¹)) * (a1 * (Y1 * H1 * Y1⁻¹)) * (a3 * (Y3 * H3 * Y3⁻¹)) =
      (T * a0 * a1 * a3) * ((Y0 * H0 * Y0⁻¹) * (Y1 * H1 * Y1⁻¹) * (Y3 * H3 * Y3⁻¹)) := by
    calc _ = T * a0 * ((Y0 * H0 * Y0⁻¹) * a1) * (Y1 * H1 * Y1⁻¹) * a3 * (Y3 * H3 * Y3⁻¹) := by
          group
      _ = T * a0 * a1 * (Y0 * H0 * Y0⁻¹) * ((Y1 * H1 * Y1⁻¹) * a3) * (Y3 * H3 * Y3⁻¹) := by
          rw [← (cW1 a1 (by simp)).eq]; group
      _ = T * a0 * a1 * ((Y0 * H0 * Y0⁻¹) * a3) * (Y1 * H1 * Y1⁻¹) * (Y3 * H3 * Y3⁻¹) := by
          rw [← (cW13 a3 (by simp)).eq]; group
      _ = _ := by rw [← (cW3 a3 (by simp)).eq]; group
  have k0 : (Y0 * Y1 * Y3) * H0 * (Y0 * Y1 * Y3)⁻¹ = Y0 * H0 * Y0⁻¹ := by
    have h : Commute (Y1 * Y3) H0 :=
      (c1 H0 (by simp) Y1 (by simp)).symm.mul_left (c2 H0 (by simp) Y3 (by simp)).symm
    calc _ = Y0 * ((Y1 * Y3) * H0 * (Y1 * Y3)⁻¹) * Y0⁻¹ := by group
      _ = _ := by rw [h.eq]; group
  have k1 : (Y0 * Y1 * Y3) * H1 * (Y0 * Y1 * Y3)⁻¹ = Y1 * H1 * Y1⁻¹ := by
    have h : Commute Y3 H1 := (c3 H1 (by simp) Y3 (by simp)).symm
    calc _ = Y0 * (Y1 * (Y3 * H1 * Y3⁻¹) * Y1⁻¹) * Y0⁻¹ := by group
      _ = Y0 * (Y1 * H1 * Y1⁻¹) * Y0⁻¹ := by rw [h.eq]; group
      _ = _ := by rw [cY0W1.eq]; group
  have k3 : (Y0 * Y1 * Y3) * H3 * (Y0 * Y1 * Y3)⁻¹ = Y3 * H3 * Y3⁻¹ := by
    calc _ = Y0 * (Y1 * (Y3 * H3 * Y3⁻¹) * Y1⁻¹) * Y0⁻¹ := by group
      _ = Y0 * (Y3 * H3 * Y3⁻¹) * Y0⁻¹ := by rw [cY1W3.eq]; group
      _ = _ := by rw [cY0W3.eq]; group
  have e2 : (Y0 * Y1 * Y3) * (H0 * H1 * H3) * (Y0 * Y1 * Y3)⁻¹ =
      (Y0 * H0 * Y0⁻¹) * (Y1 * H1 * Y1⁻¹) * (Y3 * H3 * Y3⁻¹) := by
    rw [← k0, ← k1, ← k3]; group
  have hz : Commute (T * a0 * a1 * a3) (Y0 * Y1 * Y3) := (hz0.mul_right hz1).mul_right hz3
  rw [e1, ← e2]
  calc T * a0 * a1 * a3 * (Y0 * Y1 * Y3 * (H0 * H1 * H3) * (Y0 * Y1 * Y3)⁻¹)
      = (T * a0 * a1 * a3 * (Y0 * Y1 * Y3)) * (H0 * H1 * H3) * (Y0 * Y1 * Y3)⁻¹ := by group
    _ = _ := by rw [hz.eq]; group

theorem HSL_inv' (a : Lˣ) : HSL a⁻¹ = (HSL a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← HSL_mul', inv_mul_cancel]
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_HSL]

/-- **The Levi element is conjugate to a torus element.** -/
theorem conj_tor4 {μ : Lˣ} (hμ : μ * μ = -1) {B0 B1 B3 Q0 Q1 Q3 : Matrix.SpecialLinearGroup (Fin 2) L}
    {ν0 ν1 ν3 : Lˣ} (h0 : HSL μ * B0 = Q0 * HSL ν0 * Q0⁻¹) (h1 : HSL μ * B1 = Q1 * HSL ν1 * Q1⁻¹)
    (h3 : HSL μ * B3 = Q3 * HSL ν3 * Q3⁻¹) :
    hh (nd 2) (-1) * (psi d4 L (nd 0) B0 * psi d4 L (nd 1) B1 * psi d4 L (nd 3) B3) =
      (psi d4 L (nd 0) Q0 * psi d4 L (nd 1) Q1 * psi d4 L (nd 3) Q3) *
        tor4 (-1) (μ⁻¹ * ν0) (μ⁻¹ * ν1) (μ⁻¹ * ν3) *
        (psi d4 L (nd 0) Q0 * psi d4 L (nd 1) Q1 * psi d4 L (nd 3) Q3)⁻¹ := by
  have hB : ∀ (i : Fin d4.rank) (B Q : Matrix.SpecialLinearGroup (Fin 2) L) (ν : Lˣ),
      HSL μ * B = Q * HSL ν * Q⁻¹ →
      psi d4 L i B = hh i μ⁻¹ * (psi d4 L i Q * hh i ν * (psi d4 L i Q)⁻¹) := by
    intro i B Q ν h
    have : B = HSL μ⁻¹ * (Q * HSL ν * Q⁻¹) := by rw [HSL_inv', ← h]; group
    rw [this, ← psi_HSL, ← psi_HSL]; simp only [map_mul, map_inv]
  rw [hB _ _ _ _ h0, hB _ _ _ _ h1, hB _ _ _ _ h3, show ∀ a b c d : adjointGroup d4 L,
    a * (b * c * d) = a * b * c * d from fun _ _ _ _ => by group]
  have hc : ∀ {a b : Fin d4.rank}, a ≠ nd 2 → b ≠ nd 2 → a ≠ b →
      ∀ (A B : Matrix.SpecialLinearGroup (Fin 2) L) (ν ν' : Lˣ),
      ∀ x ∈ ({hh a μ⁻¹, psi d4 L a A, hh a ν} : Set (adjointGroup d4 L)),
      ∀ y ∈ ({hh b μ⁻¹, psi d4 L b B, hh b ν'} : Set (adjointGroup d4 L)), Commute x y := by
    intro a b ha hb hab A B ν ν' x hx y hy
    obtain ⟨X, rfl⟩ : ∃ X, x = psi d4 L a X := by
      rcases hx with rfl | rfl | rfl
      exacts [⟨_, (psi_HSL a _).symm⟩, ⟨_, rfl⟩, ⟨_, (psi_HSL a _).symm⟩]
    obtain ⟨Y, rfl⟩ : ∃ Y, y = psi d4 L b Y := by
      rcases hy with rfl | rfl | rfl
      exacts [⟨_, (psi_HSL b _).symm⟩, ⟨_, rfl⟩, ⟨_, (psi_HSL b _).symm⟩]
    exact psi_commute ha hb hab X Y
  have hz : hh (nd 2) (-1) * hh (nd 0) μ⁻¹ * hh (nd 1) μ⁻¹ * hh (nd 3) μ⁻¹ =
      tor4 (-1) μ⁻¹ μ⁻¹ μ⁻¹ := by rw [tor4]; group
  rw [rearr (hc n0 n1 (by decide) Q0 Q1 ν0 ν1) (hc n0 n3 (by decide) Q0 Q3 ν0 ν3)
    (hc n1 n3 (by decide) Q1 Q3 ν1 ν3) (hz ▸ zprime_commute hμ n0 Q0)
    (hz ▸ zprime_commute hμ n1 Q1) (hz ▸ zprime_commute hμ n3 Q3), hz, tor4_mul]

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
