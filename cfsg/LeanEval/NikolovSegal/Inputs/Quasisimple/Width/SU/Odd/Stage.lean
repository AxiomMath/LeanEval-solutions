module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Odd.Bruhat

/-!
# Stage 1 and 2 of the odd Bruhat decomposition (node `wSU-odd-stage`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every vector `v` has a lift `S` with `S + S* + v v* = 0`. -/
theorem exists_lift (hσ : IsUnitaryInvolution σ) (v : ι → F) :
    ∃ S : Matrix ι ι F, S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0 := by
  classical
  let pos : ι → ℕ := fun i => (Fintype.equivFin ι i : ℕ)
  have hpos : ∀ i j, pos i = pos j → i = j := fun i j h =>
    (Fintype.equivFin ι).injective (Fin.ext h)
  have ht : ∀ i, ∃ t : F, t + σ t = -(v i * σ (v i)) := by
    intro i
    refine hσ.trace_surj _ ?_
    simp [hσ.invol, mul_comm]
  choose t ht using ht
  refine ⟨Matrix.of fun i j => if pos i < pos j then -(v i * σ (v j)) else if i = j then t i else 0,
                                 ?_⟩
  ext i j
  simp only [Matrix.add_apply, cj_apply, Matrix.of_apply, vecMulVec_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    simp [ht i]
  · rcases lt_trichotomy (pos i) (pos j) with h | h | h
    · simp [h, not_lt.2 h.le, hij, Ne.symm hij]
    · exact absurd (hpos i j h) hij
    · simp [h, not_lt.2 h.le, hij, Ne.symm hij]
      rw [hσ.invol]; ring

/-- Stage 1: a vector `v` making `[A + v c; C]` injective. -/
theorem exists_vec_inj (A C : Matrix ι ι F) (c : ι → F)
    (hinj : ∀ x : ι → F, A *ᵥ x = 0 → c ⬝ᵥ x = 0 → C *ᵥ x = 0 → x = 0) :
    ∃ v : ι → F, ∀ x : ι → F, C *ᵥ x = 0 → A *ᵥ x + (c ⬝ᵥ x) • v = 0 → x = 0 := by
  classical
  let lc : (ι → F) →ₗ[F] F :=
    { toFun := fun x => c ⬝ᵥ x
      map_add' := fun x y => dotProduct_add c x y
      map_smul' := fun r x => by simp [dotProduct_smul] }
  let K : Submodule F (ι → F) := LinearMap.ker (Matrix.mulVecLin C)
  by_cases hex : ∃ x ∈ K, c ⬝ᵥ x ≠ 0
  · obtain ⟨x₁, hx₁K, hx₁⟩ := hex
    set x₀ : ι → F := (c ⬝ᵥ x₁)⁻¹ • x₁ with hx₀
    have hx₀K : x₀ ∈ K := K.smul_mem _ hx₁K
    have hcx₀ : c ⬝ᵥ x₀ = 1 := by
      rw [hx₀, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hx₁]
    let K' : Submodule F (ι → F) := K ⊓ LinearMap.ker lc
    let W : Submodule F (ι → F) := K'.map (Matrix.mulVecLin A)
    have hK'top : K' < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => ?_
      have : x₀ ∈ K' := by rw [h]; trivial
      have h2 : lc x₀ = 0 := this.2
      simp [lc, hcx₀] at h2
    have hWtop : W ≠ ⊤ := by
      intro h
      have h1 : Module.finrank F W < Module.finrank F (ι → F) := by
        calc Module.finrank F W ≤ Module.finrank F K' := Submodule.finrank_map_le _ _
          _ < Module.finrank F (ι → F) := Submodule.finrank_lt hK'top.ne
      rw [h, finrank_top] at h1
      exact lt_irrefl _ h1
    obtain ⟨u, hu⟩ : ∃ u, u ∉ W := by
      by_contra hcon; push Not at hcon
      exact hWtop (eq_top_iff.2 fun x _ => hcon x)
    refine ⟨u - A *ᵥ x₀, fun x hxK hx => ?_⟩
    set l := c ⬝ᵥ x with hl
    have hx'K : x - l • x₀ ∈ K := K.sub_mem hxK (K.smul_mem _ hx₀K)
    have hx'c : x - l • x₀ ∈ LinearMap.ker lc := by
      change lc (x - l • x₀) = 0
      simp [lc, dotProduct_sub, dotProduct_smul, hcx₀, hl]
    have hx'K' : x - l • x₀ ∈ K' := ⟨hx'K, hx'c⟩
    by_cases hl0 : l = 0
    · have hxK' : x ∈ K' := by
        refine ⟨hxK, ?_⟩
        change lc x = 0
        exact hl0
      rw [hl0, zero_smul, add_zero] at hx
      exact hinj x hx hl0 hxK
    · exfalso
      apply hu
      have e : A *ᵥ (x - l • x₀) = -l • u := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
        have : A *ᵥ x = -(l • (u - A *ᵥ x₀)) := eq_neg_of_add_eq_zero_left hx
        rw [this]; simp [smul_sub]
      have : u = A *ᵥ ((-l⁻¹) • (x - l • x₀)) := by
        rw [Matrix.mulVec_smul, e, smul_smul]
        have : -l⁻¹ * -l = 1 := by field_simp
        rw [this, one_smul]
      rw [this]
      exact ⟨(-l⁻¹) • (x - l • x₀), K'.smul_mem _ hx'K', rfl⟩
  · push Not at hex
    refine ⟨0, fun x hxK hx => ?_⟩
    have hxK' : x ∈ K := hxK
    have h0 := hex x hxK'
    rw [smul_zero, add_zero] at hx
    exact hinj x hx h0 hxK

theorem UHo.inj_of_blocks (g : UHo σ ι) {A : Matrix ι ι F} {b : ι → F}
    {B : Matrix ι ι F} {c : ι → F} {δ : F} {e : ι → F} {C : Matrix ι ι F} {f : ι → F}
    {D : Matrix ι ι F} (hg : UHo.mat g = blk3 A b B c δ e C f D) :
    ∀ x : ι → F, A *ᵥ x = 0 → c ⬝ᵥ x = 0 → C *ᵥ x = 0 → x = 0 := by
  intro x h1 h2 h3
  have hdet : (UHo.mat g).det ≠ 0 := by rw [UHo.det_mat g]; exact one_ne_zero
  have hw : UHo.mat g *ᵥ (Sum.elim x 0) = 0 := by
    rw [hg]
    ext y
    rcases y with i | ⟨⟨⟩⟩ | i
    · simpa [blk3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun h1 i
    · simpa [blk3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h2
    · simpa [blk3, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun h3 i
  have := Matrix.eq_zero_of_mulVec_eq_zero hdet hw
  ext i
  simpa using congrFun this (Sum.inl i)

theorem exists_rho_nonsing (hσ : IsUnitaryInvolution σ) (g : UHo σ ι) {A : Matrix ι ι F} {b : ι → F}
    {B : Matrix ι ι F} {c : ι → F} {δ : F} {e : ι → F} {C : Matrix ι ι F} {f : ι → F}
    {D : Matrix ι ι F} (hg : UHo.mat g = blk3 A b B c δ e C f D) :
    ∃ (v : ι → F) (S : Matrix ι ι F) (hS : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0),
      IsUnit (A + vecMulVec v c + S * C).det := by
  obtain ⟨v, hv⟩ := exists_vec_inj A C c (UHo.inj_of_blocks g hg)
  obtain ⟨Sv, hSv⟩ := exists_lift hσ v
  have hinj : ∀ x : ι → F, (A + vecMulVec v c + Sv * C) *ᵥ x = 0 → C *ᵥ x = 0 → x = 0 := by
    intro x h1 h2
    apply hv x h2
    have : (A + vecMulVec v c + Sv * C) *ᵥ x = A *ᵥ x + (c ⬝ᵥ x) • v + Sv *ᵥ (C *ᵥ x) := by
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.mulVec_mulVec]
      simp
    rw [this, h2, Matrix.mulVec_zero, add_zero] at h1
    exact h1
  obtain ⟨s, hs⟩ := exists_skew_nonsing hσ _ C hinj
  refine ⟨v, Sv + s, ?_, ?_⟩
  · have := (mem_skew' σ).1 s.2
    calc Sv + (s : Matrix ι ι F) + cj σ (Sv + (s : Matrix ι ι F)) + vecMulVec v (fun i => σ (v i))
        = (Sv + cj σ Sv + vecMulVec v (fun i => σ (v i))) + (cj σ (s : Matrix ι ι F) + s) := by
          rw [cj_add]; abel
      _ = 0 := by rw [hSv, this, add_zero]
  · convert hs using 2
    rw [Matrix.add_mul]; abel

/-- **Bruhat decomposition for the Siegel parabolic of `SU_{2m+1}`.** -/
theorem bruhat_odd (hσ : IsUnitaryInvolution σ) (g : UHo σ ι) :
    ∃ (a : GL ι F) (v₁ : ι → F) (S₁ : Matrix ι ι F)
      (h₁ : S₁ + cj σ S₁ + vecMulVec v₁ (fun i => σ (v₁ i)) = 0)
      (y : ι → F) (T : Matrix ι ι F) (hT : T + cj σ T + vecMulVec (fun i => σ (y i)) y = 0)
      (v₂ : ι → F) (S₂ : Matrix ι ι F)
      (h₂ : S₂ + cj σ S₂ + vecMulVec v₂ (fun i => σ (v₂ i)) = 0),
      g = leviO σ hσ a * rho σ hσ v₁ S₁ h₁ * lam σ hσ y T hT * rho σ hσ v₂ S₂ h₂ := by
  obtain ⟨A, b, B, c, δ, e, C, f, D, hg⟩ : ∃ (A : Matrix ι ι F) (b : ι → F) (B : Matrix ι ι F)
      (c : ι → F) (δ : F) (e : ι → F) (C : Matrix ι ι F) (f : ι → F) (D : Matrix ι ι F),
      UHo.mat g = blk3 A b B c δ e C f D := ⟨_, _, _, _, _, _, _, _, _, blk3_eta _⟩
  obtain ⟨v, S, hS, hu⟩ := exists_rho_nonsing hσ g hg
  set g' := rho σ hσ v S hS * g with hg'
  have hu' : IsUnit (1 * A + vecMulVec v c + S * C).det := by simpa using hu
  obtain ⟨a, y, T, hT, v', S', hS', hg''⟩ := bruhat_aux_o hσ g'
    (A := 1 * A + vecMulVec v c + S * C)
    (hg := by rw [hg', UHo.mat_mul, rho_mat, hg, blk3_mul]) hu'
  have hg3 : g = (rho σ hσ v S hS)⁻¹ * g' := by rw [hg']; group
  rw [rho_inv] at hg3
  obtain ⟨y₂, T₂, hT₂, e1⟩ : ∃ (y₂ : ι → F) (T₂ : Matrix ι ι F)
      (hT₂ : T₂ + cj σ T₂ + vecMulVec (fun i => σ (y₂ i)) y₂ = 0),
      lam σ hσ y T hT * leviO σ hσ a = leviO σ hσ a * lam σ hσ y₂ T₂ hT₂ :=
    ⟨_, _, _, lam_mul_leviO hσ a y T hT⟩
  obtain ⟨v₁, S₁, h₁, e2⟩ : ∃ (v₁ : ι → F) (S₁ : Matrix ι ι F)
      (h₁ : S₁ + cj σ S₁ + vecMulVec v₁ (fun i => σ (v₁ i)) = 0),
      rho σ hσ (-v) (-S - vecMulVec v (fun i => σ (v i))) (rho_inv_cond hσ hS) * leviO σ hσ a =
        leviO σ hσ a * rho σ hσ v₁ S₁ h₁ :=
    ⟨_, _, _, rho_mul_leviO hσ a (-v) (-S - vecMulVec v (fun i => σ (v i))) (rho_inv_cond hσ hS)⟩
  refine ⟨a, v₁, S₁, h₁, y₂, T₂, hT₂, v', S', hS', ?_⟩
  rw [hg3, hg'', e1]
  simp only [← mul_assoc]
  rw [e2]

end NikolovSegal.Quasisimple.Width.SU
