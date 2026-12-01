module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen.LieUEven
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Odd.Stage
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Odd.Transport
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Odd.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Odd.Omega
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen.LieUSkew

/-! # TwoGen: the odd hyperbolic unitary group `UHo σ (Fin m)` is boundedly generated -/

@[expose] public section

namespace NikolovSegal.TwoGen.LieU

open Matrix NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every Levi element is in the subgroup `H` containing `ℓ(SL)` and the torus. -/
theorem leviO_mem_of (hσ : IsUnitaryInvolution σ) (i : ι) (H : Subgroup (UHo σ ι))
    (hSL : ∀ a : SpecialLinearGroup ι F, leviOSL hσ a ∈ H)
    (hT : ∀ δ : Fˣ, leviO σ hσ (torusUnit i δ) ∈ H) (a : GL ι F) : leviO σ hσ a ∈ H := by
  have hdet0 : (a : Matrix ι ι F).det ≠ 0 := det_ne_zero_gl a
  set δ : Fˣ := Units.mk0 _ hdet0 with hδdef
  set a₀ : GL ι F := a * (torusUnit i δ)⁻¹ with ha₀
  have hdetT : ((torusUnit i δ : GL ι F) : Matrix ι ι F).det = δ := det_torusUnit i δ
  have hdet₀ : (a₀ : Matrix ι ι F).det = 1 := by
    have h1 : (((torusUnit i δ)⁻¹ : GL ι F) : Matrix ι ι F).det * δ = 1 := by
      rw [← hdetT, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    rw [ha₀, Units.val_mul, det_mul]
    have h2 : (((torusUnit i δ)⁻¹ : GL ι F) : Matrix ι ι F).det = (δ : F)⁻¹ :=
      eq_inv_of_mul_eq_one_left h1
    rw [h2]; exact mul_inv_cancel₀ hdet0
  have hfac : leviO σ hσ a = leviO σ hσ a₀ * leviO σ hσ (torusUnit i δ) := by
    rw [leviO_mul]
    exact leviO_congr hσ (by rw [ha₀, inv_mul_cancel_right])
  rw [hfac]
  have e : leviOSL hσ ⟨(a₀ : Matrix ι ι F), hdet₀⟩ = leviO σ hσ a₀ := by
    show leviO σ hσ (Matrix.SpecialLinearGroup.toGL ⟨(a₀ : Matrix ι ι F), hdet₀⟩) = leviO σ hσ a₀
    have hE : (Matrix.SpecialLinearGroup.toGL ⟨(a₀ : Matrix ι ι F), hdet₀⟩ : GL ι F) = a₀ :=
      Units.ext rfl
    exact leviO_congr hσ hE
  exact H.mul_mem (e ▸ hSL _) (hT δ)

theorem skew_cond' (S : skew σ ι) : (S : Matrix ι ι F) + cj σ (S : Matrix ι ι F) = 0 := by
  rw [add_comm]; exact (mem_skew' σ).1 S.2

/-- The additive subgroup `{Z | ρ(0,Z) ∈ H}` of skew-hermitian matrices. -/
def rho0Sub (hσ : IsUnitaryInvolution σ) (H : Subgroup (UHo σ ι)) : AddSubgroup (skew σ ι) where
  carrier := {Z | rho0 hσ (Z : Matrix ι ι F) (skew_cond' Z) ∈ H}
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    rw [show rho0 hσ ((0 : skew σ ι) : Matrix ι ι F) (skew_cond' 0) = 1 from rho0_zero hσ]
    exact H.one_mem
  add_mem' := by
    intro S T hS hT
    simp only [Set.mem_setOf_eq] at *
    have := H.mul_mem hS hT
    rw [rho0_mul] at this
    exact this
  neg_mem' := by
    intro S hS
    simp only [Set.mem_setOf_eq] at *
    have := H.inv_mem hS
    rw [rho0_inv] at this
    exact this

theorem rho0_mem_of [Finite F] (hσ : IsUnitaryInvolution σ) {τ : F} (hτ : σ τ = -τ) (hτ0 : τ ≠ 0)
    (H : Subgroup (UHo σ ι)) (hLev : ∀ a : GL ι F, leviO σ hσ a ∈ H)
    (i0 k : ι) (hk : k ≠ i0)
    (hbase : rho0 hσ ((rk hσ τ hτ (Pi.single i0 1) : skew σ ι) : Matrix ι ι F)
      (skew_cond' _) ∈ H) (Z : Matrix ι ι F) (hZ : Z + cj σ Z = 0) : rho0 hσ Z hZ ∈ H := by
  have hZ' : Z ∈ skew σ ι := (mem_skew' σ).2 (by rw [add_comm]; exact hZ)
  refine mem_of_base hσ hτ hτ0 (rho0Sub hσ H) ?_ i0 k hk hbase ⟨Z, hZ'⟩
  intro a S hS
  have hS' : rho0 hσ (S : Matrix ι ι F) (skew_cond' S) ∈ H := hS
  have h := leviO_rho0 hσ (Matrix.SpecialLinearGroup.toGL a) (S : Matrix ι ι F) (skew_cond' S)
  show rho0 hσ ((skewConj hσ (a : Matrix ι ι F) S : skew σ ι) : Matrix ι ι F) _ ∈ H
  have e : rho0 hσ ((skewConj hσ (a : Matrix ι ι F) S : skew σ ι) : Matrix ι ι F) (skew_cond' _) =
      leviO σ hσ (Matrix.SpecialLinearGroup.toGL a) * rho0 hσ (S : Matrix ι ι F) (skew_cond' S) *
        (leviO σ hσ (Matrix.SpecialLinearGroup.toGL a))⁻¹ := by
    rw [h]; exact rho0_congr hσ rfl _ _
  rw [e]
  exact H.mul_mem (H.mul_mem (hLev _) hS') (H.inv_mem (hLev _))

theorem dOf_toGL (a : SpecialLinearGroup ι F) :
    dOf σ (Matrix.SpecialLinearGroup.toGL a) = 1 := by
  have : ((Matrix.SpecialLinearGroup.toGL a : GL ι F) : Matrix ι ι F).det = 1 := a.2
  simp [dOf, this]

/-- The additive subgroup of vectors `v` such that some `ρ(v,S)` lies in `H`. -/
def rhoV (hσ : IsUnitaryInvolution σ) (H : Subgroup (UHo σ ι)) : AddSubgroup (ι → F) where
  carrier := {v | ∃ (S : Matrix ι ι F) (h : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0),
    rho σ hσ v S h ∈ H}
  zero_mem' := ⟨0, by simp [cj_zero], by rw [rho_zero_zero hσ]; exact H.one_mem⟩
  add_mem' := by
    rintro v v' ⟨S, h, hH⟩ ⟨S', h', hH'⟩
    exact ⟨_, rho_cond_mul hσ h h', by rw [← rho_mul hσ v v' S S' h h']; exact H.mul_mem hH hH'⟩
  neg_mem' := by
    rintro v ⟨S, h, hH⟩
    exact ⟨_, rho_inv_cond hσ h, by rw [← rho_inv hσ v S h]; exact H.inv_mem hH⟩

theorem smul_single_mem_rhoV [Finite F] (hσ : IsUnitaryInvolution σ) (H : Subgroup (UHo σ ι))
    (hLev : ∀ a : GL ι F, leviO σ hσ a ∈ H)
    (i0 k : ι) (hk : k ≠ i0) (S0 : Matrix ι ι F)
    (h0 : S0 + cj σ S0 + vecMulVec (Pi.single i0 1 : ι → F) (fun i => σ ((Pi.single i0 1 : ι → F) i)) = 0)
    (hbase : rho σ hσ (Pi.single i0 1) S0 h0 ∈ H) (i : ι) (μ : F) :
    μ • (Pi.single i 1 : ι → F) ∈ rhoV hσ H := by
  have hcl : ∀ (a : SpecialLinearGroup ι F) (w : ι → F), w ∈ rhoV hσ H →
      (a : Matrix ι ι F) *ᵥ w ∈ rhoV hσ H := by
    rintro a w ⟨S, h, hH⟩
    have e := leviO_mul_rho hσ (Matrix.SpecialLinearGroup.toGL a) w S h
    have e' := mul_inv_eq_iff_eq_mul.2 e
    have hd : (dOf σ (Matrix.SpecialLinearGroup.toGL a))⁻¹ •
        (((Matrix.SpecialLinearGroup.toGL a : GL ι F) : Matrix ι ι F) *ᵥ w) =
        (a : Matrix ι ι F) *ᵥ w := by
      rw [dOf_toGL]; simp
    have c0 := rho_cond_conj hσ ((Matrix.SpecialLinearGroup.toGL a : GL ι F) : Matrix ι ι F)
      (dOf σ (Matrix.SpecialLinearGroup.toGL a)) (dOf_norm σ hσ _) h
    rw [hd] at c0
    refine ⟨_, c0, ?_⟩
    have : rho σ hσ ((a : Matrix ι ι F) *ᵥ w) _ c0 =
        leviO σ hσ (Matrix.SpecialLinearGroup.toGL a) * rho σ hσ w S h *
          (leviO σ hσ (Matrix.SpecialLinearGroup.toGL a))⁻¹ := by
      rw [e']; exact rho_congr hσ hd.symm rfl _ _
    rw [this]
    exact H.mul_mem (H.mul_mem (hLev _) hH) (H.inv_mem (hLev _))
  have hmove : ∀ i j : ι, i ≠ j → (Pi.single i 1 : ι → F) ∈ rhoV hσ H →
      ∀ l : F, l • (Pi.single j 1 : ι → F) ∈ rhoV hσ H := by
    intro i j hij hi l
    by_cases hl : l = 0
    · subst hl; simpa using (rhoV hσ H).zero_mem
    obtain ⟨a, ha⟩ := exists_sl_move hij hl
    have := hcl a _ hi
    rwa [ha] at this
  have hbaseV : (Pi.single i0 1 : ι → F) ∈ rhoV hσ H := ⟨S0, h0, hbase⟩
  have hall : ∀ i, (Pi.single i 1 : ι → F) ∈ rhoV hσ H := by
    intro i
    by_cases hi : i = i0
    · subst hi; exact hbaseV
    · simpa using hmove i0 i (Ne.symm hi) hbaseV 1
  have hdiag : ∀ (i : ι) (μ : F), μ • (Pi.single i 1 : ι → F) ∈ rhoV hσ H := by
    intro i μ
    by_cases hi : i = i0
    · subst hi; exact hmove k i hk (hall k) μ
    · exact hmove i0 i (Ne.symm hi) hbaseV μ
  exact hdiag i μ

theorem rho_mem_of_rhoV (hσ : IsUnitaryInvolution σ) (H : Subgroup (UHo σ ι))
    (hZ : ∀ (Z : Matrix ι ι F) (hZ : Z + cj σ Z = 0), rho0 hσ Z hZ ∈ H)
    (v : ι → F) (hv : v ∈ rhoV hσ H) (S : Matrix ι ι F)
    (h : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0) : rho σ hσ v S h ∈ H := by
  obtain ⟨S', h', hH'⟩ := hv
  have hZ' : (S - S') + cj σ (S - S') = 0 := by
    calc (S - S') + cj σ (S - S')
        = (S + cj σ S + vecMulVec v (fun i => σ (v i))) -
          (S' + cj σ S' + vecMulVec v (fun i => σ (v i))) := by rw [cj_sub]; abel
      _ = 0 := by rw [h, h']; simp
  have e : rho σ hσ v S h = rho σ hσ v S' h' * rho0 hσ (S - S') hZ' := by
    unfold rho0
    rw [rho_mul]
    exact rho_congr hσ (by simp) (by ext x y; simp [vecMulVec_apply]) _ _
  rw [e]
  exact H.mul_mem hH' (hZ _ _)

theorem rho_mem_of [Finite F] (hσ : IsUnitaryInvolution σ) (H : Subgroup (UHo σ ι))
    (hLev : ∀ a : GL ι F, leviO σ hσ a ∈ H)
    (hZ : ∀ (Z : Matrix ι ι F) (hZ : Z + cj σ Z = 0), rho0 hσ Z hZ ∈ H)
    (i0 k : ι) (hk : k ≠ i0) (S0 : Matrix ι ι F)
    (h0 : S0 + cj σ S0 + vecMulVec (Pi.single i0 1 : ι → F) (fun i => σ ((Pi.single i0 1 : ι → F) i)) = 0)
    (hbase : rho σ hσ (Pi.single i0 1) S0 h0 ∈ H) (v : ι → F) (S : Matrix ι ι F)
    (h : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0) : rho σ hσ v S h ∈ H := by
  have hdiag := smul_single_mem_rhoV hσ H hLev i0 k hk S0 h0 hbase
  have hv : v ∈ rhoV hσ H := by
    have : v = ∑ i, v i • (Pi.single i 1 : ι → F) := by
      ext x; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]; exact AddSubgroup.sum_mem _ fun i _ => hdiag i (v i)
  exact rho_mem_of_rhoV hσ H hZ v hv S h

theorem cond_comm (hσ : IsUnitaryInvolution σ) (v v' : ι → F) :
    (vecMulVec v' (fun i => σ (v i)) - vecMulVec v (fun i => σ (v' i))) +
      cj σ (vecMulVec v' (fun i => σ (v i)) - vecMulVec v (fun i => σ (v' i))) = 0 := by
  ext x y
  simp [cj_apply, vecMulVec_apply, hσ.invol]
  ring

theorem rho_mul_comm (hσ : IsUnitaryInvolution σ) (v v' : ι → F) (S S' : Matrix ι ι F) (h h') :
    rho σ hσ v S h * rho σ hσ v' S' h' =
      rho σ hσ v' S' h' * rho σ hσ v S h *
        rho0 hσ (vecMulVec v' (fun i => σ (v i)) - vecMulVec v (fun i => σ (v' i)))
          (cond_comm hσ v v') := by
  unfold rho0
  rw [rho_mul, rho_mul, rho_mul]
  exact rho_congr hσ (by simp [add_comm]) (by ext x y; simp [vecMulVec_apply]; ring) _ _

/-- A nonzero central element `ρ(0, τ e e*)` lies in `H`. -/
theorem rho0_base (hσ : IsUnitaryInvolution σ) (H : Subgroup (UHo σ ι))
    (i0 : ι) (S0 : Matrix ι ι F)
    (h0 : S0 + cj σ S0 + vecMulVec (Pi.single i0 1 : ι → F) (fun i => σ ((Pi.single i0 1 : ι → F) i)) = 0)
    (hbase : rho σ hσ (Pi.single i0 1) S0 h0 ∈ H) (δ : F)
    (hδ : δ • (Pi.single i0 1 : ι → F) ∈ rhoV hσ H) :
    rho0 hσ ((σ δ - δ) • vecMulVec (Pi.single i0 1 : ι → F) (fun i => σ ((Pi.single i0 1 : ι → F) i)))
      (by
        have := cond_comm hσ (δ • (Pi.single i0 1 : ι → F)) (Pi.single i0 1)
        convert this using 2
        · ext x y; simp [vecMulVec_apply]; ring
        · ext x y; simp [vecMulVec_apply, cj_apply, hσ.invol]; ring) ∈ H := by
  obtain ⟨S1, h1, hH1⟩ := hδ
  have e := rho_mul_comm hσ (δ • (Pi.single i0 1 : ι → F)) (Pi.single i0 1) S1 S0 h1 h0
  have hZ : rho0 hσ (vecMulVec (Pi.single i0 1 : ι → F) (fun i => σ ((δ • (Pi.single i0 1 : ι → F)) i)) -
      vecMulVec (δ • (Pi.single i0 1 : ι → F)) (fun i => σ ((Pi.single i0 1 : ι → F) i)))
      (cond_comm hσ _ _) ∈ H := by
    have : rho0 hσ (vecMulVec (Pi.single i0 1 : ι → F) (fun i => σ ((δ • (Pi.single i0 1 : ι → F)) i)) -
      vecMulVec (δ • (Pi.single i0 1 : ι → F)) (fun i => σ ((Pi.single i0 1 : ι → F) i)))
      (cond_comm hσ _ _) = (rho σ hσ (Pi.single i0 1) S0 h0 * rho σ hσ (δ • (Pi.single i0 1 : ι → F)) S1 h1)⁻¹ *
        (rho σ hσ (δ • (Pi.single i0 1 : ι → F)) S1 h1 * rho σ hσ (Pi.single i0 1) S0 h0) := by
      rw [e]; group
    rw [this]
    exact H.mul_mem (H.inv_mem (H.mul_mem hbase hH1)) (H.mul_mem hH1 hbase)
  convert hZ using 2
  ext x y
  simp [vecMulVec_apply]
  ring

theorem omega_omega (hσ : IsUnitaryInvolution σ) (g : UHo σ ι) : omega hσ (omega hσ g) = g := by
  apply UHo.ext_mat
  rw [omega_mat, omega_mat]
  simp only [Matrix.mul_assoc, Jo_mul_Jo, Matrix.mul_one]
  exact Jo_mul_Jo_mul _

/-- The torus `δ ↦ ℓ(diag(δ,1,…))` as a homomorphism. -/
noncomputable def leviOTorus (hσ : IsUnitaryInvolution σ) (i : ι) : Fˣ →* UHo σ ι where
  toFun δ := leviO σ hσ (torusUnit i δ)
  map_one' := by rw [leviO_congr hσ (torusUnit_one i), leviO_one]
  map_mul' a b := by rw [torusUnit_mul, ← leviO_mul]

theorem exists_single_cond (hσ : IsUnitaryInvolution σ) (i0 : ι) :
    ∃ S0 : Matrix ι ι F, S0 + cj σ S0 +
      vecMulVec (Pi.single i0 1 : ι → F) (fun i => σ ((Pi.single i0 1 : ι → F) i)) = 0 := by
  obtain ⟨c, hc⟩ := hσ.trace_surj 1 (map_one σ)
  refine ⟨Matrix.single i0 i0 (-c), ?_⟩
  ext x y
  by_cases hx : x = i0 <;> by_cases hy : y = i0 <;>
    simp [cj_apply, vecMulVec_apply, Matrix.single_apply, Pi.single_apply, hx, hy,
      @eq_comm _ i0 x, @eq_comm _ i0 y]
  linear_combination -hc

theorem omega_closed {n : ℕ} (hσ : IsUnitaryInvolution σ) (S₀ : Fin n → UHo σ ι) :
    ∀ g ∈ Subgroup.closure (Set.range (Fin.append S₀ (fun i => omega hσ (S₀ i)))),
      omega hσ g ∈ Subgroup.closure (Set.range (Fin.append S₀ (fun i => omega hσ (S₀ i)))) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact Subgroup.subset_closure ⟨Fin.natAdd n j, Fin.append_right _ _ j⟩
    · simp only [Fin.append_right, omega_omega]
      exact Subgroup.subset_closure ⟨Fin.castAdd n j, Fin.append_left _ _ j⟩
  | one =>
    have : omega hσ (1 : UHo σ ι) = 1 := map_one (omegaHom hσ)
    rw [this]; exact Subgroup.one_mem _
  | mul a b _ _ ha hb => rw [omega_mul hσ a b]; exact Subgroup.mul_mem _ ha hb
  | inv a _ ha =>
    have : omega hσ a⁻¹ = (omega hσ a)⁻¹ := map_inv (omegaHom hσ) a
    rw [this]; exact Subgroup.inv_mem _ ha

theorem mem_of_rho_omega (hσ : IsUnitaryInvolution σ) (H : Subgroup (UHo σ ι))
    (hLev : ∀ a : GL ι F, leviO σ hσ a ∈ H)
    (hrho : ∀ (v : ι → F) (S : Matrix ι ι F)
      (h : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0), rho σ hσ v S h ∈ H)
    (hω : ∀ g ∈ H, omega hσ g ∈ H) (z : UHo σ ι) : z ∈ H := by
  have hlam : ∀ (y : ι → F) (T : Matrix ι ι F)
      (hT : T + cj σ T + vecMulVec (fun i => σ (y i)) y = 0), lam σ hσ y T hT ∈ H := by
    intro y T hT
    have hcond : T + cj σ T + vecMulVec (fun i => - σ (y i)) (fun i => σ (-σ (y i))) = 0 := by
      have : vecMulVec (fun i => - σ (y i)) (fun i => σ (-σ (y i))) =
          vecMulVec (fun i => σ (y i)) y := by
        ext x z; simp [vecMulVec_apply, hσ.invol]
      rw [this]; exact hT
    have e : omegaHom hσ (rho σ hσ (fun i => - σ (y i)) T hcond) = lam σ hσ y T hT := by
      change omega hσ _ = _
      rw [omega_rho]
      exact lam_congr hσ (by ext i; simp [hσ.invol]) rfl _ _
    rw [← e]
    exact hω _ (hrho _ _ _)
  obtain ⟨a, v₁, S₁, h₁, y, T, hT, v₂, S₂, h₂, rfl⟩ := bruhat_odd hσ z
  exact H.mul_mem (H.mul_mem (H.mul_mem (hLev a) (hrho _ _ _)) (hlam _ _ _)) (hrho _ _ _)

/-- `SU_{2m+1}`, `m ≥ 2`: generated by 14 elements. -/
theorem genBy_UHo_two [Finite F] (hσ : IsUnitaryInvolution σ) {m : ℕ} (hm : 2 ≤ m) :
    GenBy 14 (UHo σ (Fin m)) := by
  obtain ⟨δ, hδ⟩ := hσ.exists_ne
  have hτ : σ (σ δ - δ) = -(σ δ - δ) := by rw [map_sub, hσ.invol]; ring
  have hτ0 : σ δ - δ ≠ 0 := sub_ne_zero.2 hδ
  obtain ⟨ζ, hζ0, hζ⟩ := LieCommon.exists_primitive F
  obtain ⟨x, hx⟩ := LieCommon.genBy_five_sl m hm F
  let i0 : Fin m := ⟨0, by omega⟩
  let k : Fin m := ⟨1, by omega⟩
  have hk : k ≠ i0 := by simp [k, i0, Fin.ext_iff]
  obtain ⟨S0, h0⟩ := exists_single_cond hσ i0
  let S₀ : Fin (5 + 2) → UHo σ (Fin m) :=
    Fin.append (fun i => leviOSL hσ (x i)) ![leviOTorus hσ i0 (Units.mk0 ζ hζ0),
      rho σ hσ (Pi.single i0 1) S0 h0]
  let y : Fin (7 + 7) → UHo σ (Fin m) := Fin.append S₀ (fun i => omega hσ (S₀ i))
  refine ⟨y, ?_⟩
  set H := Subgroup.closure (Set.range y) with hH
  have hS₀ : ∀ i, S₀ i ∈ H := fun i =>
    Subgroup.subset_closure ⟨Fin.castAdd 7 i, by simp [y]⟩
  have hSL : ∀ a : SpecialLinearGroup (Fin m) F, leviOSL hσ a ∈ H := by
    intro a
    have ha : a ∈ Subgroup.closure (Set.range x) := hx ▸ Subgroup.mem_top a
    induction ha using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      have := hS₀ (Fin.castAdd 2 i)
      simpa [S₀] using this
    | one => simpa using H.one_mem
    | mul _ _ _ _ ha hb => rw [map_mul]; exact H.mul_mem ha hb
    | inv _ _ ha => rw [map_inv]; exact H.inv_mem ha
  have hT : ∀ d : Fˣ, leviO σ hσ (torusUnit i0 d) ∈ H := by
    intro d
    obtain ⟨n, hn⟩ := hζ (d : F) d.ne_zero
    have hd : d = (Units.mk0 ζ hζ0) ^ n := Units.ext (by simpa using hn)
    have : leviO σ hσ (torusUnit i0 d) = (leviOTorus hσ i0 (Units.mk0 ζ hζ0)) ^ n := by
      rw [← map_pow, ← hd]; rfl
    rw [this]
    have e0 : S₀ (Fin.natAdd 5 0) = leviOTorus hσ i0 (Units.mk0 ζ hζ0) := by
      simp only [S₀]; rw [Fin.append_right]; rfl
    exact H.pow_mem (e0 ▸ hS₀ (Fin.natAdd 5 0)) n
  have hLev := leviO_mem_of hσ i0 H hSL hT
  have hu : rho σ hσ (Pi.single i0 1) S0 h0 ∈ H := by
    have e1 : S₀ (Fin.natAdd 5 1) = rho σ hσ (Pi.single i0 1) S0 h0 := by
      simp only [S₀]; rw [Fin.append_right]; rfl
    exact e1 ▸ hS₀ (Fin.natAdd 5 1)
  have hbase0 := rho0_base hσ H i0 S0 h0 hu δ
    (smul_single_mem_rhoV hσ H hLev i0 k hk S0 h0 hu i0 δ)
  have hZ := rho0_mem_of hσ hτ hτ0 H hLev i0 k hk hbase0
  have hrho := rho_mem_of hσ H hLev hZ i0 k hk S0 h0 hu
  rw [eq_top_iff]
  intro z _
  exact mem_of_rho_omega hσ H hLev hrho (omega_closed hσ S₀) z

theorem rhoV_gl (hσ : IsUnitaryInvolution σ) (H : Subgroup (UHo σ ι))
    (hLev : ∀ a : GL ι F, leviO σ hσ a ∈ H) (a : GL ι F) (w : ι → F) (hw : w ∈ rhoV hσ H) :
    (dOf σ a)⁻¹ • ((a : Matrix ι ι F) *ᵥ w) ∈ rhoV hσ H := by
  obtain ⟨S, h, hH⟩ := hw
  have e := leviO_mul_rho hσ a w S h
  have e' := mul_inv_eq_iff_eq_mul.2 e
  refine ⟨_, rho_cond_conj hσ _ _ (dOf_norm σ hσ a) h, ?_⟩
  rw [← e']
  exact H.mul_mem (H.mul_mem (hLev _) hH) (H.inv_mem (hLev _))

theorem torus_fin_one (hσ : IsUnitaryInvolution σ) (s : Fˣ) (w : Fin 1 → F) :
    (dOf σ (torusUnit (0 : Fin 1) s))⁻¹ • ((torusUnit (0 : Fin 1) s : Matrix (Fin 1) (Fin 1) F) *ᵥ w)
      = ((s : F) ^ 2 / σ s) • w := by
  have hdet := det_torusUnit (F := F) (0 : Fin 1) s
  have hs : (s : F) ≠ 0 := s.ne_zero
  have hss : σ (s : F) ≠ 0 := (map_ne_zero σ).2 hs
  ext x
  have hx : x = 0 := Subsingleton.elim _ _
  subst hx
  simp only [dOf, hdet, Pi.smul_apply, smul_eq_mul, inv_div]
  have : ((torusUnit (0 : Fin 1) s : GL (Fin 1) F) : Matrix (Fin 1) (Fin 1) F) *ᵥ w =
      fun _ => (s : F) * w 0 := by
    ext y
    have hy : y = 0 := Subsingleton.elim _ _
    subst hy
    simp [torusUnit, Matrix.mulVec, dotProduct]
  rw [this]
  field_simp

theorem exists_mu (hσ : IsUnitaryInvolution σ) (h3 : ∃ s : F, s ≠ 0 ∧ σ s * s ≠ 1) :
    ∃ s : F, s ≠ 0 ∧ σ (s ^ 2 / σ s) ≠ s ^ 2 / σ s := by
  by_cases h2 : (2 : F) = 0
  · -- characteristic two
    obtain ⟨s1, hs1, hn1⟩ := h3
    obtain ⟨c, hc⟩ := hσ.trace_surj 1 (map_one σ)
    set d : F := σ s1 * s1 with hd
    have hdf : σ d = d := hσ.norm_fixed s1
    have hd0 : d ≠ 0 := mul_ne_zero ((map_ne_zero σ).2 hs1) hs1
    have hsq : d + d ^ 2 ≠ 0 := by
      intro h
      have : d * (1 + d) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · exact hd0 h
      · exact hn1 (by linear_combination h - h2)
    -- any `s` of trace `1` and norm `≠ 1` works
    have aux : ∀ s : F, s + σ s = 1 → σ s * s ≠ 1 → ∃ s : F, s ≠ 0 ∧
        σ (s ^ 2 / σ s) ≠ s ^ 2 / σ s := by
      intro s hs hN
      have hs0 : s ≠ 0 := by
        rintro rfl
        simp at hs
      have hss : σ s ≠ 0 := (map_ne_zero σ).2 hs0
      refine ⟨s, hs0, fun h => hN ?_⟩
      rw [map_div₀, map_pow, hσ.invol] at h
      have h' : σ s ^ 3 = s ^ 3 := by
        field_simp at h
        linear_combination h
      have e : σ s = 1 - s := by linear_combination hs
      rw [e] at h' ⊢
      have h'' : 1 + s + s ^ 2 = 0 := by
        linear_combination h' + (2 * s - s ^ 2 + s ^ 3) * h2
      linear_combination (-1) * h'' + s * h2
    by_cases hcN : σ c * c = 1
    · refine aux (c + d) ?_ ?_
      · rw [map_add, hdf]; linear_combination hc + d * h2
      · rw [map_add, hdf]
        intro h
        apply hsq
        have : σ c * c + d + d ^ 2 = 1 := by
          linear_combination h - d * hc
        linear_combination this - hcN
    · exact aux c hc hcN
  · obtain ⟨t, ht0, ht⟩ := hσ.exists_traceZero
    have hσt : σ t = -t := by linear_combination ht
    refine ⟨t, ht0, ?_⟩
    have e : t ^ 2 / σ t = -t := by
      rw [hσt]; field_simp
    rw [e, map_neg, hσt, neg_neg]
    intro h
    apply ht0
    have : (2 : F) * t = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left h2

theorem decomp_fix (hσ : IsUnitaryInvolution σ) {μ : F} (hμ : σ μ ≠ μ) (x : F) :
    ∃ a b : F, σ a = a ∧ σ b = b ∧ x = a + b * μ := by
  have hne : μ - σ μ ≠ 0 := sub_ne_zero.2 (Ne.symm hμ)
  have hne' : σ μ - μ ≠ 0 := sub_ne_zero.2 hμ
  refine ⟨x - (x - σ x) / (μ - σ μ) * μ, (x - σ x) / (μ - σ μ), ?_, ?_, by ring⟩
  · simp only [map_sub, map_div₀, map_mul, hσ.invol]
    field_simp
    ring
  · simp only [map_sub, map_div₀, hσ.invol]
    field_simp
    ring

/-- `SU_3(q)`, `q > 2`: `UHo σ (Fin 1)` is generated by 4 elements. -/
theorem genBy_UHo_one [Finite F] (hσ : IsUnitaryInvolution σ)
    (h3 : ∃ s : F, s ≠ 0 ∧ σ s * s ≠ 1) : GenBy cLie (UHo σ (Fin 1)) := by
  refine GenBy.mono (c := 4) (by decide) ?_
  obtain ⟨ζ, hζ0, hζ⟩ := LieCommon.exists_primitive F
  let i0 : Fin 1 := 0
  obtain ⟨S0, h0⟩ := exists_single_cond hσ i0
  let S₀ : Fin 2 → UHo σ (Fin 1) :=
    ![leviOTorus hσ i0 (Units.mk0 ζ hζ0), rho σ hσ (Pi.single i0 1) S0 h0]
  let y : Fin (2 + 2) → UHo σ (Fin 1) := Fin.append S₀ (fun i => omega hσ (S₀ i))
  refine ⟨y, ?_⟩
  set H := Subgroup.closure (Set.range y) with hH
  have hS₀ : ∀ i, S₀ i ∈ H := fun i =>
    Subgroup.subset_closure ⟨Fin.castAdd 2 i, by simp [y]⟩
  have hSL : ∀ a : SpecialLinearGroup (Fin 1) F, leviOSL hσ a ∈ H := by
    intro a
    have : a = 1 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi hj
      have := a.2
      rw [Matrix.det_unique] at this
      simpa using this
    rw [this, map_one]; exact H.one_mem
  have hT : ∀ d : Fˣ, leviO σ hσ (torusUnit i0 d) ∈ H := by
    intro d
    obtain ⟨n, hn⟩ := hζ (d : F) d.ne_zero
    have hd : d = (Units.mk0 ζ hζ0) ^ n := Units.ext (by simpa using hn)
    have : leviO σ hσ (torusUnit i0 d) = (leviOTorus hσ i0 (Units.mk0 ζ hζ0)) ^ n := by
      rw [← map_pow, ← hd]; rfl
    rw [this]
    have e0 : S₀ 0 = leviOTorus hσ i0 (Units.mk0 ζ hζ0) := rfl
    exact H.pow_mem (e0 ▸ hS₀ 0) n
  have hLev := leviO_mem_of hσ i0 H hSL hT
  have hu : rho σ hσ (Pi.single i0 1) S0 h0 ∈ H := by
    have e1 : S₀ 1 = rho σ hσ (Pi.single i0 1) S0 h0 := rfl
    exact e1 ▸ hS₀ 1
  have he : (Pi.single i0 1 : Fin 1 → F) ∈ rhoV hσ H := ⟨S0, h0, hu⟩
  have Wmul : ∀ (s : Fˣ) (w : Fin 1 → F), w ∈ rhoV hσ H →
      ((s : F) ^ 2 / σ s) • w ∈ rhoV hσ H := by
    intro s w hw
    rw [← torus_fin_one hσ s w]
    exact rhoV_gl hσ H hLev (torusUnit (0 : Fin 1) s) w hw
  obtain ⟨s0, hs0, hμ⟩ := exists_mu hσ h3
  set μ : F := s0 ^ 2 / σ s0 with hμdef
  have hfix : ∀ a : F, σ a = a → a • (Pi.single i0 1 : Fin 1 → F) ∈ rhoV hσ H := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0; simpa using (rhoV hσ H).zero_mem
    have := Wmul (Units.mk0 a ha0) _ he
    simpa [ha, pow_two, ha0] using this
  have hfixμ : ∀ b : F, σ b = b → (b * μ) • (Pi.single i0 1 : Fin 1 → F) ∈ rhoV hσ H := by
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using (rhoV hσ H).zero_mem
    have hbs : b * s0 ≠ 0 := mul_ne_zero hb0 hs0
    have := Wmul (Units.mk0 (b * s0) hbs) _ he
    have e : ((Units.mk0 (b * s0) hbs : Fˣ) : F) ^ 2 / σ ((Units.mk0 (b * s0) hbs : Fˣ) : F) =
        b * μ := by
      simp only [Units.val_mk0, map_mul, hb, hμdef]
      have : σ s0 ≠ 0 := (map_ne_zero σ).2 hs0
      field_simp
    rwa [e] at this
  have hμ' : σ μ ≠ μ := hμ
  have hW : ∀ x : F, x • (Pi.single i0 1 : Fin 1 → F) ∈ rhoV hσ H := by
    intro x
    obtain ⟨a, b, ha, hb, rfl⟩ := decomp_fix hσ hμ' x
    rw [add_smul]
    exact (rhoV hσ H).add_mem (hfix a ha) (hfixμ b hb)
  have hbase0 := rho0_base hσ H i0 S0 h0 hu μ (by simpa using hW μ)
  set Z0 : F := σ μ - μ with hZ0
  have hZ00 : Z0 ≠ 0 := sub_ne_zero.2 hμ'
  have hσZ0 : σ Z0 = -Z0 := by rw [hZ0, map_sub, hσ.invol]; ring
  have hZ : ∀ (Z : Matrix (Fin 1) (Fin 1) F) (hZ : Z + cj σ Z = 0), rho0 hσ Z hZ ∈ H := by
    intro Z hZ
    have hz : σ (Z 0 0) = -(Z 0 0) := by
      have := congrFun (congrFun hZ 0) 0
      simp only [Matrix.add_apply, cj_apply, Matrix.zero_apply] at this
      linear_combination this
    have hr : σ (Z 0 0 / Z0) = Z 0 0 / Z0 := by
      rw [map_div₀, hz, hσZ0, neg_div_neg_eq]
    obtain ⟨c, hc⟩ := hσ.exists_norm hr
    by_cases hc0 : c = 0
    · have hz0 : Z 0 0 = 0 := by
        rw [hc0, map_zero, zero_mul] at hc
        exact (div_eq_zero_iff.1 hc.symm).resolve_right hZ00
      have : Z = 0 := by
        ext i j
        have hi : i = 0 := Subsingleton.elim _ _
        have hj : j = 0 := Subsingleton.elim _ _
        subst hi hj; simpa using hz0
      subst this
      have h1 := rho0_zero (σ := σ) (ι := Fin 1) hσ
      simpa [h1] using H.one_mem
    · have h := leviO_rho0 hσ (torusUnit (0 : Fin 1) (Units.mk0 c hc0))
        (Z0 • vecMulVec (Pi.single i0 1 : Fin 1 → F) (fun i => σ ((Pi.single i0 1 : Fin 1 → F) i)))
        (by
          have := cond_comm hσ (μ • (Pi.single i0 1 : Fin 1 → F)) (Pi.single i0 1)
          convert this using 2
          · ext x y; simp [vecMulVec_apply, hZ0]; ring
          · ext x y; simp [vecMulVec_apply, cj_apply, hσ.invol, hZ0]; ring)
      have hmem := H.mul_mem (H.mul_mem (hLev (torusUnit (0 : Fin 1) (Units.mk0 c hc0))) hbase0)
        (H.inv_mem (hLev (torusUnit (0 : Fin 1) (Units.mk0 c hc0))))
      rw [h] at hmem
      have eZ : ((torusUnit (0 : Fin 1) (Units.mk0 c hc0) : GL (Fin 1) F) : Matrix (Fin 1) (Fin 1) F) *
          (Z0 • vecMulVec (Pi.single i0 1 : Fin 1 → F) (fun i => σ ((Pi.single i0 1 : Fin 1 → F) i))) *
          cj σ ((torusUnit (0 : Fin 1) (Units.mk0 c hc0) : GL (Fin 1) F) : Matrix (Fin 1) (Fin 1) F) = Z := by
        ext i j
        have hi : i = 0 := Subsingleton.elim _ _
        have hj : j = 0 := Subsingleton.elim _ _
        subst hi hj
        have hzr : Z 0 0 = σ c * c * Z0 := by rw [hc]; field_simp
        simp [torusUnit, Matrix.mul_apply, cj_apply, vecMulVec_apply, i0, hzr]
        ring
      rw [rho0_congr hσ eZ _ hZ] at hmem
      exact hmem
  have hrho : ∀ (v : Fin 1 → F) (S : Matrix (Fin 1) (Fin 1) F)
      (h : S + cj σ S + vecMulVec v (fun i => σ (v i)) = 0), rho σ hσ v S h ∈ H := by
    intro v S h
    refine rho_mem_of_rhoV hσ H hZ v ?_ S h
    have : v = (v 0) • (Pi.single i0 1 : Fin 1 → F) := by
      ext x; have hx : x = 0 := Subsingleton.elim _ _
      subst hx; simp [i0]
    rw [this]; exact hW _
  rw [eq_top_iff]
  intro z _
  exact mem_of_rho_omega hσ H hLev hrho (omega_closed hσ S₀) z

/-- The odd special unitary group `UHo σ (Fin m)` of dimension `2m+1 ≥ 3` is generated by
`cLie` elements (excluding `SU_3(2)`). -/
theorem genBy_UHo [Finite F] (hσ : IsUnitaryInvolution σ) {m : ℕ} (hm : 1 ≤ m)
    (h3 : m = 1 → ∃ s : F, s ≠ 0 ∧ σ s * s ≠ 1) : GenBy cLie (UHo σ (Fin m)) := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    exact genBy_UHo_one hσ (h3 rfl)
  · exact GenBy.mono (by decide) (genBy_UHo_two hσ h)

end NikolovSegal.TwoGen.LieU
