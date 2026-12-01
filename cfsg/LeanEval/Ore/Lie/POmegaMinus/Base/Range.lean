module

public import LeanEval.Ore.Lie.POmegaMinus.Base.Normal

/-!
# `Ω⁻₄(K) ≤ ρ(SL₂(K'))` (the hard half of `Ω⁻₄ ≅ PSL₂(q²)`)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus.Base

open Matrix
open scoped commutatorElement

variable {K : Type} [Field K] [Finite K] (b c : K) [Fact (Irreducible (fp b c))]

theorem gl_ext {g g' : Matrix.GeneralLinearGroup (Idx 1) K}
    (h : ∀ v, (g : Matrix (Idx 1) (Idx 1) K) *ᵥ v = (g' : Matrix (Idx 1) (Idx 1) K) *ᵥ v) : g = g' := by
  apply Units.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simpa using h v

theorem mem_iso_iff (g : Matrix.GeneralLinearGroup (Idx 1) K) :
    g ∈ CFSG.MatrixModel.isometryCore (Q 1 K b c) ↔
      ∀ v, Q 1 K b c ((g : Matrix (Idx 1) (Idx 1) K) *ᵥ v) = Q 1 K b c v := by
  constructor
  · intro hg
    unfold CFSG.MatrixModel.isometryCore at hg
    refine Subgroup.closure_induction (p := fun (g : Matrix.GeneralLinearGroup (Idx 1) K) _ => ∀ v, Q 1 K b c ((g : Matrix (Idx 1) (Idx 1) K) *ᵥ v) = Q 1 K b c v)
      (fun x hx => hx) ?_ ?_ ?_ hg
    · intro v; simp
    · intro x y _ _ hx hy v
      simp only [Units.val_mul]
      rw [← Matrix.mulVec_mulVec, hx, hy]
    · intro x _ hx v
      have := hx (((x⁻¹ : Matrix.GeneralLinearGroup (Idx 1) K) : Matrix (Idx 1) (Idx 1) K) *ᵥ v)
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at this
      exact this.symm
  · intro h
    exact Subgroup.subset_closure h

/-- stabiliser of `(e0, f0)` in the isometry group -/
@[expose] def IsStabGL (h : Matrix.GeneralLinearGroup (Idx 1) K) : Prop :=
  h ∈ CFSG.MatrixModel.isometryCore (Q 1 K b c) ∧
    (h : Matrix (Idx 1) (Idx 1) K) *ᵥ e0 = e0 ∧ (h : Matrix (Idx 1) (Idx 1) K) *ᵥ f0 = f0

theorem stabForm_gl {h : Matrix.GeneralLinearGroup (Idx 1) K} (hs : IsStabGL b c h) :
    ∃ (θ : F b c) (ε : Bool), θ * sg b c θ = 1 ∧ IsStabForm b c (h : Matrix (Idx 1) (Idx 1) K) θ ε := by
  obtain ⟨hI, he, hf⟩ := hs
  obtain ⟨θ, hθ, hor⟩ := stab_form b c _ ((mem_iso_iff b c h).1 hI) he hf
  rcases hor with h1 | h2
  · exact ⟨θ, false, hθ, fun v => by simpa [Mfun] using h1 v⟩
  · exact ⟨θ, true, hθ, fun v => by simpa [Mfun] using h2 v⟩

theorem stab_normalizes {h : Matrix.GeneralLinearGroup (Idx 1) K} (hs : IsStabGL b c h)
    (A : SpecialLinearGroup (Fin 2) (F b c)) : h * rho b c A * h⁻¹ ∈ (rho b c).range := by
  obtain ⟨θ, ε, hθ, hform⟩ := stabForm_gl b c hs
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  obtain ⟨A', hA'⟩ := normalize b c _ θ ε h0 hform A
  have key : h * rho b c A = rho b c A' * h := gl_ext (fun v => by
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
    exact hA' v)
  refine ⟨A', ?_⟩
  rw [eq_comm, ← mul_inv_eq_iff_eq_mul.2 key]

theorem stab_comm {h h' : Matrix.GeneralLinearGroup (Idx 1) K} (hs : IsStabGL b c h) (hs' : IsStabGL b c h') :
    ⁅h, h'⁆ ∈ (rho b c).range := by
  obtain ⟨θ, ε, hθ, hform⟩ := stabForm_gl b c hs
  obtain ⟨θ', ε', hθ', hform'⟩ := stabForm_gl b c hs'
  obtain ⟨α, hα, hX⟩ := comm_identity b c θ θ' hθ hθ' ε ε'
  let C : SpecialLinearGroup (Fin 2) (F b c) := ⟨CM b c α, det_CM b c hα⟩
  have hC : (C : Matrix (Fin 2) (Fin 2) (F b c)) = CM b c α := rfl
  have key : h * h' = rho b c C * (h' * h) := gl_ext (fun v => by
    apply Phi_inj b c
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
    rw [hform (h' *ᵥ v), hform' v, rho_mulVec, act_spec, hC, hform' (h *ᵥ v), hform v]
    exact hX _)
  refine ⟨C, ?_⟩
  rw [commutatorElement_def, key]
  group

theorem Q_e0 : Q 1 K b c (e0 : Idx 1 → K) = 0 := by
  simp [Q, CFSG.MatrixModel.minusQuadCore, e0, Pi.single_apply]

theorem Q_f0 : Q 1 K b c (f0 : Idx 1 → K) = 0 := by
  simp [Q, CFSG.MatrixModel.minusQuadCore, f0, Pi.single_apply]

theorem Bf_e0_f0 : Bf b c (e0 : Idx 1 → K) f0 = 1 := by
  rw [Bf_e0]; simp [f0]

theorem decomp_stab {g : Matrix.GeneralLinearGroup (Idx 1) K}
    (hg : g ∈ CFSG.MatrixModel.isometryCore (Q 1 K b c)) :
    ∃ A : SpecialLinearGroup (Fin 2) (F b c), IsStabGL b c ((rho b c A)⁻¹ * g) := by
  have hg' := (mem_iso_iff b c g).1 hg
  obtain ⟨A, hA1, hA2⟩ := exists_A_pair b c ((g : Matrix (Idx 1) (Idx 1) K) *ᵥ e0)
    ((g : Matrix (Idx 1) (Idx 1) K) *ᵥ f0) (by rw [hg', Q_e0]) (by rw [hg', Q_f0])
    (by rw [Bf_mulVec b c _ hg', Bf_e0_f0])
  refine ⟨A, ?_, ?_, ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (rho_mem_iso b c A)) hg
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← hA1, ← map_inv, rho_mulVec, act_inv_act]
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← hA2, ← map_inv, rho_mulVec, act_inv_act]

/-- Normalizer in `GL₁ (Idx 1)` of a subgroup `R`. -/
abbrev Nrm (R : Subgroup (Matrix.GeneralLinearGroup (Idx 1) K)) : Subgroup (Matrix.GeneralLinearGroup (Idx 1) K) :=
  Subgroup.normalizer (R : Set (Matrix.GeneralLinearGroup (Idx 1) K))

theorem stab_inv {h : Matrix.GeneralLinearGroup (Idx 1) K} (hs : IsStabGL b c h) : IsStabGL b c h⁻¹ := by
  obtain ⟨hI, he, hf⟩ := hs
  refine ⟨Subgroup.inv_mem _ hI, ?_, ?_⟩
  · conv_lhs => rw [← he]
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  · conv_lhs => rw [← hf]
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem stab_mem_normalizer {h : Matrix.GeneralLinearGroup (Idx 1) K} (hs : IsStabGL b c h) :
    h ∈ Nrm (rho b c).range := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · rintro ⟨B, rfl⟩
    exact stab_normalizes b c hs B
  · intro hx
    have := stab_normalizes b c (stab_inv b c hs)
    obtain ⟨y, hy⟩ := hx
    obtain ⟨B, hB⟩ := this y
    refine ⟨B, ?_⟩
    rw [hB, hy]; group

theorem comm_mem_range {g g' : Matrix.GeneralLinearGroup (Idx 1) K}
    (hg : g ∈ CFSG.MatrixModel.isometryCore (Q 1 K b c))
    (hg' : g' ∈ CFSG.MatrixModel.isometryCore (Q 1 K b c)) : ⁅g, g'⁆ ∈ (rho b c).range := by
  obtain ⟨A, hA⟩ := decomp_stab b c hg
  obtain ⟨A', hA'⟩ := decomp_stab b c hg'
  set s := (rho b c A)⁻¹ * g with hs
  set s' := (rho b c A')⁻¹ * g' with hs'
  have hgs : g = rho b c A * s := by rw [hs]; group
  have hgs' : g' = rho b c A' * s' := by rw [hs']; group
  set R := (rho b c).range with hR
  have hRN : R ≤ Nrm R := Subgroup.le_normalizer
  have hsN := stab_mem_normalizer b c hA
  have hsN' := stab_mem_normalizer b c hA'
  have hgN : g ∈ Nrm R := by
    rw [hgs]; exact Subgroup.mul_mem _ (hRN ⟨A, rfl⟩) hsN
  have hgN' : g' ∈ Nrm R := by
    rw [hgs']; exact Subgroup.mul_mem _ (hRN ⟨A', rfl⟩) hsN'
  let π : Nrm R →* Nrm R ⧸ R.subgroupOf (Nrm R) := QuotientGroup.mk' _
  have h1 : π ⟨g, hgN⟩ = π ⟨s, hsN⟩ := by
    have : (⟨g, hgN⟩ : Nrm R) = ⟨rho b c A, hRN ⟨A, rfl⟩⟩ * ⟨s, hsN⟩ := by
      apply Subtype.ext; exact hgs
    rw [this, map_mul]
    have : π ⟨rho b c A, hRN ⟨A, rfl⟩⟩ = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨A, rfl⟩
    rw [this, one_mul]
  have h2 : π ⟨g', hgN'⟩ = π ⟨s', hsN'⟩ := by
    have : (⟨g', hgN'⟩ : Nrm R) = ⟨rho b c A', hRN ⟨A', rfl⟩⟩ * ⟨s', hsN'⟩ := by
      apply Subtype.ext; exact hgs'
    rw [this, map_mul]
    have : π ⟨rho b c A', hRN ⟨A', rfl⟩⟩ = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨A', rfl⟩
    rw [this, one_mul]
  have h3 : π ⁅(⟨g, hgN⟩ : Nrm R), ⟨g', hgN'⟩⁆ = 1 := by
    rw [map_commutatorElement, h1, h2, ← map_commutatorElement]
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact stab_comm b c hA hA'
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h3
  exact h3

/-- **B.** The commutator subgroup of the isometry group of `Q₁` lies in the image of `SL₂(K')`. -/
theorem omega_le_range : OmegaM 1 K b c ≤ (rho b c).range := by
  show ⁅CFSG.MatrixModel.isometryCore (Q 1 K b c), CFSG.MatrixModel.isometryCore (Q 1 K b c)⁆ ≤ _
  rw [Subgroup.commutator_le]
  intro g hg g' hg'
  exact comm_mem_range b c hg hg'

end CFSG.LeanEval.Ore.OmegaMinus.Base
