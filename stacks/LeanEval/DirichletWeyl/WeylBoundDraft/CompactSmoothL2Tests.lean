module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactFourierPairing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactSmoothL2Tests
open Set MeasureTheory
open scoped ContDiff

/-- Genuine smooth compact functions on the full real line. -/
@[expose] def space : Submodule ℂ (ℝ → ℂ) where
  carrier := {g | ContDiff ℝ ∞ g ∧ HasCompactSupport g}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hg hh => ⟨hg.1.add hh.1, hg.2.add hh.2⟩
  smul_mem' := fun c _g hg => ⟨hg.1.const_smul c, hg.2.smul_left⟩

abbrev H := Lp ℂ 2 (volume : Measure ℝ)

lemma smooth (g : space) : ContDiff ℝ ∞ g.val := g.property.1
lemma compact (g : space) : HasCompactSupport g.val := g.property.2

lemma exists_bounds (g : space) : ∃ a b : ℝ, Function.support g.val ⊆ Icc a b := by
  obtain ⟨a, ha⟩ := (compact g).isCompact.bddBelow
  obtain ⟨b, hb⟩ := (compact g).isCompact.bddAbove
  exact ⟨a, b, fun x hx => ⟨ha (subset_tsupport g.val hx), hb (subset_tsupport g.val hx)⟩⟩

@[expose] def lower (g : space) : ℝ := (exists_bounds g).choose
@[expose] def upper (g : space) : ℝ := (exists_bounds g).choose_spec.choose
lemma support_bounds (g : space) : Function.support g.val ⊆ Icc (lower g) (upper g) :=
  (exists_bounds g).choose_spec.choose_spec

lemma memLp (g : space) : MemLp g.val 2 (volume : Measure ℝ) :=
  (smooth g).continuous.memLp_of_hasCompactSupport (compact g)

@[expose] def toLp : space →ₗ[ℂ] H where
  toFun g := (memLp g).toLp g.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toLp_ae (g : space) : (toLp g : ℝ → ℂ) =ᵐ[volume] g.val := (memLp g).coeFn_toLp

lemma toLp_eq_schwartz (g : space) : toLp g =
    (CompactFourierPairing.schwartz g.val (smooth g) (support_bounds g)).toLp 2 volume := by
  apply Lp.ext
  exact (toLp_ae g).trans
    (SchwartzMap.coeFn_toLp (CompactFourierPairing.schwartz g.val (smooth g) (support_bounds g)) 2 volume).symm

@[expose] def ofReal (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : space :=
  ⟨fun x => (φ x : ℂ), by
    change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ)
    exact Complex.ofRealCLM.contDiff.comp hφ, by
    change IsCompact (closure {x | (φ x : ℂ) ≠ 0})
    change IsCompact (closure {x | φ x ≠ 0}) at hc
    simpa only [Complex.ofReal_ne_zero] using hc⟩

lemma inner_ofReal (F : H) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    inner ℂ (toLp (ofReal φ hφ hc)) F = ∫ x : ℝ, φ x • F x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toLp_ae (ofReal φ hφ hc)] with x hx
  rw [hx]
  simp only [ofReal, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]

lemma orthogonal_range : (LinearMap.range toLp)ᗮ = ⊥ := by
  apply bot_unique
  intro F hF
  have hz : ∀ᵐ x ∂volume, x ∈ (univ : Set ℝ) → F x = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_univ
      (((Lp.memLp F).locallyIntegrable (by norm_num)).locallyIntegrableOn univ)
    intro φ hφ hc hs
    rw [← inner_ofReal F φ hφ hc]
    exact (Submodule.mem_orthogonal _ _).mp hF _ (LinearMap.mem_range_self toLp _)
  have he : F = 0 := by
    apply Lp.ext
    filter_upwards [hz, Lp.coeFn_zero (E := ℂ) (p := (2 : ENNReal)) (μ := (volume : Measure ℝ))] with x hx h0
    exact (hx (mem_univ x)).trans h0.symm
  exact he ▸ Submodule.zero_mem _

lemma denseRange_toLp : DenseRange toLp := by
  have h : (LinearMap.range toLp).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr orthogonal_range
  change Dense (Set.range toLp)
  rw [dense_iff_closure_eq]
  have hh := congrArg (fun S : Submodule ℂ H => (S : Set H)) h
  simpa only [Submodule.topologicalClosure_coe, Submodule.top_coe, LinearMap.coe_range] using hh

end DirichletWeylBound.CompactSmoothL2Tests
