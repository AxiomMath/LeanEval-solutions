module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhRetainedPrincipalAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhRetainedWidthScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhRetainedWidthFamily
open Complex Real ProductMellin PhysicalProfileDyadic HOctantPoisson

/-- One positive width cap works for every smaller positive exponent. The constant
may depend on that exponent; the original radius threshold is uniform in it. -/
theorem exists_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (γ η E : ℝ)(hγ : 0<γ)(hη : 0<η)(hE : 0<E)(M : ℕ) :
    ∃δ₀ R₀ : ℝ,0<δ₀ ∧ δ₀≤1/2 ∧ 4≤R₀ ∧ ∀δ : ℝ,0<δ → δ≤δ₀ →
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T Δ : ℝ,∀K : ℕ,
    64*Real.pi≤T → (q:ℝ)^γ≤T → 1≤Δ → T^δ≤Δ → Δ^2≤T → R₀≤((q:ℝ)*T)^η →
    (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
    ‖AdmissibleShortSinhBroadPhysical.familyPiece χ T Δ (((q:ℝ)*T)^η) M (AdmissibleShortMinusResonance.middle q T K) 1‖≤
      C*T*((q:ℝ)*T)^E := by
  obtain ⟨C₁,R₀,hC₁,hR₀,hmain⟩ := SinhRetainedPrincipalAssembly.exists_bound hA hprime η E hη hE M
  refine ⟨1/2,R₀,by norm_num,le_rfl,hR₀,?_⟩
  intro δ hδ _
  obtain ⟨C₂,hC₂,houter⟩ := AdmissibleShortSinhBroadOuter.exists_rapid_bound γ δ 0 hγ hδ le_rfl M
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro q _ hq χ hχ T Δ K hT hhigh hΔ hwidth hDT hR hK
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT2 : 2≤T := by nlinarith [Real.pi_gt_three]
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 1≤(q:ℝ)*T := one_le_mul_of_one_le_of_one_le hq1 hT1
  have ho := houter q χ T Δ (((q:ℝ)*T)^η) K (AdmissibleShortMinusResonance.middle q T K)
    hT2 hhigh hΔ hwidth hDT (fun _=>Finset.filter_subset ..) hK
  simp only [neg_zero,Real.rpow_zero,mul_one] at ho
  exact (hmain q hq χ hχ T Δ K hT hΔ hDT hR).trans
    ((add_le_add (le_refl _) ho).trans (SinhRetainedWidthScalar.absorb_constant hC₂.le hT1 hQ hE.le))

/-- Actual power width and high-height threshold used by the original broad bound.
Both original R=Q^eta and physical cutoff K remain literal. -/
theorem exists_power_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (γ η E : ℝ)(hγ : 0<γ)(hη : 0<η)(hE : 0<E)(M : ℕ) :
    ∃δ₀ R₀ : ℝ,0<δ₀ ∧ δ₀≤1/2 ∧ 4≤R₀ ∧ ∀δ : ℝ,0<δ → δ≤δ₀ →
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,∀K : ℕ,
    64*Real.pi*(q:ℝ)^γ≤T → R₀≤((q:ℝ)*T)^η →
    (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
    ‖AdmissibleShortSinhBroadPhysical.familyPiece χ T (T^δ) (((q:ℝ)*T)^η) M (AdmissibleShortMinusResonance.middle q T K) 1‖≤
      C*T*((q:ℝ)*T)^E := by
  obtain ⟨δ₀,R₀,hδ₀,hδhalf,hR₀,hb⟩ := exists_bound hA hprime γ η E hγ hη hE M
  refine ⟨δ₀,R₀,hδ₀,hδhalf,hR₀,?_⟩
  intro δ hδ hδcap
  obtain ⟨C,hC,hb⟩ := hb δ hδ hδcap
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ T K hT hR hK
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hqpow : 1≤(q:ℝ)^γ := Real.one_le_rpow hq1 hγ.le
  have hTlo : 64*Real.pi≤T := by nlinarith only [hT,hqpow,Real.pi_pos]
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hhigh : (q:ℝ)^γ≤T := by nlinarith only [hT,hqpow,Real.pi_gt_three]
  obtain ⟨hΔ,hDT⟩ := SinhRetainedWidthScalar.width hT1 hδ.le (hδcap.trans hδhalf)
  exact hb q hq χ hχ T (T^δ) K hTlo hhigh hΔ le_rfl hDT hR hK

end DirichletWeylBound.SinhRetainedWidthFamily
