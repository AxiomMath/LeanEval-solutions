module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicScaleCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.OuterHarmonicWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortOuterMass
open Real AdmissibleShortDyadicWindow DyadicTailSummation

lemma indices_injective : Function.Injective DyadicPoisson.indices := by
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have ha : a=a' := h0
  have hb : b=b' := h1
  have hc : c=c' := h2
  subst a';subst b';subst c';rfl

/-- The retained spatial dyadic scales have only an arbitrary small power loss. -/
theorem exists_scale_count (ε : ℝ) (hε : 0<ε) :
    ∃K : ℝ,0<K ∧ ∀Q : ℝ,2≤Q →
      (((good Q).image (fun v=>v.2)).card:ℝ)≤K*Q^ε := by
  obtain ⟨K,hK,hb⟩ := DyadicScaleCount.exists_card_bound 3 (L:=(3:ℝ)) (by norm_num) hε
  refine ⟨K,hK,?_⟩
  intro Q hQ
  let S := (good Q).image (fun v=>v.2)
  have h : (((S.image DyadicPoisson.indices).card):ℝ)≤K*Q^ε := hb Q (by linarith) _ (by
    intro k hk i
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
    have hvb := inside_bounds hQ ((mem_good hQ v).mp hv)
    fin_cases i
    · simpa [DyadicPoisson.indices] using hvb.2.1
    · simpa [DyadicPoisson.indices] using hvb.2.2.1
    · simpa [DyadicPoisson.indices] using hvb.2.2.2)
  simpa only [Finset.card_image_of_injective S indices_injective] using h

lemma norm_coefficient_le (q : ℕ) (v : Index) :
    ‖AdmissibleShortHFullFamily.coefficient q v‖≤2/((v.1+1:ℕ):ℝ) := by
  unfold AdmissibleShortHFullFamily.coefficient
  split_ifs
  · rw [Complex.norm_real,Real.norm_of_nonneg (PrimalOuterDecay.coefficient_nonneg _)]
    unfold PrimalOuterDecay.coefficient
    ring_nf
    rfl
  · simp only [norm_zero]
    positivity

/-- The literal retained d-weight and spatial dyadic family cost only Q^epsilon.
The d count is treated harmonically rather than by the crude cardinality of the retained box. -/
theorem exists_weighted_bound (ε : ℝ) (hε : 0<ε) :
    ∃K : ℝ,0<K ∧ ∀ (q : ℕ) (Q : ℝ),2≤Q →
      (∑v∈good Q,‖AdmissibleShortHFullFamily.coefficient q v‖)≤K*Q^ε := by
  obtain ⟨K,hK,hcount⟩ := exists_scale_count (ε/2) (by positivity)
  refine ⟨2*K*(1+3/(ε/2)),by positivity,?_⟩
  intro q Q hQ
  have hQ0 : 0<Q := by linarith
  let S := (good Q).image (fun v=>v.2)
  let M := ⌊Q^3⌋₊
  have hsub : good Q⊆(Finset.range M).product S := by
    intro v hv
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr ?_,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
    have hd := (inside_bounds hQ ((mem_good hQ v).mp hv)).1
    have hd' : v.1+1≤M := Nat.le_floor hd
    omega
  have hsum : (∑d∈Finset.range M,(((d+1:ℕ):ℝ))⁻¹)≤(1+3/(ε/2))*Q^(ε/2) := by
    have hh := OuterHarmonicWeight.sum_inv_le (by linarith : 1≤Q) (by norm_num : (0:ℝ)≤3)
      (by positivity : 0<ε/2) M (by simpa only [Real.rpow_ofNat] using Nat.floor_le (show 0≤Q^3 by positivity))
    have he : (∑d∈Finset.range M,(((d+1:ℕ):ℝ))⁻¹)=(harmonic M:ℝ) := by simp [harmonic]
    rw [he,harmonic_eq_sum_Icc]
    simpa only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using hh
  calc
    _ ≤ ∑v∈good Q,2/((v.1+1:ℕ):ℝ) := Finset.sum_le_sum (fun v _=>norm_coefficient_le q v)
    _ ≤ ∑v∈(Finset.range M).product S,2/((v.1+1:ℕ):ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros;positivity)
    _ = (S.card:ℝ)*2*(∑d∈Finset.range M,(((d+1:ℕ):ℝ))⁻¹) := by
      simp [Finset.sum_product,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul,mul_assoc,mul_comm,mul_left_comm]
    _ ≤ (K*Q^(ε/2))*2*((1+3/(ε/2))*Q^(ε/2)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (hcount Q hQ) (by norm_num)
      · exact hsum
      · positivity
      · positivity
    _ = _ := by
      have he : Q^(ε/2)*Q^(ε/2)=Q^ε := by rw [←Real.rpow_add hQ0];congr 1;ring
      calc
        _ = (2*K*(1+3/(ε/2)))*(Q^(ε/2)*Q^(ε/2)) := by ring
        _ = _ := by rw [he]

end DirichletWeylBound.AdmissibleShortOuterMass
