module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhBroadPacketCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.BroadRelevantPowerProduct
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortHFullFamily

lemma scale_le {q : ℕ} [NeZero q] {T : ℝ} (hQ : 1≤(q:ℝ)*T)
    {M K : ℕ} {k : Index 4}
    (hk : k∈BroadPhysicalPacketCount.relevant (cutoffs q T M) K) (i : Fin 4) :
    scales k i≤8*((q:ℝ)*T)^SinhBroadPacketCount.order M := by
  obtain ⟨_,x,hx⟩ := BroadPhysicalPacketCount.mem_relevant.mp hk
  have hs := BroadPhysicalPacketCount.scale_upper hx i
  have hc := SinhBroadPacketCount.cutoff_le hQ M i
  have hp := Real.one_le_rpow hQ (SinhBroadPacketCount.order_nonneg M)
  nlinarith only [hs,hc,hp]

lemma product_le {q : ℕ} [NeZero q] {T : ℝ} (hQ : 1≤(q:ℝ)*T)
    {M K : ℕ} {k : Index 4}
    (hk : k∈BroadPhysicalPacketCount.relevant (cutoffs q T M) K) :
    (∏i,scales k i)≤4096*((q:ℝ)*T)^(4*SinhBroadPacketCount.order M) := by
  have hQ0 : 0<(q:ℝ)*T := lt_of_lt_of_le zero_lt_one hQ
  calc
    _ ≤ ∏i : Fin 4,8*((q:ℝ)*T)^SinhBroadPacketCount.order M :=
      Finset.prod_le_prod₀ (fun i _ => (scales_pos k i).le) (fun i _ => scale_le hQ hk i)
    _ = (8*((q:ℝ)*T)^SinhBroadPacketCount.order M)^4 := by simp
    _ = _ := by rw [mul_pow,←Real.rpow_mul_natCast hQ0.le]; norm_num; congr 1; ring

lemma power_product_le {q : ℕ} [NeZero q] {T : ℝ} (hT : 1≤T)
    {M K : ℕ} {k : Index 4}
    (hk : k∈BroadPhysicalPacketCount.relevant (cutoffs q T M) K)
    {ε : ℝ} (hε : 0≤ε) :
    ((q:ℝ)*(∏i,scales k i))^ε≤4096^ε*((q:ℝ)*T)^((4*SinhBroadPacketCount.order M+1)*ε) := by
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 1≤(q:ℝ)*T := by nlinarith
  have hQ0 : 0<(q:ℝ)*T := lt_of_lt_of_le zero_lt_one hQ
  have hqQ : (q:ℝ)≤(q:ℝ)*T := le_mul_of_one_le_right (Nat.cast_nonneg q) hT
  have hb : (q:ℝ)*(∏i,scales k i)≤4096*((q:ℝ)*T)^(4*SinhBroadPacketCount.order M+1) := by
    calc
      _ ≤ ((q:ℝ)*T)*(4096*((q:ℝ)*T)^(4*SinhBroadPacketCount.order M)) :=
        mul_le_mul hqQ (product_le hQ hk) (Finset.prod_nonneg (fun i _ => (scales_pos k i).le)) hQ0.le
      _ = _ := by rw [Real.rpow_add hQ0,Real.rpow_one]; ring
  calc
    _ ≤ (4096*((q:ℝ)*T)^(4*SinhBroadPacketCount.order M+1))^ε :=
      Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg q) (Finset.prod_nonneg (fun i _ => (scales_pos k i).le))) hb hε
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hQ0.le]

end DirichletWeylBound.BroadRelevantPowerProduct
