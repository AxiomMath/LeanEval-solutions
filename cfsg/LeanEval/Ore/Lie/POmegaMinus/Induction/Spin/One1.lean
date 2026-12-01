module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.Final
public import LeanEval.Ore.Lie.POmegaMinus.Base.Main

/-!
# `m = 1`: reflections in the anisotropic plane and their action in `Φ`-coordinates
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal
open CFSG.LeanEval.Ore.OmegaMinus.Base

variable {K : Type} [Field K] [Finite K] {b c : K} [Fact (Irreducible (fp b c))]

theorem herm_antidiag (ω : F b c) : Herm b c !![0, ω; sg b c ω, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Herm, ct, sg_sg]

/-- the vector of the anisotropic plane corresponding to `ω ∈ K'` -/
@[expose] noncomputable def wvec (b c : K) [Fact (Irreducible (fp b c))] (ω : F b c) : Idx 1 → K :=
  Classical.choose (herm_exists b c (herm_antidiag ω))

theorem Phi_wvec (ω : F b c) : Phi b c (wvec b c ω) = !![0, ω; sg b c ω, 0] :=
  Classical.choose_spec (herm_exists b c (herm_antidiag ω))

theorem wvec_x (ω : F b c) : wvec b c ω (.inl 0) = 0 := by
  have := congrFun (congrFun (Phi_wvec ω) 0) 0
  simp [Phi] at this
  exact (alg_inj b c (by simpa using this))

theorem wvec_y (ω : F b c) : wvec b c ω (.inr (.inl 0)) = 0 := by
  have := congrFun (congrFun (Phi_wvec ω) 1) 1
  simp [Phi] at this
  exact (alg_inj b c (by simpa using this))

theorem Wv_wvec (ω : F b c) : Wv b c (wvec b c ω) = ω := by
  have := congrFun (congrFun (Phi_wvec ω) 0) 1
  simpa [Phi, Wv] using this

theorem algQ_wvec (ω : F b c) : algebraMap K (F b c) (Q 1 K b c (wvec b c ω)) = ω * sg b c ω := by
  rw [algQ' b c, wvec_x, wvec_y, Wv_wvec]; simp

/-- Hilbert 90 for `K'/K`, explicit: a norm-one `θ` is `ω / σ ω`. -/
theorem h90 {θ : F b c} (hθ : θ * sg b c θ = 1) : ∃ ω : F b c, ω ≠ 0 ∧ ω = θ * sg b c ω := by
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have hs : sg b c θ = θ⁻¹ := sg_inv_of_norm b c hθ
  by_cases h1 : 1 + θ = 0
  · have hθ1 : θ = -1 := by linear_combination h1
    refine ⟨algebraMap K (F b c) b + 2 * rt b c, two_rt_ne b c, ?_⟩
    have e : sg b c (algebraMap K (F b c) b + 2 * rt b c) = -(algebraMap K (F b c) b + 2 * rt b c) := by
      simp only [map_add, map_mul, sg_alg, sg_rt, map_ofNat]
      ring
    rw [e, hθ1]; ring
  · refine ⟨1 + θ, h1, ?_⟩
    rw [map_add, map_one, hs]
    field_simp
    ring

theorem Wv_sub (v w : Idx 1 → K) : Wv b c (v - w) = Wv b c v - Wv b c w := by
  simp [Wv, wv]; ring

theorem wvec_ne {ω : F b c} (hω : ω ≠ 0) : qs 1 K b c (wvec b c ω) ≠ 0 := by
  rw [qs_apply]
  intro h
  have := algQ_wvec ω
  rw [h, map_zero] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · exact hω h
  · exact hω (sg_eq_zero b c h)

theorem alg_polar_wvec (ω : F b c) (v : Idx 1 → K) :
    algebraMap K (F b c) (QuadraticMap.polar (qs 1 K b c) (wvec b c ω) v) =
      ω * sg b c (Wv b c v) + Wv b c v * sg b c ω := by
  rw [qs_polar]
  simp only [map_sub]
  rw [algQ' b c (wvec b c ω + v), algQ' b c v, algQ_wvec ω]
  simp only [Pi.add_apply, wvec_x, wvec_y, zero_add, Wv_add, Wv_wvec, map_add]
  ring

theorem reflect_xy (ω : F b c) (hω : ω ≠ 0) (v : Idx 1 → K) :
    reflect (qs 1 K b c) (wvec b c ω) v (.inl 0) = v (.inl 0) ∧
    reflect (qs 1 K b c) (wvec b c ω) v (.inr (.inl 0)) = v (.inr (.inl 0)) := by
  rw [reflect_apply (wvec_ne hω)]
  simp [wvec_x, wvec_y]

theorem Wv_reflect (ω : F b c) (hω : ω ≠ 0) (v : Idx 1 → K) :
    Wv b c (reflect (qs 1 K b c) (wvec b c ω) v) = -(ω / sg b c ω) * sg b c (Wv b c v) := by
  rw [reflect_apply (wvec_ne hω), Wv_sub, Wv_smul, Wv_wvec, map_div₀]
  have hq := algQ_wvec ω
  have hsω : sg b c ω ≠ 0 := fun h => hω (by
    have := sg_sg b c ω
    rw [h, map_zero] at this
    exact this.symm)
  have hq' : algebraMap K (F b c) (qs 1 K b c (wvec b c ω)) = ω * sg b c ω := by rw [qs_apply]; exact hq
  rw [hq', alg_polar_wvec]
  field_simp
  ring

end CFSG.LeanEval.Ore.OmegaMinus
