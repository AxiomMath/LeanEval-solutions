module

public import LeanEval.NikolovSegal.Inputs.KeyThm.Interface
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Spectral bound for operators commuting with a quasirandom group action (Gowers' trick) -/

public section

namespace NikolovSegal.KeyThm.Gowers

open Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Rayleigh quotients of a linear map on a finite-dimensional space are bounded above. -/
theorem rayleigh_bddAbove (S : V →ₗ[ℂ] V) :
    BddAbove (Set.range fun x : {x : V // x ≠ 0} =>
      RCLike.re (inner ℂ (S x) (x : V)) / ‖(x : V)‖ ^ 2) := by
  let C := LinearMap.toContinuousLinearMap S
  refine ⟨‖C‖, ?_⟩
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  have hx' : 0 < ‖x‖ ^ 2 := by positivity
  rw [div_le_iff₀ hx']
  calc RCLike.re (inner ℂ (S x) x) ≤ ‖inner ℂ (S x) x‖ := RCLike.re_le_norm _
    _ ≤ ‖S x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ (‖C‖ * ‖x‖) * ‖x‖ := by
        gcongr
        exact C.le_opNorm x
    _ = ‖C‖ * ‖x‖ ^ 2 := by ring

theorem spectral_bound {Γ : Type*} [Group Γ] (m : ℕ) (hq : IsQuasirandom Γ m)
    (R : Γ →* Module.End ℂ V) (S : V →ₗ[ℂ] V) (hS : S.IsSymmetric)
    (hpos : ∀ v, 0 ≤ RCLike.re (inner ℂ (S v) v))
    (hcomm : ∀ h v, S (R h v) = R h (S v))
    (hfix : ∀ v, (∀ h, R h v = v) → S v = 0)
    (htr : 0 ≤ RCLike.re (LinearMap.trace ℂ V S)) (v : V) :
    (m : ℝ) * RCLike.re (inner ℂ (S v) v) ≤ RCLike.re (LinearMap.trace ℂ V S) * ‖v‖ ^ 2 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : v = 0 := Subsingleton.elim _ _
    simp [this]
  set lam : ℝ := ⨆ x : {x : V // x ≠ 0}, RCLike.re (inner ℂ (S x) (x : V)) / ‖(x : V)‖ ^ 2
    with hlam
  have hev : Module.End.HasEigenvalue S (lam : ℂ) :=
    hS.hasEigenvalue_iSup_of_finiteDimensional
  -- Rayleigh bound
  have hray : ∀ x : V, RCLike.re (inner ℂ (S x) x) ≤ lam * ‖x‖ ^ 2 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have h1 := le_ciSup (rayleigh_bddAbove S) ⟨x, hx⟩
      have hx' : 0 < ‖x‖ ^ 2 := by
        have : 0 < ‖x‖ := norm_pos_iff.mpr hx
        positivity
      have := (div_le_iff₀ hx').mp h1
      exact this
  have hlam0 : 0 ≤ lam := by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have h1 := le_ciSup (rayleigh_bddAbove S) ⟨x, hx⟩
    refine le_trans ?_ h1
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    exact div_nonneg (hpos x) (by positivity)
  have hmlam : (m : ℝ) * lam ≤ RCLike.re (LinearMap.trace ℂ V S) := by
    rcases hlam0.eq_or_lt with h0 | hpos'
    · rw [← h0]; simpa using htr
    · -- dimension of the eigenspace is at least `m`
      have hdim : m ≤ finrank ℂ (Module.End.eigenspace S (lam : ℂ)) := by
        by_contra hlt
        replace hlt := not_le.mp hlt
        set E := Module.End.eigenspace S (lam : ℂ) with hE
        have hinv : ∀ h (w : V), w ∈ E → R h w ∈ E := by
          intro h w hw
          rw [hE, Module.End.mem_eigenspace_iff] at hw ⊢
          rw [hcomm, hw, map_smul]
        let b := Module.finBasis ℂ E
        let res : Γ →* Module.End ℂ E :=
          { toFun := fun h => (R h).restrict (fun w hw => hinv h w hw)
            map_one' := by ext w; simp
            map_mul' := by intro g h; ext w; simp }
        let φ : Γ →* Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ :=
          { toFun := fun h => LinearMap.toMatrix b b (res h)
            map_one' := by simp
            map_mul' := by intro g h; simp [← LinearMap.toMatrix_mul] }
        have h1 := hq _ hlt φ.toHomUnits
        obtain ⟨w, hw⟩ := hev.exists_hasEigenvector
        have hwm : w ∈ E :=
          Module.End.mem_eigenspace_iff.mpr (Module.End.HasEigenvector.apply_eq_smul hw)
        have hw0 : w ≠ 0 := hw.2
        have hfixw : ∀ h, R h w = w := by
          intro h
          have h2 : φ h = 1 := by
            have := congrArg (fun u : GL (Fin (finrank ℂ E)) ℂ =>
              ((u : (Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ)ˣ) :
              Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ)) (DFunLike.congr_fun h1 h)
            simpa using this
          have h3 : res h = 1 := by
            have := (LinearMap.toMatrix b b).injective (h2.trans (LinearMap.toMatrix_one b).symm)
            exact this
          have h4 := LinearMap.congr_fun h3 ⟨w, hwm⟩
          simpa [res] using congrArg Subtype.val h4
        have h5 := hfix w hfixw
        rw [Module.End.HasEigenvector.apply_eq_smul hw] at h5
        rcases smul_eq_zero.mp h5 with h6 | h6
        · have : lam = 0 := by exact_mod_cast h6
          linarith
        · exact hw0 h6
      have hn : finrank ℂ V = finrank ℂ V := rfl
      rw [hS.re_trace_eq_sum_eigenvalues hn]
      have hnn : ∀ i, 0 ≤ hS.eigenvalues hn i := by
        intro i
        obtain ⟨w, hw⟩ := (hS.hasEigenvalue_eigenvalues hn i).exists_hasEigenvector
        have := hpos w
        rw [Module.End.HasEigenvector.apply_eq_smul hw] at this
        have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (hw.2)
        simp only [inner_smul_left, inner_self_eq_norm_sq_to_K] at this
        have h3 : 0 ≤ hS.eigenvalues hn i * ‖w‖ ^ 2 := by
          have := this
          simpa [← Complex.ofReal_pow] using this
        exact nonneg_of_mul_nonneg_left h3 (by positivity)
      have hcard := hS.card_filter_eigenvalues_eq hn (lam : ℂ)
      calc (m : ℝ) * lam ≤ (finrank ℂ (Module.End.eigenspace S (lam : ℂ)) : ℝ) * lam := by
            gcongr
        _ = ∑ i ∈ Finset.univ.filter (fun i => (hS.eigenvalues hn i : ℂ) = lam),
              hS.eigenvalues hn i := by
            rw [← hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi => ?_
            simp at hi
            have : hS.eigenvalues hn i = lam := by exact_mod_cast hi
            simp [this]
        _ ≤ ∑ i, hS.eigenvalues hn i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => hnn i)
  calc (m : ℝ) * RCLike.re (inner ℂ (S v) v) ≤ m * (lam * ‖v‖ ^ 2) := by
        gcongr
        exact hray v
    _ = (m * lam) * ‖v‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

end NikolovSegal.KeyThm.Gowers
