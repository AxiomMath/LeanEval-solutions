module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Fam
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinAut

/-!
# Standard form with the similitude identity (node `om_lf_spinsim`)

`o_std_uniform_sim` is `o_std_uniform` with the extra conclusion that the standard Levi element
`stdLev 1 1 δ ν H` together with `σ` is a similitude of `Qf M₀` with multiplier `ν`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open NikolovSegal.Quasisimple.LargeField

variable {K : Type} [Field K] [Finite K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}

theorem o_std_uniform_sim (hm : 3 ≤ m) (M₀ : Matrix κ κ K) (f : OI m κ ≃ Fin d)
    (Qc : QuadraticForm K (Fin d → K))
    (hfQ : ∀ v : Fin d → K, Qc v = Qf M₀ (fun i => v (f i)))
    (E : OmG m M₀ ⧸ OSc m κ K M₀ ≃* matrixProjectiveDerived Qc)
    (hE : ∀ y : OmG m M₀, ∃ z : matrixDerived Qc,
      E (y : OmG m M₀ ⧸ OSc m κ K M₀) = matrixProjectiveProjection Qc z ∧
      (z.val : Matrix (Fin d) (Fin d) K) = Matrix.reindex f f (y.val : Matrix (OI m κ) (OI m κ) K))
    (S : Set (MulAut (matrixProjectiveDerived Qc)))
    (hS : ∀ γ ∈ S, ∃ s : similarityPairs Qc, ShapeOK (oSimMat f s.val) ∧
      γ = matrixProjectiveConjugationHom Qc s)
    (hAF : ∀ β : MulAut (matrixProjectiveDerived Qc), ∃ g, ∃ γ ∈ S, β = MulAut.conj g * γ)
    (α : MulAut (OmG m M₀ ⧸ OSc m κ K M₀)) :
    ∃ g : OmG m M₀ ⧸ OSc m κ K M₀,
      ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL κ K) (h : OHs M₀ (stdLev (m := m) 1 1 δ ν H) σ),
        (∀ w : OI m κ → K, Qf M₀ (((stdLev (m := m) 1 1 δ ν H : GL (OI m κ) K) :
          Matrix (OI m κ) (OI m κ) K) *ᵥ (fun i => σ (w i))) = (ν : K) * σ (Qf M₀ w)) ∧
        α = MulAut.conj g * omDesc M₀ h := by
  obtain ⟨g, γ, hγ, hα⟩ := obr_std_transport E S hAF α
  obtain ⟨s, hsh, hs⟩ := hS _ hγ
  have hOHs := oSim_OHs M₀ f Qc hfQ s
  have hγeq : γ = omDesc M₀ hOHs := obr_tr_injective E (hs.trans (oSim_desc M₀ f Qc hfQ E hE s).symm)
  obtain ⟨a, b, H, hℓ⟩ := levGL_of_shape hsh
  obtain ⟨μ, hμ⟩ := s.property
  have hab : ∀ j, b j = μ * (a j)⁻¹ := by
    intro j
    have h1 := levGL_ab M₀ a b H s.val.right μ (fun w => by
      have := oSim_form M₀ f Qc hfQ s.val μ hμ w
      rwa [hℓ] at this) j
    apply Units.ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    have : (a j : K) ≠ 0 := Units.ne_zero _
    field_simp
    linear_combination h1
  obtain ⟨a'', δ, hdec⟩ := levGL_decomp (by omega) a b H μ hab
  have hc : dSL m κ K a'' ∈ OmG m M₀ := dSL_mem_OmG M₀ hm a''
  have h0 : stdLev (m := m) 1 1 δ μ H = ((dSL m κ K a'')⁻¹) * oSimMat f s.val := by
    rw [hℓ, hdec]; group
  have hstd : OHs M₀ (stdLev (m := m) 1 1 δ μ H) s.val.right := by
    rw [h0]
    exact hOHs.cmul (inv_mem (OmG_le_OG M₀ hc))
  have hsim : ∀ w : OI m κ → K, Qf M₀ (((stdLev (m := m) 1 1 δ μ H : GL (OI m κ) K) :
      Matrix (OI m κ) (OI m κ) K) *ᵥ (fun i => s.val.right (w i))) = (μ : K) * s.val.right (Qf M₀ w) := by
    intro w
    rw [h0, Units.val_mul, ← Matrix.mulVec_mulVec]
    have hinv : (dSL m κ K a'')⁻¹ ∈ OG m M₀ := inv_mem (OmG_le_OG M₀ hc)
    rw [(mem_OG.1 hinv)]
    have := oSim_form M₀ f Qc hfQ s.val μ hμ w
    exact this
  refine ⟨g * ((⟨dSL m κ K a'', hc⟩ : OmG m M₀) : OmG m M₀ ⧸ OSc m κ K M₀), s.val.right, δ, μ, H,
    hstd, hsim, ?_⟩
  have hh' : OHs M₀ (((⟨dSL m κ K a'', hc⟩ : OmG m M₀) : GL (OI m κ) K) *
      stdLev (m := m) 1 1 δ μ H) s.val.right := by
    show OHs M₀ (dSL m κ K a'' * stdLev (m := m) 1 1 δ μ H) _
    rw [← hdec, ← hℓ]; exact hOHs
  rw [hα, hγeq, map_mul, mul_assoc, ← omDesc_cmul M₀ hstd ⟨dSL m κ K a'', hc⟩ hh']
  congr 1
  exact omDesc_congr M₀ (by show oSimMat f s.val = dSL m κ K a'' * _; rw [← hdec, ← hℓ]) _ _

open TauCeti CFSG.Adapters.RankTwoModelTransports CFSG.ClassicalInvolution.Upgrade
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ComponentClassification.CatalogueBOrthogonalPointReindexCovariance
open NikolovSegal.Quasisimple.LargeField.AutForm CFSG.LieType.Universal.Spin

theorem o_std_plus_sim (m : ℕ) (hm : 4 ≤ m) :
    ∀ α : MulAut (OmG m (obr_M₀plus K) ⧸ OSc m (Fin 2) K (obr_M₀plus K)),
    ∃ g : OmG m (obr_M₀plus K) ⧸ OSc m (Fin 2) K (obr_M₀plus K),
      ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL (Fin 2) K)
        (h : OHs (obr_M₀plus K) (stdLev (m := m) 1 1 δ ν H) σ),
        (∀ w : OI m (Fin 2) → K, Qf (obr_M₀plus K) (((stdLev (m := m) 1 1 δ ν H :
          GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K) *ᵥ (fun i => σ (w i))) =
            (ν : K) * σ (Qf (obr_M₀plus K) w)) ∧
        α = MulAut.conj g * omDesc (obr_M₀plus K) h := by
  intro α
  refine (o_std_uniform_sim (by omega) (obr_M₀plus K)
    ((obr_ePlus m).symm.trans (plusIndexEquiv (m + 1))) (coordinateQuadPlus (m + 1) K) ?_
    (oEPlus m K) (fun y => oEGen_mk _ _ _ _ _ _ y)
    (pOmegaPlusStd (m + 1) ⟨m + 1 - 1, by omega⟩ K) ?_ ?_) α
  · intro v
    rw [coordinateQuadPlus, reindexQuadraticForm_apply, coe_quadPlus, obr_h_plus m]
    simp
  · rintro γ ⟨s, hmono, rfl⟩
    exact ⟨s, shapeOK_plus _ _ ⟨m + 1 - 1, by omega⟩ (by simp) hmono, rfl⟩
  · intro β
    obtain ⟨γ, hγ, g, h⟩ := af_pOmegaPlus_std_form (m + 1) (by omega) K β
    exact ⟨g, γ, hγ, h⟩

theorem o_std_minus_sim (n : ℕ) (hn1 : 1 ≤ n) (hn : 4 ≤ n) (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    ∀ α : MulAut (OmG (n - 1) (obr_M₀minus b c) ⧸ OSc (n - 1) (Fin 2) K (obr_M₀minus b c)),
    ∃ g : OmG (n - 1) (obr_M₀minus b c) ⧸ OSc (n - 1) (Fin 2) K (obr_M₀minus b c),
      ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL (Fin 2) K)
        (h : OHs (obr_M₀minus b c) (stdLev (m := (n - 1)) 1 1 δ ν H) σ),
        (∀ w : OI (n - 1) (Fin 2) → K, Qf (obr_M₀minus b c) (((stdLev (m := (n - 1)) 1 1 δ ν H :
          GL (OI (n - 1) (Fin 2)) K) : Matrix (OI (n - 1) (Fin 2)) (OI (n - 1) (Fin 2)) K) *ᵥ
            (fun i => σ (w i))) = (ν : K) * σ (Qf (obr_M₀minus b c) w)) ∧
        α = MulAut.conj g * omDesc (obr_M₀minus b c) h := by
  intro α
  refine (o_std_uniform_sim (by omega) (obr_M₀minus b c)
    ((obr_eXYZ (n - 1) (Fin 2)).symm.trans (minusIndexEquiv n hn1))
    (coordinateQuadMinus n K hn1 b c) ?_ (oEMinus n hn1 K b c) (fun y => oEGen_mk _ _ _ _ _ _ y)
    (pOmegaMinusStd n hn1 K b c) ?_ ?_) α
  · intro v
    rw [coordinateQuadMinus, reindexQuadraticForm_apply, coe_quadMinus, obr_h_minus n b c]
    simp
  · rintro γ ⟨s, hmono, rfl⟩
    rw [minusHyp_eq] at hmono
    exact ⟨s, shapeOK_xyz _ _ hmono, rfl⟩
  · intro β
    obtain ⟨γ, hγ, g, h⟩ := af_pOmegaMinus_std_form n hn1 hn K b c hirr β
    exact ⟨g, γ, hγ, h⟩

end NikolovSegal.Quasisimple.LargeField.O

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.LieType.Steinberg CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed
  CFSG.LieType.Steinberg.CentralExt.SpinMinusClosed CFSG.LieType.Universal.Spin
open NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] [Finite K]

theorem spin_aut_std_plus_sim (m : ℕ) (hm : 4 ≤ m) (β : MulAut (spinGroup (quadPlus (m + 1) K))) :
    ∃ (g : StatedProj (StatedOmega (StatedQuadPlus (m + 1) K)))
      (σ : K ≃+* K) (δ ν : Kˣ) (H : GL (Fin 2) K)
      (h : OHs (obr_M₀plus K) (stdLev (m := m) 1 1 δ ν H) σ),
      (∀ w : OI m (Fin 2) → K, Qf (obr_M₀plus K) (((stdLev (m := m) 1 1 δ ν H :
          GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K) *ᵥ (fun i => σ (w i))) =
            (ν : K) * σ (Qf (obr_M₀plus K) w)) ∧
      ∀ x, spinToStatedProj (quadPlus (m + 1) K) (range_spinMatrix_quadPlus (by omega)) (β x) =
        (MulAut.conj g * obr_tr (obr_plusUnif m K).symm (omDesc (obr_M₀plus K) h))
          (spinToStatedProj (quadPlus (m + 1) K) (range_spinMatrix_quadPlus (by omega)) x) := by
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadPlus (K := K) (n := m + 1) (by omega)
  obtain ⟨g, α₀, ⟨σ, δ, ν, H, h, hs, rfl⟩, hx⟩ := spin_aut_std_gen _ hqs hqk (obr_plusUnif m K)
    {α₀ | ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL (Fin 2) K)
      (h : OHs (obr_M₀plus K) (stdLev (m := m) 1 1 δ ν H) σ),
      (∀ w : OI m (Fin 2) → K, Qf (obr_M₀plus K) (((stdLev (m := m) 1 1 δ ν H :
          GL (OI m (Fin 2)) K) : Matrix (OI m (Fin 2)) (OI m (Fin 2)) K) *ᵥ (fun i => σ (w i))) =
            (ν : K) * σ (Qf (obr_M₀plus K) w)) ∧
        α₀ = omDesc (obr_M₀plus K) h}
    (fun α => by
      obtain ⟨g, σ, δ, ν, H, h, hs, e⟩ := o_std_plus_sim m hm α
      exact ⟨g, _, ⟨σ, δ, ν, H, h, hs, rfl⟩, e⟩) β
  exact ⟨g, σ, δ, ν, H, h, hs, hx⟩

theorem spin_aut_std_minus_sim (n : ℕ) (hn : 4 ≤ n) (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (β : MulAut (spinGroup (quadMinus n K b c))) :
    ∃ (g : StatedProj (StatedOmega (StatedQuadMinus n K b c)))
      (σ : K ≃+* K) (δ ν : Kˣ) (H : GL (Fin 2) K)
      (h : OHs (obr_M₀minus b c) (stdLev (m := n - 1) 1 1 δ ν H) σ),
      (∀ w : OI (n - 1) (Fin 2) → K, Qf (obr_M₀minus b c) (((stdLev (m := n - 1) 1 1 δ ν H :
          GL (OI (n - 1) (Fin 2)) K) : Matrix (OI (n - 1) (Fin 2)) (OI (n - 1) (Fin 2)) K) *ᵥ
            (fun i => σ (w i))) = (ν : K) * σ (Qf (obr_M₀minus b c) w)) ∧
      ∀ x, spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr) (β x) =
        (MulAut.conj g * obr_tr (obr_minusUnif n K b c).symm (omDesc (obr_M₀minus b c) h))
          (spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr) x) := by
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadMinus (n := n) (K := K) hn hirr
  obtain ⟨g, α₀, ⟨σ, δ, ν, H, h, hs, rfl⟩, hx⟩ :=
    spin_aut_std_gen _ hqs hqk (obr_minusUnif n K b c)
    {α₀ | ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL (Fin 2) K)
      (h : OHs (obr_M₀minus b c) (stdLev (m := n - 1) 1 1 δ ν H) σ),
      (∀ w : OI (n - 1) (Fin 2) → K, Qf (obr_M₀minus b c) (((stdLev (m := n - 1) 1 1 δ ν H :
          GL (OI (n - 1) (Fin 2)) K) : Matrix (OI (n - 1) (Fin 2)) (OI (n - 1) (Fin 2)) K) *ᵥ
            (fun i => σ (w i))) = (ν : K) * σ (Qf (obr_M₀minus b c) w)) ∧
        α₀ = omDesc (obr_M₀minus b c) h}
    (fun α => by
      obtain ⟨g, σ, δ, ν, H, h, hs, e⟩ := o_std_minus_sim n (by omega) hn b c hirr α
      exact ⟨g, _, ⟨σ, δ, ν, H, h, hs, rfl⟩, e⟩) β
  exact ⟨g, σ, δ, ν, H, h, hs, hx⟩

end NikolovSegal.Quasisimple.LargeField.O
