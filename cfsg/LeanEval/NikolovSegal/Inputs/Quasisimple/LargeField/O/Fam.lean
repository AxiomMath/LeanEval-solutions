module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.FamShape

/-!
# The three families on the uniform model (node `om_lf_fam`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open TauCeti CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.Adapters.RankTwoModelTransports CFSG.ClassicalInvolution.Upgrade
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.RankThree.PartTwo.Census.Carrier CFSG.ClassicalModels
open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.LieType.Universal.Spin
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ComponentClassification.CatalogueBOrthogonalPointReindexCovariance
open NikolovSegal.Quasisimple.LargeField.AutForm

variable {K : Type} [Field K]

theorem obr_h_odd (n : ℕ) (v : OI n Unit → K) :
    Qf (obr_M₀odd K) v = StatedQuadOdd n K (fun i => v (obr_eXYZ n Unit i)) := by
  simp [Qf, StatedQuadOdd, obr_eXYZ, vx, vy, vz, obr_M₀odd, dotProduct, Matrix.mulVec, sq]

theorem oddHyp_eq (n : ℕ) : oddHyp n = xyzHyp n Unit := by
  funext x; rcases x with _ | _ | _ <;> rfl

theorem minusHyp_eq (n : ℕ) : minusHyp n = xyzHyp (n - 1) (Fin 2) := by
  funext x; rcases x with _ | _ | _ <;> rfl

/-- The carrier isomorphism (odd). -/
@[expose] noncomputable def oEOdd (n : ℕ) (K : Type) [Field K] :
    OmG n (obr_M₀odd K) ⧸ OSc n Unit K (obr_M₀odd K) ≃*
        matrixProjectiveDerived (coordinateQuadOdd n K) :=
  oEGen (obr_eXYZ n Unit) (obr_h_odd n) (obr_statedOmega_Qf (obr_M₀odd K)) (quadOdd n K)
    (coe_quadOdd n K) (oddIndexEquiv n)

theorem o_autCover_odd [Finite K] (n : ℕ) (hn : 3 ≤ n) (h2 : (2 : K) ≠ 0) {L : ℕ}
    (hcov : OCov n Unit K (obr_M₀odd K) (OmG n (obr_M₀odd K) : Set (GL (OI n Unit) K))
      (OmG n (obr_M₀odd K) : Set (GL (OI n Unit) K)) L) :
    AutCover (OmG n (obr_M₀odd K) ⧸ OSc n Unit K (obr_M₀odd K)) L := by
  refine o_autCover_proj _ hcov (o_std_uniform hn (obr_M₀odd K)
    ((obr_eXYZ n Unit).symm.trans (oddIndexEquiv n)) (coordinateQuadOdd n K) ?_ (oEOdd n K)
    (fun y => oEGen_mk _ _ _ _ _ _ y) (pOmegaOddStd n K) ?_ ?_)
  · intro v
    rw [coordinateQuadOdd, reindexQuadraticForm_apply, coe_quadOdd, obr_h_odd n]
    simp
  · rintro γ ⟨s, hmono, rfl⟩
    rw [oddHyp_eq] at hmono
    exact ⟨s, shapeOK_xyz _ _ hmono, rfl⟩
  · intro β
    obtain ⟨γ, hγ, g, h⟩ := af_pOmegaOdd_std_form n hn K h2 β
    exact ⟨g, γ, hγ, h⟩

theorem obr_h_plus (m : ℕ) (v : OI m (Fin 2) → K) :
    Qf (obr_M₀plus K) v = StatedQuadPlus (m + 1) K (fun i => v (obr_ePlus m i)) := by
  simp only [Qf, StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, vx, vy, vz, obr_M₀plus,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_castSucc]
  simp [obr_ePlus]

/-- The carrier isomorphism (plus). -/
@[expose] noncomputable def oEPlus (m : ℕ) (K : Type) [Field K] :
    OmG m (obr_M₀plus K) ⧸ OSc m (Fin 2) K (obr_M₀plus K) ≃*
      matrixProjectiveDerived (coordinateQuadPlus (m + 1) K) :=
  oEGen (obr_ePlus m) (obr_h_plus m) (obr_statedOmega_Qf (obr_M₀plus K)) (quadPlus (m + 1) K)
    (coe_quadPlus (m + 1) K) (plusIndexEquiv (m + 1))

theorem o_autCover_plus [Finite K] (m : ℕ) (hm : 4 ≤ m) {L : ℕ}
    (hcov : OCov m (Fin 2) K (obr_M₀plus K) (OmG m (obr_M₀plus K) : Set (GL (OI m (Fin 2)) K))
      (OmG m (obr_M₀plus K) : Set (GL (OI m (Fin 2)) K)) L) :
    AutCover (OmG m (obr_M₀plus K) ⧸ OSc m (Fin 2) K (obr_M₀plus K)) L := by
  refine o_autCover_proj _ hcov (o_std_uniform (by omega) (obr_M₀plus K)
    ((obr_ePlus m).symm.trans (plusIndexEquiv (m + 1))) (coordinateQuadPlus (m + 1) K) ?_
    (oEPlus m K) (fun y => oEGen_mk _ _ _ _ _ _ y)
    (pOmegaPlusStd (m + 1) ⟨m + 1 - 1, by omega⟩ K) ?_ ?_)
  · intro v
    rw [coordinateQuadPlus, reindexQuadraticForm_apply, coe_quadPlus, obr_h_plus m]
    simp
  · rintro γ ⟨s, hmono, rfl⟩
    exact ⟨s, shapeOK_plus _ _ ⟨m + 1 - 1, by omega⟩ (by simp) hmono, rfl⟩
  · intro β
    obtain ⟨γ, hγ, g, h⟩ := af_pOmegaPlus_std_form (m + 1) (by omega) K β
    exact ⟨g, γ, hγ, h⟩

theorem obr_h_minus (n : ℕ) (b c : K) (v : OI (n - 1) (Fin 2) → K) :
    Qf (obr_M₀minus b c) v = StatedQuadMinus n K b c (fun i => v (obr_eXYZ (n - 1) (Fin 2) i)) := by
  simp [Qf, StatedQuadMinus, CFSG.MatrixModel.minusQuadCore, obr_eXYZ, vx, vy, vz,
    obr_M₀minus, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- The carrier isomorphism (minus). -/
@[expose] noncomputable def oEMinus (n : ℕ) (hn : 1 ≤ n) (K : Type) [Field K] (b c : K) :
    OmG (n - 1) (obr_M₀minus b c) ⧸ OSc (n - 1) (Fin 2) K (obr_M₀minus b c) ≃*
      matrixProjectiveDerived (coordinateQuadMinus n K hn b c) :=
  oEGen (obr_eXYZ (n - 1) (Fin 2)) (obr_h_minus n b c) (obr_statedOmega_Qf (obr_M₀minus b c))
    (quadMinus n K b c) (coe_quadMinus n K b c) (minusIndexEquiv n hn)

theorem o_autCover_minus [Finite K] (n : ℕ) (hn1 : 1 ≤ n) (hn : 4 ≤ n) (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) {L : ℕ}
    (hcov : OCov (n - 1) (Fin 2) K (obr_M₀minus b c)
      (OmG (n - 1) (obr_M₀minus b c) : Set (GL (OI (n - 1) (Fin 2)) K))
      (OmG (n - 1) (obr_M₀minus b c) : Set (GL (OI (n - 1) (Fin 2)) K)) L) :
    AutCover (OmG (n - 1) (obr_M₀minus b c) ⧸ OSc (n - 1) (Fin 2) K (obr_M₀minus b c)) L := by
  refine o_autCover_proj _ hcov (o_std_uniform (by omega) (obr_M₀minus b c)
    ((obr_eXYZ (n - 1) (Fin 2)).symm.trans (minusIndexEquiv n hn1))
    (coordinateQuadMinus n K hn1 b c) ?_ (oEMinus n hn1 K b c) (fun y => oEGen_mk _ _ _ _ _ _ y)
    (pOmegaMinusStd n hn1 K b c) ?_ ?_)
  · intro v
    rw [coordinateQuadMinus, reindexQuadraticForm_apply, coe_quadMinus, obr_h_minus n b c]
    simp
  · rintro γ ⟨s, hmono, rfl⟩
    rw [minusHyp_eq] at hmono
    exact ⟨s, shapeOK_xyz _ _ hmono, rfl⟩
  · intro β
    obtain ⟨γ, hγ, g, h⟩ := af_pOmegaMinus_std_form n hn1 hn K b c hirr β
    exact ⟨g, γ, hγ, h⟩

theorem o_std_odd [Finite K] (n : ℕ) (hn : 3 ≤ n) (h2 : (2 : K) ≠ 0) :
    ∀ α : MulAut (OmG n (obr_M₀odd K) ⧸ OSc n Unit K (obr_M₀odd K)),
    ∃ g : OmG n (obr_M₀odd K) ⧸ OSc n Unit K (obr_M₀odd K),
      ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL Unit K) (h : OHs (obr_M₀odd K) (stdLev (m :=
          n) 1 1 δ ν H) σ),
        α = MulAut.conj g * omDesc (obr_M₀odd K) h := by
  intro α
  refine (o_std_uniform hn (obr_M₀odd K)
    ((obr_eXYZ n Unit).symm.trans (oddIndexEquiv n)) (coordinateQuadOdd n K) ?_ (oEOdd n K)
    (fun y => oEGen_mk _ _ _ _ _ _ y) (pOmegaOddStd n K) ?_ ?_) α
  · intro v
    rw [coordinateQuadOdd, reindexQuadraticForm_apply, coe_quadOdd, obr_h_odd n]
    simp
  · rintro γ ⟨s, hmono, rfl⟩
    rw [oddHyp_eq] at hmono
    exact ⟨s, shapeOK_xyz _ _ hmono, rfl⟩
  · intro β
    obtain ⟨γ, hγ, g, h⟩ := af_pOmegaOdd_std_form n hn K h2 β
    exact ⟨g, γ, hγ, h⟩

theorem o_std_plus [Finite K] (m : ℕ) (hm : 4 ≤ m) :
    ∀ α : MulAut (OmG m (obr_M₀plus K) ⧸ OSc m (Fin 2) K (obr_M₀plus K)),
    ∃ g : OmG m (obr_M₀plus K) ⧸ OSc m (Fin 2) K (obr_M₀plus K),
      ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL (Fin 2) K) (h : OHs (obr_M₀plus K) (stdLev (m :=
          m) 1 1 δ ν H) σ),
        α = MulAut.conj g * omDesc (obr_M₀plus K) h := by
  intro α
  refine (o_std_uniform (by omega) (obr_M₀plus K)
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

theorem o_std_minus [Finite K] (n : ℕ) (hn1 : 1 ≤ n) (hn : 4 ≤ n) (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    ∀ α : MulAut (OmG (n - 1) (obr_M₀minus b c) ⧸ OSc (n - 1) (Fin 2) K (obr_M₀minus b c)),
    ∃ g : OmG (n - 1) (obr_M₀minus b c) ⧸ OSc (n - 1) (Fin 2) K (obr_M₀minus b c),
      ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL (Fin 2) K) (h : OHs (obr_M₀minus b c) (stdLev (m := (n -
          1)) 1 1 δ ν H) σ),
        α = MulAut.conj g * omDesc (obr_M₀minus b c) h := by
  intro α
  refine (o_std_uniform (by omega) (obr_M₀minus b c)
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
