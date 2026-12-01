module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Lattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteIndexDomainIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.SubgroupCompactGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.K0Orbit
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.UnfoldMT
public import LeanEval.DirichletWeyl.WeylBoundDraft.Gamma0Index
public import LeanEval.DirichletWeyl.WeylBoundDraft.Gamma0CovolumeIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.GjIntegrable
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckePointwise
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.AvgQuot
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.UnitAvg

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ X5: unfolding the Γ₀(N)-orbits (BLUEPRINT-POS-R7.md §3.2)

Puts X2 (lattice form of `Ξ`), X3 (`plusEnd_conj`) and X4 (`conj_mem_iff`, `conj_ramanujan`) together: both the
single-coset coefficient `coef_{s₀}` and `Ξ(projectU θ*F)` unfold to geodesic integrals `J_v` with the *same* constant
`c(v)` (the `cov⁻¹ · cov · √v e^{−2πv}` of R7 §3.2), the latter against the translate combination of §3.4.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open HyperbolicQuotient UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open TernaryThetaPrincipalDomain (domain coveringDegree)
open scoped Classical

variable {q : ℕ} [NeZero q]

/-! ### Auxiliary definitions -/

theorem cfun_pos (b : Bool) {v : ℝ} (hv : 0 < v) : 0 < cfun b v := by
  cases b <;> simp only [cfun] <;> positivity

/-- The `imageU`-projected kernel `Θ^U_v` of `xi_lattice`. -/
def thetaU (q : ℕ) [NeZero q] (b : Bool) (v : ℝ) (z : ℍ) : ℂ :=
  (Fintype.card (imageU (q * q)) : ℂ)⁻¹ * ∑ h : imageU (q * q),
    ∑ n ∈ (4 * (q * q)).divisors, (((n : ℝ) ^ (xiExp b) : ℝ) : ℂ) *
      ∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * (q * q : ℕ)))) *
        kernelCoeff (q * q) b (h.val (firstFamily (q * q) n j)) (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z

/-- The common level `Γ₀(4N²)` below every `Γ₀(Nnd)`, `nd ∣ 4N`, used as the unfolding group. -/
abbrev bigK (q : ℕ) : Subgroup EffectiveModular := effectiveGamma0 (q * q * (4 * (q * q)))

/-! ### Leaves -/

theorem gamma0_mono_eff {N m : ℕ} (h : N ∣ m) : effectiveGamma0 m ≤ effectiveGamma0 N := by
  apply Subgroup.map_mono
  intro A hA
  rw [CongruenceSubgroup.Gamma0_mem] at hA ⊢
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((Int.natCast_dvd_natCast.mpr h).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hA))

theorem bigK_le (q : ℕ) [NeZero q] : bigK q ≤ effectiveGamma0 (q * q) :=
  gamma0_mono_eff ⟨4 * (q * q), rfl⟩

/-- The orbit sum is invariant under `Γ₀(m)`. -/
theorem orbitSum_smul (m : ℕ) (b : Bool) (v t : ℝ) (k : effectiveGamma0 m) (w : ℍ) :
    orbitSum m b v t (k • w) = orbitSum m b v t w := by
  unfold orbitSum
  simp only [smul_smul]
  exact (Equiv.mulRight k).tsum_eq (fun γ : effectiveGamma0 m => gj b v t (γ • w))

/-- **Leaf A1 (thetaR_smul_bigK).**  `Θ^R_v` is `K`-invariant, `K = Γ₀(N·4N)`: every orbit sum is `Γ₀(Nnd)`-invariant
(reindex the `tsum` over `effectiveGamma0 (Nnd)` by `γ ↦ γ k`), and `K ≤ Γ₀(Nnd)` since `nd ∣ 4N`. -/
theorem thetaR_smul_bigK (b : Bool) (v : ℝ) (k : bigK q) (z : ℍ) :
    thetaR q b v (k • z) = thetaR q b v z := by
  unfold thetaR
  congr 1
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun u _ => ?_
  congr 1
  have hdvd : q * q * n * d ∣ q * q * (4 * (q * q)) := by
    obtain ⟨hn', -⟩ := Nat.mem_divisors.mp hn
    obtain ⟨hd', -⟩ := Nat.mem_divisors.mp hd
    rw [mul_assoc]
    exact mul_dvd_mul_left _ (Nat.mul_dvd_of_dvd_div hn' hd')
  exact orbitSum_smul _ b v _ (⟨k.1, gamma0_mono_eff hdvd k.2⟩ : effectiveGamma0 _) z

theorem thetaU_eq_sum_thetaPhi (b : Bool) (v : ℝ) (z : ℍ) :
    thetaU q b v z = (Fintype.card (imageU (q * q)) : ℂ)⁻¹ * ∑ h : imageU (q * q), thetaPhi q b v z h.val :=
  rfl

/-- **Leaf S1 (kernelCoeff_act).**  Covariance of the lattice coefficient under the source action of `Γ₀(N)`:
`kernelCoeff_{g·s}(g z) = kernelCoeff_s(z)`.  (`act g` conjugates the lattice vector `V ↦ g V g⁻¹`,
`TernaryThetaAffineSourceCovariance.physical_point_action`, which preserves `Q`, and `δ_{gz}(gVg⁻¹) = δ_z(V)`;
the `tsum` over `ℤ³` is reindexed by `TernaryThetaAffineSourceCovariance.reindex g s`.) -/
theorem kernelCoeff_act (N : ℕ) [NeZero N] (b : Bool) (g : CongruenceSubgroup.Gamma0 N)
    (s : Residues (width N) (period N)) (μ v : ℝ) (z : ℍ) :
    kernelCoeff N b (TernaryThetaAffineSourceAction.act g s) μ v (g.val • z) = kernelCoeff N b s μ v z := by
  have hpt : ∀ w, cosetPt N (TernaryThetaAffineSourceAction.act g s) (TernaryThetaAffineSourceCovariance.reindex g s w) =
      TernaryTraceZero.conjugate (TernaryThetaInvariant.realMatrix g.val) (cosetPt N s w) := by
    intro w
    rw [← dilate_point, ← dilate_point]
    exact TernaryThetaAffineSourceCovariance.physical_point_action g s w
  have hq : ∀ w, quadForm (cosetPt N (TernaryThetaAffineSourceAction.act g s)
      (TernaryThetaAffineSourceCovariance.reindex g s w)) = quadForm (cosetPt N s w) := by
    intro w
    rw [hpt]
    exact TernaryTraceZero.quadratic_conjugate _ _
  have hd : ∀ w, delta (g.val • z) (cosetPt N (TernaryThetaAffineSourceAction.act g s)
      (TernaryThetaAffineSourceCovariance.reindex g s w)) = delta z (cosetPt N s w) := by
    intro w
    rw [hpt]
    have h := TernaryThetaOddSchwartz.negative_invariant (TernaryThetaInvariant.realMatrix g.val) z (cosetPt N s w)
    rw [TernaryThetaInvariant.realMatrix_smul, negative_eq_neg_delta, negative_eq_neg_delta] at h
    linarith
  cases b
  · simp only [kernelCoeff]
    congr 1
    refine Eq.trans ((TernaryThetaAffineSourceCovariance.reindex g s).tsum_eq _).symm (tsum_congr fun w => ?_)
    simp only [hq, hd]
  · simp only [kernelCoeff]
    congr 1
    refine Eq.trans ((TernaryThetaAffineSourceCovariance.reindex g s).tsum_eq _).symm (tsum_congr fun w => ?_)
    simp only [hq, hd]

theorem thetaPhi_rep (b : Bool) (v : ℝ) (g : CongruenceSubgroup.Gamma0 (q * q))
    (σ : Equiv.Perm (Residues (width (q * q)) (period (q * q)))) (z : ℍ) :
    thetaPhi q b v (g.val • z) (TernaryThetaAffineSourceAction.representation (q * q) g * σ) =
      thetaPhi q b v z σ := by
  unfold thetaPhi
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact kernelCoeff_act (q * q) b g _ _ _ z

/-- Core computation for `unitAct_conj_rep`: if `g'` agrees with the conjugated matrix modulo `8N²` (with lower-left
quotients `y' = B y`, `ÃB ≡ 1`), then the conjugated permutation is `representation g'`. -/
theorem unitAct_conj_rep_aux (N : ℕ) [NeZero N] (a : (ZMod (period N))ˣ) (g g' : CongruenceSubgroup.Gamma0 N)
    (Ã B : ℤ) (hAB : ((Ã * B : ℤ) : ZMod (2 * (width N) ^ 2)) = 1)
    (ha : (a : ZMod (period N)) = (Ã : ZMod (period N)))
    (ha' : ((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) = (B : ZMod (period N)))
    (h00 : ((g'.val 0 0 : ℤ) : ZMod (2 * (width N) ^ 2)) = g.val 0 0)
    (h01 : ((g'.val 0 1 : ℤ) : ZMod (2 * (width N) ^ 2)) = Ã * g.val 0 1)
    (h11 : ((g'.val 1 1 : ℤ) : ZMod (2 * (width N) ^ 2)) = g.val 1 1)
    (hy : ((TernaryThetaAffineSourceLattice.lower g' : ℤ) : ZMod (2 * (width N) ^ 2)) =
      B * TernaryThetaAffineSourceLattice.lower g) :
    unitAct N a * TernaryThetaAffineSourceAction.representation N g * (unitAct N a)⁻¹ =
      TernaryThetaAffineSourceAction.representation N g' := by
  set M := 2 * (width N) ^ 2 with hM
  have hdvd : period N ∣ 2 * (width N) ^ 2 := ⟨2 * N, by simp only [period, width]; ring⟩
  set ψ := ZMod.castHom hdvd (ZMod (period N)) with hψ
  have hcast : ∀ n : ℤ, ψ (n : ZMod (2 * (width N) ^ 2)) = (n : ZMod (period N)) := fun n => map_intCast ψ n
  have hAB' : ((Ã : ZMod (period N)) * (B : ZMod (period N))) = 1 := by
    have := congrArg ψ hAB
    rw [hcast] at this
    simpa using this
  ext r : 1
  obtain ⟨v, rfl⟩ := TernaryThetaRectangularDiscriminant.residue_surjective _ _ r
  have hlow := TernaryThetaAffineSourceLattice.lower_mul g
  have hlow' := TernaryThetaAffineSourceLattice.lower_mul g'
  have key : (unitAct N a)⁻¹ (TernaryThetaRectangularDiscriminant.residue (width N) (period N) v) =
      TernaryThetaRectangularDiscriminant.residue (width N) (period N) ![v 0, B * v 1, Ã * v 2] := by
    show (_, ((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * _, (a : ZMod (period N)) * _) = _
    simp [TernaryThetaRectangularDiscriminant.residue, ha, ha']
  have hAB2 : (Ã : ZMod M) * (B : ZMod M) = 1 := by exact_mod_cast hAB
  have lift : ∀ x y : ℤ, ((x : ZMod M) = (y : ZMod M)) → ((x : ZMod (period N)) = (y : ZMod (period N))) := by
    intro x y h
    have := congrArg ψ h
    rwa [hcast, hcast] at this
  have e0 : ((TernaryThetaAffineSourceDual.action g ![v 0, B * v 1, Ã * v 2] 0 : ℤ) : ZMod M) =
      ((TernaryThetaAffineSourceDual.action g' v 0 : ℤ) : ZMod M) := by
    simp only [TernaryThetaAffineSourceDual.action, ← hlow, ← hlow']
    simp
    simp only [h00, h01, h11, hy]
    linear_combination (-((g.val 0 1 : ZMod M) * N * (TernaryThetaAffineSourceLattice.lower g : ZMod M) * v 0)) * hAB2
  have e1 : ((Ã * TernaryThetaAffineSourceDual.action g ![v 0, B * v 1, Ã * v 2] 1 : ℤ) : ZMod M) =
      ((TernaryThetaAffineSourceDual.action g' v 1 : ℤ) : ZMod M) := by
    simp only [TernaryThetaAffineSourceDual.action, ← hlow, ← hlow']
    simp
    simp only [h00, h01, h11, hy]
    linear_combination ((g.val 0 0 : ZMod M) ^ 2 * v 1) * hAB2
  have e2 : ((B * TernaryThetaAffineSourceDual.action g ![v 0, B * v 1, Ã * v 2] 2 : ℤ) : ZMod M) =
      ((TernaryThetaAffineSourceDual.action g' v 2 : ℤ) : ZMod M) := by
    simp only [TernaryThetaAffineSourceDual.action, ← hlow, ← hlow']
    simp
    simp only [h00, h01, h11, hy]
    linear_combination ((g.val 1 1 : ZMod M) ^ 2 * v 2) * hAB2
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, key]
  show unitAct N a (TernaryThetaAffineSourceAction.act g _) = TernaryThetaAffineSourceAction.act g' _
  rw [TernaryThetaAffineSourceAction.act_residue, TernaryThetaAffineSourceAction.act_residue]
  refine Prod.ext e0 (Prod.ext ?_ ?_)
  · show (a : ZMod (period N)) * _ = _
    rw [ha]
    have := lift _ _ e1
    push_cast at this
    exact this
  · show ((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * _ = _
    rw [ha']
    have := lift _ _ e2
    push_cast at this
    exact this

/-- **Leaf S2 (unitAct_conj_rep).**  The unit scalings normalise the image of `Γ₀(N)` in `Sym(Residues)`: conjugation by
`diag(a,1)` sends `γ = (α β; Ny δ) ∈ Γ₀(N)` to `(α aβ; Nya⁻¹ δ)`, which agrees modulo the level (`8N²`, say) with some
`γ' ∈ Γ₀(N)` (lift an element of `SL₂(ℤ/M)` to `SL₂(ℤ)`; `act g` depends only on `g` mod `M`). -/
theorem unitAct_conj_rep (N : ℕ) [NeZero N] (a : (ZMod (period N))ˣ) (g : CongruenceSubgroup.Gamma0 N) :
    ∃ g' : CongruenceSubgroup.Gamma0 N, unitAct N a * TernaryThetaAffineSourceAction.representation N g *
      (unitAct N a)⁻¹ = TernaryThetaAffineSourceAction.representation N g' := by
  set M := 2 * (width N) ^ 2 with hM
  set K := M * N with hK
  have hMK : M ∣ K := dvd_mul_right _ _
  have hNK : N ∣ K := dvd_mul_left _ _
  have hPK : period N ∣ K := ⟨2 * N * N, by simp only [hK, hM, period, width]; ring⟩
  haveI : NeZero K := ⟨mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (NeZero.ne (width N)))) (NeZero.ne N)⟩
  obtain ⟨A, hA⟩ := ZMod.unitsMap_surjective hPK a
  set φM := ZMod.castHom hMK (ZMod M)
  set φN := ZMod.castHom hNK (ZMod N)
  set φP := ZMod.castHom hPK (ZMod (period N))
  set Ã : ℤ := ((A : ZMod K).val : ℤ) with hÃ
  set B : ℤ := (((A⁻¹ : (ZMod K)ˣ) : ZMod K).val : ℤ) with hB
  have hÃK : ((Ã : ℤ) : ZMod K) = (A : ZMod K) := by simp [hÃ]
  have hBK : ((B : ℤ) : ZMod K) = ((A⁻¹ : (ZMod K)ˣ) : ZMod K) := by simp [hB]
  have hAA : (A : ZMod K) * ((A⁻¹ : (ZMod K)ˣ) : ZMod K) = 1 := by simp
  -- the conjugated matrix over `ZMod K`
  set γ : ℤ := g.val 1 0 with hγ
  have hdet : g.val.val.det = 1 := g.val.property
  rw [Matrix.det_fin_two] at hdet
  let m : Matrix (Fin 2) (Fin 2) (ZMod K) := !![(g.val 0 0 : ZMod K), (A : ZMod K) * g.val 0 1;
    ((A⁻¹ : (ZMod K)ˣ) : ZMod K) * g.val 1 0, (g.val 1 1 : ZMod K)]
  have hm : m.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [m, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.head_cons, Matrix.head_fin_const]
    have := congrArg (fun x : ℤ => (x : ZMod K)) hdet
    push_cast at this
    linear_combination this - (g.val 0 1 : ZMod K) * (g.val 1 0 : ZMod K) * hAA
  obtain ⟨g0, hg0⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := K) ⟨m, hm⟩
  have hent : ∀ i j, ((g0 i j : ℤ) : ZMod K) = m i j := by
    intro i j
    have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) (ZMod K) => (x : Matrix (Fin 2) (Fin 2) (ZMod K)) i j) hg0
    simpa using this
  have h00K := hent 0 0
  have h01K := hent 0 1
  have h10K := hent 1 0
  have h11K := hent 1 1
  simp only [m, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.head_cons, Matrix.head_fin_const] at h00K h01K h10K h11K
  have hγN : ((γ : ℤ) : ZMod N) = 0 := g.property
  have hmem : g0 ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem]
    have := congrArg φN h10K
    rw [map_intCast, map_mul] at this
    rw [this]
    have h2 : φN (g.val 1 0 : ZMod K) = 0 := by rw [map_intCast]; exact hγN
    rw [h2, mul_zero]
  refine ⟨⟨g0, hmem⟩, unitAct_conj_rep_aux N a g ⟨g0, hmem⟩ Ã B ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have := congrArg φM (show ((Ã * B : ℤ) : ZMod K) = 1 by push_cast; rw [hÃK, hBK, hAA])
    simpa using this
  · rw [← hA, ZMod.unitsMap_val]
    have := congrArg φP hÃK
    simpa [φP] using this.symm
  · have := congrArg φP hBK
    rw [← hA, ← (ZMod.unitsMap hPK).map_inv, ZMod.unitsMap_val]
    simpa [φP] using this.symm
  · have := congrArg φM h00K
    simpa using this
  · have := congrArg φM h01K
    have e := congrArg φM hÃK
    rw [map_intCast] at e
    simp only [map_mul, map_intCast] at this
    rw [e]
    exact this
  · have := congrArg φM h11K
    simpa using this
  · have hl := TernaryThetaAffineSourceLattice.lower_mul g
    have hl' := TernaryThetaAffineSourceLattice.lower_mul (⟨g0, hmem⟩ : CongruenceSubgroup.Gamma0 N)
    have h1 : (((N : ℤ) * TernaryThetaAffineSourceLattice.lower (⟨g0, hmem⟩ : CongruenceSubgroup.Gamma0 N) : ℤ) : ZMod K) =
        (((N : ℤ) * (B * TernaryThetaAffineSourceLattice.lower g) : ℤ) : ZMod K) := by
      rw [hl']
      show ((g0 1 0 : ℤ) : ZMod K) = _
      rw [h10K]
      push_cast
      rw [hBK, ← hl]
      push_cast
      ring
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1.symm
    rw [← mul_sub] at h2
    have h3 : (M : ℤ) ∣ (B * TernaryThetaAffineSourceLattice.lower g -
        TernaryThetaAffineSourceLattice.lower (⟨g0, hmem⟩ : CongruenceSubgroup.Gamma0 N)) := by
      have : ((M * N : ℕ) : ℤ) ∣ (N : ℤ) * (B * TernaryThetaAffineSourceLattice.lower g -
        TernaryThetaAffineSourceLattice.lower (⟨g0, hmem⟩ : CongruenceSubgroup.Gamma0 N)) := by
        have h2' := dvd_neg.mpr h2
        rw [← mul_neg, neg_sub] at h2'
        exact h2'
      rw [Nat.cast_mul, mul_comm (M : ℤ)] at this
      exact (mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne N : (N : ℤ) ≠ 0)).mp this
    have h4 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr h3
    push_cast at h4
    exact h4

theorem imageU_decomp (N : ℕ) [NeZero N] (σ : Equiv.Perm (Residues (width N) (period N)))
    (hσ : σ ∈ imageU N) :
    ∃ x ∈ (TernaryThetaAffineSourceAction.representation N).range, ∃ y ∈ (unitHom N).range, σ = x * y := by
  have hconj : ∀ (a : (ZMod (period N))ˣ) (x : Equiv.Perm (Residues (width N) (period N))),
      x ∈ (TernaryThetaAffineSourceAction.representation N).range →
      unitHom N a * x * (unitHom N a)⁻¹ ∈ (TernaryThetaAffineSourceAction.representation N).range := by
    rintro a x ⟨g, rfl⟩
    obtain ⟨g', hg'⟩ := unitAct_conj_rep N a g
    exact ⟨g', hg'.symm⟩
  unfold imageU at hσ
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨g, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨_, ⟨g, rfl⟩, 1, one_mem _, (mul_one _).symm⟩
    · exact ⟨1, one_mem _, _, ⟨a, rfl⟩, (one_mul _).symm⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, (mul_one _).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x1, hx1, y1, hy1, rfl⟩ := hx
    obtain ⟨x2, hx2, y2, hy2, rfl⟩ := hy
    obtain ⟨a, rfl⟩ := hy1
    exact ⟨x1 * (unitHom N a * x2 * (unitHom N a)⁻¹), mul_mem hx1 (hconj a x2 hx2), unitHom N a * y2,
      mul_mem (MonoidHom.mem_range.mpr ⟨a, rfl⟩) hy2, by group⟩
  | inv x _ hx =>
    obtain ⟨x1, hx1, y1, hy1, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := hy1
    have h := hconj a⁻¹ x1⁻¹ (inv_mem hx1)
    rw [map_inv, inv_inv] at h
    exact ⟨_, h, (unitHom N a)⁻¹, inv_mem (MonoidHom.mem_range.mpr ⟨a, rfl⟩), by group⟩

/-- **Leaf A2 (thetaU_eq_avg).**  The pointwise averaging identity (R7 §2–3, steps (a)–(d)): `Θ^U` is the average over
`Γ₀(N)/K` of the translates of the orbit-decomposed kernel `Θ^R`:
`Θ^U(z) = [Γ₀(N):K]⁻¹ Σ_{i ∈ Γ₀(N)/K} Θ^R((out i)⁻¹ z)` (`thetaR_smul_bigK` makes the summand depend on the coset only).
Proof: (a) lattice rescale `V = W/n` (kernelCoeff at height `n²v`, frequency `1/n²` ↦ `Σ_{W ∈ 𝒮_n}` with equal Gaussians; the
`n`-powers cancel `xiExp`); (b) the unit average gives `ramanujanAvg(W_B/2)`; (c) X3 `plusEnd_conj` and X4
`conj_mem_iff`/`conj_ramanujan` give the orbit decomposition `W = γ Y_{u/d} γ⁻¹`, `γ ∈ Γ₀(Nnd)`, stabiliser `±1`;
(d) the image of `Γ₀(N)` in `imageU` acts through `δ_z(γVγ⁻¹) = δ_{γ⁻¹z}(V)`, i.e. `kernelCoeff_{h s}(z) = kernelCoeff_s(γ z)`. -/
theorem thetaU_eq_avg (b : Bool) (v : ℝ) (hv : 0 < v) (z : ℍ) :
    thetaU q b v z = (((bigK q).relIndex (effectiveGamma0 (q * q)) : ℕ) : ℂ)⁻¹ *
      ∑' i : (effectiveGamma0 (q * q)) ⧸ (bigK q).subgroupOf (effectiveGamma0 (q * q)),
        thetaR q b v ((Quotient.out i : effectiveGamma0 (q * q))⁻¹ • z) := by
  set N := q * q with hN
  set A := (TernaryThetaAffineSourceAction.representation N).range with hA
  set B := (unitHom N).range with hB
  have hAG : A ≤ imageU N := by
    rintro _ ⟨g, rfl⟩
    exact Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
  have hBG : B ≤ imageU N := by
    rintro _ ⟨a, rfl⟩
    exact Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)
  have h1 := avg_decomp (imageU N) A B hAG hBG (fun h hh => imageU_decomp N h hh)
    (fun σ => thetaPhi q b v z σ)
  have h2 : ∀ x : Equiv.Perm (Residues (width N) (period N)),
      (Nat.card B : ℂ)⁻¹ * ∑' y : B, thetaPhi q b v z (x * y.1) =
        (Fintype.card (ZMod (period N))ˣ : ℂ)⁻¹ * ∑ a : (ZMod (period N))ˣ, thetaPhi q b v z (x * unitHom N a) := by
    intro x
    have := avg_hom_range (unitHom N) (fun y => thetaPhi q b v z (x * y))
    rw [tsum_fintype, Nat.card_eq_fintype_card] at this
    exact this.symm
  simp_rw [h2] at h1
  have h3 := avg_range_eq_avg_quot (TernaryThetaAffineSourceAction.representation N)
    (HyperbolicQuotient.gamma0Projection N) (HyperbolicQuotient.gamma0Projection_surjective N)
    ((bigK q).subgroupOf (effectiveGamma0 N))
    (fun x => (Fintype.card (ZMod (period N))ˣ : ℂ)⁻¹ *
      ∑ a : (ZMod (period N))ˣ, thetaPhi q b v z (x * unitHom N a))
    (fun w => thetaR q b v ((w : effectiveGamma0 N)⁻¹ • z))
    (by
      intro g
      have : ∀ a : (ZMod (period N))ˣ, thetaPhi q b v z
          (TernaryThetaAffineSourceAction.representation N g * unitHom N a) =
          thetaPhi q b v (g.val⁻¹ • z) (unitHom N a) := by
        intro a
        rw [← thetaPhi_rep b v g (unitHom N a) (g.val⁻¹ • z), smul_inv_smul]
      simp only [this]
      rw [thetaPhi_unit_avg b v hv]
      rfl)
    (by
      intro w k hk
      have hk' : (k : EffectiveModular) ∈ bigK q := Subgroup.mem_subgroupOf.mp hk
      show thetaR q b v ((w * k)⁻¹ • z) = thetaR q b v (w⁻¹ • z)
      have e : ((w * k)⁻¹ • z : ℍ) = ((k : EffectiveModular)⁻¹ : EffectiveModular) • (w⁻¹ • z : ℍ) := by
        simp only [mul_inv_rev, mul_smul]
        rfl
      rw [e]
      exact thetaR_smul_bigK b v ⟨(k : EffectiveModular)⁻¹, inv_mem hk'⟩ _)
  rw [thetaU_eq_sum_thetaPhi]
  have e : (Fintype.card (imageU N) : ℂ)⁻¹ * ∑ h : imageU N, thetaPhi q b v z h.val =
      (Nat.card (imageU N) : ℂ)⁻¹ * ∑' h : imageU N, thetaPhi q b v z h.val := by
    rw [Nat.card_eq_fintype_card, tsum_fintype]
  rw [e, h1]
  exact h3

/-- **Leaf A3 (thetaU_smul).**  `Θ^U_v` is `Γ₀(N)`-invariant (covariance of `kernelCoeff` under `Γ₀(N)`, whose image
in `Sym(Residues)` normalises `imageU`; or directly from `thetaU_eq_avg`). -/
theorem thetaU_smul (b : Bool) (v : ℝ) (hv : 0 < v) (g : effectiveGamma0 (q * q)) (z : ℍ) :
    thetaU q b v (g • z) = thetaU q b v z := by
  rw [thetaU_eq_avg b v hv z, thetaU_eq_avg b v hv (g • z)]
  congr 1
  let F : (effectiveGamma0 (q * q)) ⧸ (bigK q).subgroupOf (effectiveGamma0 (q * q)) → ℂ :=
    fun i => thetaR q b v ((Quotient.out i : effectiveGamma0 (q * q))⁻¹ • z)
  have key : ∀ i : (effectiveGamma0 (q * q)) ⧸ (bigK q).subgroupOf (effectiveGamma0 (q * q)),
      thetaR q b v ((Quotient.out i : effectiveGamma0 (q * q))⁻¹ • g • z) = F (g⁻¹ • i) := by
    intro i
    have hi := Quotient.out_eq' i
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((bigK q).subgroupOf (effectiveGamma0 (q * q)))
      (g⁻¹ * (Quotient.out i : effectiveGamma0 (q * q)))
    have e1 : g⁻¹ • i = (QuotientGroup.mk (g⁻¹ * (Quotient.out i : effectiveGamma0 (q * q))) :
        (effectiveGamma0 (q * q)) ⧸ (bigK q).subgroupOf (effectiveGamma0 (q * q))) := by
      conv_lhs => rw [← hi]
      rfl
    have e2 : (Quotient.out (g⁻¹ • i) : effectiveGamma0 (q * q)) =
        g⁻¹ * (Quotient.out i : effectiveGamma0 (q * q)) * h := by
      rw [e1]; exact hh
    show _ = thetaR q b v ((Quotient.out (g⁻¹ • i) : effectiveGamma0 (q * q))⁻¹ • z)
    rw [e2]
    have : ((g⁻¹ * (Quotient.out i : effectiveGamma0 (q * q)) * (h : effectiveGamma0 (q * q)))⁻¹ :
        effectiveGamma0 (q * q)) • z =
        (((h : effectiveGamma0 (q * q))⁻¹ : effectiveGamma0 (q * q)) : EffectiveModular) •
          ((Quotient.out i : effectiveGamma0 (q * q))⁻¹ • g • z) := by
      simp only [mul_inv_rev, inv_inv, mul_smul]
      rfl
    rw [this]
    exact (thetaR_smul_bigK b v ⟨(((h : effectiveGamma0 (q * q))⁻¹ : effectiveGamma0 (q * q)) :
      EffectiveModular), (inv_mem h.2 : _)⟩ _).symm
  simp_rw [key]
  exact (MulAction.toPerm (g⁻¹) : Equiv.Perm _).tsum_eq F

/-- **Leaf B (unfold_gamma0).**  Unfolding `Σ_{Γ₀(m)/±} → ∫_ℍ` on a fundamental domain of a finite-index subgroup `K` of
`Γ₀(m)`: for `F` invariant under `Γ₀(m)` and `F̄ f` integrable,
`∫_{FD(K)} F̄ Σ_γ f(γ z) = [Γ₀(m):K] ∫_ℍ F̄ f` (and the integrand is integrable).
Proof: `IsFundamentalDomain.integral_eq_tsum''` for `Γ₀(m)`, and `FD(K) = ⊔_{i ∈ Γ₀(m)/K} g_i FD(Γ₀(m))`
(`RelativePrincipalDomain`/`PoincareUnfolding.integral_coset_unfold`); absolute convergence from `Integrable (F̄ f)`. -/
theorem unfold_gamma0 (m : ℕ) [NeZero m] (K : Subgroup EffectiveModular) [K.FiniteIndex]
    (hK : K ≤ effectiveGamma0 m) {F f : ℍ → ℂ} (hF : ∀ (γ : effectiveGamma0 m) (z : ℍ), F (γ • z) = F z)
    (hint : Integrable (fun z => star (F z) * f z)) :
    IntegrableOn (fun z => star (F z) * ∑' γ : effectiveGamma0 m, f (γ • z)) (subgroupDomain K) ∧
      ∫ z in subgroupDomain K, star (F z) * ∑' γ : effectiveGamma0 m, f (γ • z) =
        ((K.relIndex (effectiveGamma0 m) : ℕ) : ℂ) * ∫ z, star (F z) * f z := by
  classical
  set H := effectiveGamma0 m with hH
  set φ : ℍ → ℂ := fun z => star (F z) * f z with hφ
  have hg : ∀ z, star (F z) * ∑' γ : H, f (γ • z) = ∑' γ : H, φ (γ • z) := by
    intro z
    rw [← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    simp only [hφ, hF γ z]
  simp_rw [hg]
  set g : ℍ → ℂ := fun z => ∑' γ : H, φ (γ • z) with hgdef
  have hinv : ∀ (h : H) (z : ℍ), g (h • z) = g z := by
    intro h z
    simp only [hgdef]
    rw [← (Equiv.mulRight h).tsum_eq (fun γ : H => φ (γ • z))]
    refine tsum_congr fun γ => ?_
    simp [mul_smul]
  have hiH : IntegrableOn g (subgroupDomain H) :=
    DirichletWeylBound.SubgroupCompactPoincare.periodization_integrable H hint
  have hKH : K ≤ H := hK
  have hFin : (K.subgroupOf H).FiniteIndex := inferInstance
  have hint2 : IntegrableOn g (subgroupDomain K) := by
    letI : Fintype (H ⧸ K.subgroupOf H) := Fintype.ofFinite _
    have h := DirichletWeylBound.RelativePrincipalDomain.unfold_integral H (K.subgroupOf H) g
      (by intro i; simpa only [hinv] using hiH)
      (by simp only [hinv]; exact (hasSum_fintype _).summable)
    have hinvK : ∀ (k : K.subgroupOf H) (z : ℍ), g (k • z) = g z := fun k z => hinv k.val z
    exact ((DirichletWeylBound.FiniteIndexDomainIntegral.fundamental_subgroupOf H K hKH).integrableOn_iff
      (DirichletWeylBound.RelativePrincipalDomain.fundamental H (K.subgroupOf H)) hinvK).mpr h.1
  refine ⟨hint2, ?_⟩
  rw [DirichletWeylBound.FiniteIndexDomainIntegral.integral_subgroup H K hKH g hinv hiH]
  congr 1
  exact DirichletWeylBound.SubgroupCompactPoincare.integral_periodization H hint

/-- Dedekind's formula in `ℚ`: `[SL₂(ℤ) : Γ₀(M)] = M ∏_{p ∣ M} (1 + 1/p)`. -/
theorem gamma0_index_rat (M : ℕ) [NeZero M] :
    ((CongruenceSubgroup.Gamma0 M).index : ℚ) = M * ∏ p ∈ M.primeFactors, (1 + 1 / (p : ℚ)) := by
  have h := CongruenceSubgroup.Gamma0_index_mul_prod_primeFactors (N := M)
  have h' : ((CongruenceSubgroup.Gamma0 M).index : ℚ) * ∏ p ∈ M.primeFactors, (p : ℚ) =
      (M : ℚ) * ∏ p ∈ M.primeFactors, ((p : ℚ) + 1) := by
    have := congrArg (Nat.cast (R := ℚ)) h
    push_cast at this
    exact this
  have hp : ∏ p ∈ M.primeFactors, (p : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have e : ∏ p ∈ M.primeFactors, ((p : ℚ) + 1) =
      (∏ p ∈ M.primeFactors, (p : ℚ)) * ∏ p ∈ M.primeFactors, (1 + 1 / (p : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    field_simp
  rw [e] at h'
  apply mul_right_cancel₀ hp
  linarith

/-- **Leaf C (relIndex_effectiveGamma0).**  `[Γ₀(N) : Γ₀(Nk)] = k ∏_{ℓ ∣ k, ℓ ∤ N} (1 + 1/ℓ)` (`levelIndex`), for the
effective groups (`effective_index`: removing `±1` does not change the index).  Via
`[SL₂ℤ : Γ₀(M)] = M ∏_{ℓ ∣ M}(1 + 1/ℓ)` (counting `ℙ¹(ℤ/M)`) and multiplicativity of indices. -/
theorem relIndex_effectiveGamma0 (N k : ℕ) [NeZero N] [NeZero k] :
    (((effectiveGamma0 (N * k)).relIndex (effectiveGamma0 N) : ℕ) : ℚ) = levelIndex N k := by
  have hle : effectiveGamma0 (N * k) ≤ effectiveGamma0 N :=
    Subgroup.map_mono (CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd (dvd_mul_right N k))
  have h1 := Subgroup.relIndex_mul_index hle
  rw [DirichletWeylBound.Gamma0CovolumeIndex.effective_index,
    DirichletWeylBound.Gamma0CovolumeIndex.effective_index] at h1
  have hN : ((CongruenceSubgroup.Gamma0 N).index : ℚ) =
      N * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ)) := gamma0_index_rat N
  have hNk : ((CongruenceSubgroup.Gamma0 (N * k)).index : ℚ) =
      (N * k : ℕ) * ∏ p ∈ (N * k).primeFactors, (1 + 1 / (p : ℚ)) := gamma0_index_rat (N * k)
  have hpos : (0 : ℚ) < N * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ)) := by
    refine mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) (Finset.prod_pos fun p hp => ?_)
    have : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  have hsplit : (N * k).primeFactors = N.primeFactors ∪ k.primeFactors.filter (fun ℓ => ¬ ℓ ∣ N) := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, Finset.mem_filter, ne_eq]
    have hN0 := NeZero.ne N
    have hk0 := NeZero.ne k
    constructor
    · rintro ⟨hp, hd, -⟩
      by_cases h : p ∣ N
      · exact Or.inl ⟨hp, h, hN0⟩
      · exact Or.inr ⟨⟨hp, ((Nat.Prime.dvd_mul hp).1 hd).resolve_left h, hk0⟩, h⟩
    · rintro (⟨hp, h, _⟩ | ⟨⟨hp, h, _⟩, _⟩)
      · exact ⟨hp, h.mul_right k, by simp [hN0, hk0]⟩
      · exact ⟨hp, h.mul_left N, by simp [hN0, hk0]⟩
  have hdisj : Disjoint N.primeFactors (k.primeFactors.filter (fun ℓ => ¬ ℓ ∣ N)) := by
    refine Finset.disjoint_left.2 fun p hp hq => ?_
    exact (Finset.mem_filter.1 hq).2 (Nat.dvd_of_mem_primeFactors hp)
  rw [hsplit, Finset.prod_union hdisj] at hNk
  have h2 : (((effectiveGamma0 (N * k)).relIndex (effectiveGamma0 N) : ℕ) : ℚ) *
      (N * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ))) = (N * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ))) *
        levelIndex N k := by
    rw [← hN, ← Nat.cast_mul, h1, hNk, hN]
    unfold levelIndex
    push_cast
    ring
  exact mul_right_cancel₀ hpos.ne' (h2.trans (mul_comm _ _))

/-- **Leaf J (integrable_star_mul_gj).**  Absolute convergence of the geodesic integral: a regular test function
decays exponentially at every cusp (`AllCuspDecay`), and `gj b v t` (for *rational* `t`; for irrational `t` the integral diverges logarithmically) is bounded by `2(|x+t|/y) e^{−4πv((x+t)/y)²}`, which
is bounded and, near the real axis, supported near the cusp `−t`; hyperbolic measure `dx dy / y²`. -/
theorem integrable_star_mul_gj (b : Bool) {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (v : ℝ) (t : ℚ) (hv : 0 < v) :
    Integrable (fun z => star (F z) * gj b v (t : ℝ) z) := by
  obtain ⟨B, -, hB⟩ := POS.Equiv.HeckePointwise.bounded_of_decay (q * q) hF.2.continuous
    hF.2.gamma0_inv hF.2.decay
  set s : ℝ := -(t : ℝ) with hs
  let g : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, s; 0, 1] (by simp [Matrix.det_fin_two])
  have hg : ∀ w : ℍ, ((g • w : ℍ) : ℂ) = (w : ℂ) + s := by
    intro w
    rw [UpperHalfPlane.coe_smul]
    simp [g, UpperHalfPlane.num, UpperHalfPlane.denom, UpperHalfPlane.σ]
  have hre : ∀ w : ℍ, (g • w : ℍ).re = w.re + s := fun w => by
    have := congrArg Complex.re (hg w); simpa using this
  have hcop : IsCoprime (-t : ℚ).num (((-t : ℚ).den : ℕ) : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using (-t : ℚ).reduced)
  have hH : ∀ w : ℍ, ((g • w : ℍ) : ℂ) = (w : ℂ) + ((-t : ℚ).num : ℂ) / ((-t : ℚ).den : ℂ) := by
    intro w
    rw [hg]
    have : (((-t : ℚ).num : ℂ) / ((-t : ℚ).den : ℂ)) = ((s : ℝ) : ℂ) := by
      have h := Rat.cast_def (K := ℂ) (-t : ℚ)
      rw [← h, hs]; push_cast; ring
    rw [this]
  have hcont : Continuous (fun w : ℍ => star (F (g • w)) * gj b v 0 w) := by
    have h1 : Continuous (fun w : ℍ => star (F (g • w))) :=
      (hF.2.continuous.comp (continuous_const_smul g)).star
    refine h1.mul ?_
    unfold gj gjW
    cases b <;> simp only <;> fun_prop (disch := exact fun w => w.im_pos.ne')
  have hI : Integrable (fun w : ℍ => star (F (g • w)) * gj b v 0 w) := by
    refine GjIntegrable.integrable_core (a := 4 * Real.pi * v) hB hF.2.decay (-t : ℚ).num (-t : ℚ).den
      (-t : ℚ).den_pos hcop (by positivity) (fun w => g • w) hH (gj b v 0) ?_ hcont.measurable
    intro w
    unfold gj gjW
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    have : -4 * Real.pi * v * ((w.re + 0) / w.im) ^ 2 = -(4 * Real.pi * v) * (w.re / w.im) ^ 2 := by ring
    rw [this]
    cases b
    · simp only [gjW, norm_one, one_mul]
      exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg (w.re / w.im)])
    · simp only [gjW, Complex.norm_real, Real.norm_eq_abs, add_zero]
      have h : |2 * w.re / w.im| = 2 * |w.re / w.im| := by
        rw [mul_div_assoc, abs_mul]; norm_num
      rw [h]
      gcongr
      linarith
  have key : Integrable ((fun z : ℍ => star (F z) * gj b v (t : ℝ) z) ∘ fun x : ℍ => g • x) := by
    refine hI.congr (Filter.Eventually.of_forall fun w => ?_)
    have him : (g • w : ℍ).im = w.im := by
      have := congrArg Complex.im (hg w); simpa using this
    have e : w.re + s + (t : ℝ) = w.re + 0 := by rw [hs]; ring
    cases b <;> simp only [Function.comp, gj, gjW, hre, him, e]
  exact ((measurePreserving_smul g (volume : Measure ℍ)).integrable_comp_emb
    (measurableEmbedding_const_smul g)).mp key

/-- **Leaf A4 (integrableOn_star_mul_thetaR).**  `F̄ Θ^R` is integrable on `FD(K)`: finite sum of the
`unfold_gamma0` integrability statements for the orbit sums (`integrable_star_mul_gj`). -/
theorem integrableOn_star_mul_thetaR (b : Bool) {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (v : ℝ) (hv : 0 < v) :
    IntegrableOn (fun z => star (F z) * thetaR q b v z) (subgroupDomain (bigK q)) := by
  set N : ℕ := q * q with hN
  have hterm : ∀ n ∈ (4 * N).divisors, ∀ d ∈ (4 * N / n).divisors, ∀ u : ℕ,
      IntegrableOn (fun z => star (F z) * orbitSum (N * n * d) b v ((u : ℝ) / d) z)
        (subgroupDomain (bigK q)) := by
    intro n hn d hd u
    have hn0 : 0 < n := Nat.pos_of_mem_divisors hn
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    haveI : NeZero (N * n * d) := ⟨by have := NeZero.pos N; positivity⟩
    have hnd : n * d ∣ 4 * N :=
      Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors hn) (Nat.dvd_of_mem_divisors hd)
    have hdvd : N * n * d ∣ q * q * (4 * (q * q)) := by
      rw [hN, mul_assoc]; exact mul_dvd_mul_left _ hnd
    haveI : NeZero (q * q * (4 * (q * q))) := ⟨by have := NeZero.pos N; positivity⟩
    haveI : (bigK q).FiniteIndex := inferInstanceAs (effectiveGamma0 (q * q * (4 * (q * q)))).FiniteIndex
    have hKle : bigK q ≤ effectiveGamma0 (N * n * d) := gamma0_mono_eff hdvd
    have hFi : ∀ (γ : effectiveGamma0 (N * n * d)) (z : ℍ), F (γ • z) = F z := fun γ z =>
      hF.1.2.1 ⟨γ.1, gamma0_mono_eff ⟨n * d, by rw [hN]; ring⟩ γ.2⟩ z
    exact (unfold_gamma0 (N * n * d) (bigK q) hKle hFi
      (by simpa using integrable_star_mul_gj b hF v ((u : ℚ) / d) hv)).1
  have e0 : ∀ z : ℍ, star (F z) * thetaR q b v z =
      (cfun b v : ℂ) * ∑ n ∈ (4 * N).divisors, ∑ d ∈ (4 * N / n).divisors,
        ∑ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d),
          ((((ArithmeticFunction.moebius d : ℤ) : ℚ) / (Nat.totient d : ℚ) : ℚ) : ℂ) *
            (star (F z) * orbitSum (N * n * d) b v ((u : ℝ) / d) z) := by
    intro z
    unfold thetaR
    rw [mul_left_comm]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun u _ => ?_
    ring
  simp_rw [e0]
  refine Integrable.const_mul (integrable_finset_sum _ fun n hn =>
    integrable_finset_sum _ fun d hd => integrable_finset_sum _ fun u hu => ?_) _
  exact (hterm n hn d hd u).const_mul _

/-- **Leaf K0 (kernel_s0_orbit).**  The `μ = 1` coefficient of the theta kernel of the coset `s₀ = residueIndex` is the `Γ₀(N)/±`-orbit sum of the Gaussian: `(s₀ + R_V) ∩ {Q = 1} = Γ₀(N)·Y₀` (`AffineSplitSelector.selected_iff_orbit`,
`TernaryThetaAffineIndex.point_formula`), `Stab_{Γ₀(N)}(Y₀) = {±1}`, and `δ_z(γ Y₀ γ⁻¹) = δ_{γ⁻¹ z}(Y₀) = −2x/y` at `γ⁻¹z`
(`gj b v 0`).  Reindex the `tsum` over `ℤ³` by the bijection `γ ↦ coordinates of γY₀γ⁻¹`. -/
theorem kernelCoeff_s0_orbit (b : Bool) (v : ℝ) (hv : 0 < v) (z : ℍ) :
    kernelCoeff (q * q) b (TernaryThetaAffineIndex.residueIndex (q * q)) 1 v z =
      (cfun b v : ℂ) * orbitSum (q * q) b v 0 z := by
  have hs : ∀ (ψ : effectiveGamma0 (q * q) → SL2)
      (hψ : ∀ γ, ψ γ ∈ CongruenceSubgroup.Gamma0 (q * q) ∧ effectiveProjection (ψ γ) = γ.val)
      (γ : effectiveGamma0 (q * q)), (γ • z : ℍ) = ψ γ • z := by
    intro ψ hψ γ
    have h : (γ • z : ℍ) = γ.val • z := rfl
    rw [h, ← (hψ γ).2]
    rfl
  cases b
  · obtain ⟨ψ, hψ, hsum⟩ := tsum_s0_orbit (q * q)
      (fun V => ((Real.exp (-Real.pi * v * delta z V ^ 2) : ℝ) : ℂ))
    simp only [kernelCoeff, cfun, orbitSum, gj, gjW]
    rw [hsum]
    simp only [Complex.ofReal_mul, one_mul, mul_one]
    congr 1
    refine tsum_congr fun γ => ?_
    rw [delta_conj_inv, hs ψ hψ γ]
    congr 1
    congr 1
    have hy := (ψ γ • z).im_pos.ne'
    field_simp
    ring
  · obtain ⟨ψ, hψ, hsum⟩ := tsum_s0_orbit (q * q)
      (fun V => ((-delta z V * Real.exp (-Real.pi * v * delta z V ^ 2) : ℝ) : ℂ))
    simp only [kernelCoeff, cfun, orbitSum, gj, gjW]
    rw [hsum]
    simp only [mul_one]
    congr 1
    refine tsum_congr fun γ => ?_
    rw [delta_conj_inv, hs ψ hψ γ]
    have hy := (ψ γ • z).im_pos.ne'
    rw [← Complex.ofReal_mul]
    congr 1
    congr 1
    · field_simp; ring
    · congr 1; field_simp; ring

/-- **Leaf A (integral_thetaU).**  Averaging/orbit-decomposition of the projected kernel (R7 §2.1–2.2, §3.3, §3.4).
`Θ^U` is the (pointwise) average over `imageU` — the unit scalings and the image of `Γ₀(N)` — of the kernels of the
components `s(n,j)`.  Rescaling `V = W/n` turns these into `Σ_{n} Σ_{W ∈ 𝒮_n} e(−W_B/2) e^{−πvδ_z(W)²}`; the unit average
gives `R(W_B/2)`; `plusEnd_conj` (X3) writes `W = γ Y_{u/d} γ⁻¹`, `conj_mem_iff`/`conj_ramanujan` (X4) give
`γ ∈ Γ₀(Nnd)`, `d ∣ 4N/n`, `R = μ(d)/φ(d)`; the `Γ₀(N)`-average (which permutes residues) is realised by passing from the
fundamental domain `domain N` of `Γ(N)` (degree `cov` over `Γ₀(N)`) to a fundamental domain of `K = Γ₀(4N²)`:
every `Γ₀(Nnd)`-orbit sum is `K`-invariant, `F̄·Θ^U` is `Γ₀(N)`-invariant.  The identity is
`cov⁻¹ ∫_{domain N} F̄ Θ^U = [Γ₀(N):K]⁻¹ ∫_{FD(K)} F̄ Θ^R`. -/
theorem integral_thetaU (b : Bool) {F : ℍ → ℂ} (hF : POS.IsRegTest q F) (v : ℝ) (hv : 0 < v) :
    (coveringDegree (q * q) : ℂ)⁻¹ * ∫ z in domain (q * q), star (F z) * thetaU q b v z =
      (((bigK q).relIndex (effectiveGamma0 (q * q)) : ℕ) : ℂ)⁻¹ *
        ∫ z in subgroupDomain (bigK q), star (F z) * thetaR q b v z := by
  set G := effectiveGamma0 (q * q) with hG
  set K := bigK q with hKdef
  have hK : K ≤ G := bigK_le q
  haveI : NeZero (q * q * (4 * (q * q))) := ⟨by have := NeZero.pos (q * q); positivity⟩
  haveI : K.FiniteIndex := inferInstanceAs (effectiveGamma0 (q * q * (4 * (q * q)))).FiniteIndex
  haveI : (K.subgroupOf G).FiniteIndex := inferInstance
  haveI : Finite (G ⧸ K.subgroupOf G) := inferInstance
  haveI : Fintype (G ⧸ K.subgroupOf G) := Fintype.ofFinite _
  have hFG : ∀ (g : G) (z : ℍ), F (g • z) = F z := hF.1.2.1
  set c : ℂ := ((K.relIndex G : ℕ) : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact_mod_cast Subgroup.FiniteIndex.index_ne_zero (H := K.subgroupOf G)
  have hRK : ∀ (k : K) (z : ℍ), star (F (k • z)) * thetaR q b v (k • z) = star (F z) * thetaR q b v z := by
    intro k z
    rw [thetaR_smul_bigK b v k z]
    have := hFG ⟨k.1, hK k.2⟩ z
    simp only [Subgroup.smul_def] at this ⊢
    rw [this]
  have hRint := integrableOn_star_mul_thetaR b hF v hv
  -- translates
  have hT : ∀ i : G ⧸ K.subgroupOf G, IntegrableOn
      (fun z => star (F z) * thetaR q b v ((Quotient.out i : G)⁻¹ • z)) (subgroupDomain G) := by
    intro i
    refine (integrableOn_comp_out hK hRK hRint i).congr_fun (fun z _ => ?_)
      (measurableSet_subgroupDomain G)
    simp only [hFG]
  -- the integral over `FD K`
  have h1 := setIntegral_subgroupDomain_eq hK hRK hRint
  have hW : ∀ z, star (F z) * thetaU q b v z =
      c⁻¹ * ∑ i : G ⧸ K.subgroupOf G, star (F z) * thetaR q b v ((Quotient.out i : G)⁻¹ • z) := by
    intro z
    rw [thetaU_eq_avg b v hv z, tsum_fintype, mul_left_comm, Finset.mul_sum]
  have hWint : IntegrableOn (fun z => star (F z) * thetaU q b v z) (subgroupDomain G) := by
    simp_rw [hW]
    exact (MeasureTheory.integrable_finset_sum _ (fun i _ => hT i)).const_mul _
  have hWG : ∀ (g : G) (z : ℍ), star (F (g • z)) * thetaU q b v (g • z) = star (F z) * thetaU q b v z := by
    intro g z
    rw [thetaU_smul b v hv g z]
    have := hFG g z
    simp only [Subgroup.smul_def] at this ⊢
    rw [this]
  have hgrp : TernaryThetaPrincipalDomain.group (q * q) ≤ G := TernaryThetaPrincipalDomain.group_le (q * q)
  haveI : (TernaryThetaPrincipalDomain.group (q * q)).FiniteIndex := inferInstance
  haveI : Finite (G ⧸ (TernaryThetaPrincipalDomain.group (q * q)).subgroupOf G) := inferInstance
  have h2 := setIntegral_subgroupDomain_eq_relIndex hgrp hWG
    (integrableOn_subgroupDomain_of_le hgrp hWG hWint)
  have hcov : (coveringDegree (q * q) : ℂ) ≠ 0 := by
    exact_mod_cast (TernaryThetaPrincipalDomain.coveringDegree_pos (q * q)).ne'
  have h3 : ∫ z in domain (q * q), star (F z) * thetaU q b v z =
      (coveringDegree (q * q) : ℂ) * ∫ z in subgroupDomain G, star (F z) * thetaU q b v z := h2
  rw [h3, ← mul_assoc, inv_mul_cancel₀ hcov, one_mul]
  simp only [hFG] at h1
  rw [h1, tsum_fintype]
  simp_rw [hW]
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => hT i)]

/-! ### Translation -/

/-- `J_v` of a real translate unfolds to the integral of `F̄` against the shifted Gaussian (invariance of the
hyperbolic measure under `z ↦ z + t`). -/
theorem J_transl (b : Bool) (v t : ℝ) (H : ℍ → ℂ) :
    J b v (transl (-t) H) = ∫ w : ℍ, star (H w) * gj b v t w := by
  let g : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by simp [Matrix.det_fin_two])
  have hg : ∀ w : ℍ, ((g • w : ℍ) : ℂ) = (w : ℂ) + t := by
    intro w
    rw [UpperHalfPlane.coe_smul]
    simp [g, UpperHalfPlane.num, UpperHalfPlane.denom, UpperHalfPlane.σ]
  unfold J
  rw [← (measurePreserving_smul g (volume : Measure ℍ)).integral_comp (measurableEmbedding_const_smul g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  have hre : (g • w : ℍ).re = w.re + t := by
    have := congrArg Complex.re (hg w)
    simpa using this
  have him : (g • w : ℍ).im = w.im := by
    have := congrArg Complex.im (hg w)
    simpa using this
  have hH : UpperHalfPlane.ofComplex (((g • w : ℍ) : ℂ) + ((-t : ℝ) : ℂ)) = w := by
    rw [hg]
    have : (w : ℂ) + (t : ℂ) + ((-t : ℝ) : ℂ) = (w : ℂ) := by push_cast; ring
    rw [this]
    exact UpperHalfPlane.ofComplex_apply w
  simp only [transl, hH, hre, him]
  cases b <;> simp [jWeight, gj, gjW, mul_assoc] <;> left <;> simp [hre, him]

/-! ### The theorem -/

/-- `J_v` against the unshifted weight, in terms of `gj`. -/
theorem J_eq_integral_gj (b : Bool) (v : ℝ) (H : ℍ → ℂ) :
    J b v H = ∫ w : ℍ, star (H w) * gj b v 0 w := by
  unfold J
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  cases b <;> simp [jWeight, gj, gjW, mul_assoc]

/-- The Kohnen coset `residueIndex = (4N, 0, 0)` has base point `(1, 0, 0)`, so `Q = 1` on it. -/
theorem quadForm_cosetPt_residueIndex (N : ℕ) [NeZero N] :
    quadForm (cosetPt N (TernaryThetaAffineIndex.residueIndex N) 0) = 1 := by
  have hN : 0 < N := NeZero.pos N
  have hlt : 2 * width N * (1 : ZMod (width N)).val < 2 * width N ^ 2 := by
    rw [TernaryThetaAffineIndex.one_val]; simp only [width]; nlinarith
  have hv : ((TernaryThetaAffineIndex.residueIndex N).1).val = 4 * N := by
    simp only [TernaryThetaAffineIndex.residueIndex, TernaryThetaRamifiedVectorComponents.index]
    rw [ZMod.val_natCast_of_lt hlt, TernaryThetaAffineIndex.one_val]; simp [width]; ring
  have h2 : ((TernaryThetaAffineIndex.residueIndex N).2.1).val = 0 := by
    simp [TernaryThetaAffineIndex.residueIndex, TernaryThetaRamifiedVectorComponents.index]
  simp only [quadForm, cosetPt, hv, h2]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp
  field_simp
  exact Or.inl hN.ne'

/-- Averaging a function of `h • residueIndex` over the image of `Γ₀(N)` (which fixes `residueIndex`). -/
theorem avg_image_residueIndex (N : ℕ) [NeZero N] (f : Residues (width N) (period N) → ℂ) :
    ((Fintype.card (TernaryThetaAffineSourceSpace.image N) : ℂ))⁻¹ *
        ∑ h : TernaryThetaAffineSourceSpace.image N, f (h.val (TernaryThetaAffineIndex.residueIndex N)) =
      f (TernaryThetaAffineIndex.residueIndex N) := by
  have hfix : ∀ h : TernaryThetaAffineSourceSpace.image N,
      h.val (TernaryThetaAffineIndex.residueIndex N) = TernaryThetaAffineIndex.residueIndex N := by
    rintro ⟨_, g, rfl⟩
    exact TernaryThetaAffineSourceAction.affine_index_fixed g
  simp only [hfix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (TernaryThetaAffineSourceSpace.image N) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- `avg_image_residueIndex` for the kernel coefficients. -/
theorem avg_kernelCoeff_residueIndex (N : ℕ) [NeZero N] (b : Bool) (μ v : ℝ) (z : ℍ) :
    ((Fintype.card (TernaryThetaAffineSourceSpace.image N) : ℂ))⁻¹ *
        ∑ h : TernaryThetaAffineSourceSpace.image N,
          kernelCoeff N b (h.val (TernaryThetaAffineIndex.residueIndex N)) μ v z =
      kernelCoeff N b (TernaryThetaAffineIndex.residueIndex N) μ v z :=
  avg_image_residueIndex N (fun s => kernelCoeff N b s μ v z)

/-- **X5 (unfold_orbits).**  There is a positive function `c(v)` such that for every regular `Γ₀(q²)`-invariant `F`:
 (i) `coef_{s₀}(v) := uCoeff 1 (θ*F_{residueIndex}) v = c(v) · J_v(F)`  (the Kohnen orbit `(s₀+R_V) ∩ {Q=1} = Γ₀(N)·Y₀`,
     `selected_iff_orbit`);
 (ii) `Ξ(projectU θ*F, v) = c(v) · Σ_{d∣4N} Σ_{u mod d, (u,d)=1} w(u/d) · J_v(F(· − u/d))`.
Proof: X2; split `{W}` into `Γ₀(N)`-orbits of `Y_{b₀}` (X3), the phase/projection average is `μ(d)/φ(d)` and the
condition `W ∈ 𝒮_n` becomes `γ ∈ Γ₀(Nnd), d ∣ 4N/n` (X4); the orbit sum over `n` gives `Σ_{n∣4N/d} ι(nd)⁻¹`
(index of `Γ₀(Nnd)` in `Γ₀(N)`, `levelIndex`); unfold `Σ_{Γ₀(N)/±} → ∫_ℍ` using `F(γz)=F(z)`,
`δ_z(γYγ⁻¹) = δ_{γ⁻¹z}(Y)`, `e^{−πvδ²} = e^{−4πv(x+b₀)²/y²}`.  Convergence: `F` decays at all cusps (`IsTestFun`).
Here: (i) from X1 + leaf K0 + leaf B (`K = Γ(N)`); (ii) from X2 + leaf A + leaf B (`K = Γ₀(4N²)`) + leaf C + leaf J,
then reordering the finite sums `Σ_n Σ_{d ∣ 4N/n} = Σ_d Σ_{n ∣ 4N/d}`.  R7 §3.2. -/
theorem unfold_orbits (b : Bool) :
    ∃ c : ℝ → ℝ, (∀ v, 0 < v → 0 < c v) ∧ ∀ (F : ℍ → ℂ), POS.IsRegTest q F → ∀ v, 0 < v →
      uCoeff 1 (POS.shintaniVec b F (TernaryThetaAffineIndex.residueIndex (q * q))) v = (c v : ℂ) * J b v F ∧
      Xi (q * q) b (shintaniVecU b F) v = (c v : ℂ) * Jcombo (q * q) b v F := by
  refine ⟨cfun b, fun v hv => cfun_pos b hv, fun F hF v hv => ⟨?_, ?_⟩⟩
  · rw [uCoeff_lattice_residue b hF v hv]
    have hk : ∀ z : ℍ, star (F z) * kernelCoeff (q * q) b (TernaryThetaAffineIndex.residueIndex (q * q)) 1 v z =
        (cfun b v : ℂ) * (star (F z) * ∑' γ : effectiveGamma0 (q * q), gj b v 0 (γ • z)) := by
      intro z
      rw [kernelCoeff_s0_orbit b v hv z]
      unfold orbitSum
      ring
    have hU := unfold_gamma0 (q * q) (TernaryThetaPrincipalDomain.group (q * q)) (TernaryThetaPrincipalDomain.group_le (q * q)) (F := F) (f := gj b v 0)
      hF.1.2.1 (by simpa using integrable_star_mul_gj b hF v 0 hv)
    simp_rw [hk]
    rw [integral_const_mul]
    change (coveringDegree (q * q) : ℂ)⁻¹ * ((cfun b v : ℂ) * ∫ z in subgroupDomain (TernaryThetaPrincipalDomain.group (q * q)),
      star (F z) * ∑' γ : effectiveGamma0 (q * q), gj b v 0 (γ • z)) = _
    rw [hU.2, J_eq_integral_gj]
    have : (coveringDegree (q * q) : ℂ) ≠ 0 := by
      exact_mod_cast (TernaryThetaPrincipalDomain.coveringDegree_pos (q * q)).ne'
    unfold coveringDegree at this ⊢
    field_simp
  · rw [xi_lattice b hF v hv]
    change (coveringDegree (q * q) : ℂ)⁻¹ * ∫ z in domain (q * q), star (F z) * thetaU q b v z = _
    rw [integral_thetaU b hF v hv]
    set N : ℕ := q * q with hN
    set K : Subgroup EffectiveModular := bigK q with hKdef
    haveI : NeZero (N * (4 * N)) := ⟨by have := NeZero.pos N; positivity⟩
    haveI : K.FiniteIndex := inferInstanceAs (effectiveGamma0 (N * (4 * N))).FiniteIndex
    -- the coefficient and the `n,d,u` index set
    let coef : ℕ → ℂ := fun d =>
      ((((ArithmeticFunction.moebius d : ℤ) : ℚ) / (Nat.totient d : ℚ) : ℚ) : ℂ)
    -- per-term unfolding
    have hterm : ∀ n ∈ (4 * N).divisors, ∀ d ∈ (4 * N / n).divisors, ∀ u : ℕ,
        IntegrableOn (fun z => star (F z) * orbitSum (N * n * d) b v ((u : ℝ) / d) z) (subgroupDomain K) ∧
        ∫ z in subgroupDomain K, star (F z) * orbitSum (N * n * d) b v ((u : ℝ) / d) z =
          ((K.relIndex (effectiveGamma0 (N * n * d)) : ℕ) : ℂ) * ∫ z, star (F z) * gj b v ((u : ℝ) / d) z := by
      intro n hn d hd u
      have hn0 : 0 < n := Nat.pos_of_mem_divisors hn
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      haveI : NeZero (N * n * d) := ⟨by have := NeZero.pos N; positivity⟩
      have hnd : n * d ∣ 4 * N := Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors hn) (Nat.dvd_of_mem_divisors hd)
      have hdvd : N * n * d ∣ N * (4 * N) := by rw [mul_assoc]; exact mul_dvd_mul_left N hnd
      have hKle : K ≤ effectiveGamma0 (N * n * d) := gamma0_mono_eff hdvd
      have hFi : ∀ (γ : effectiveGamma0 (N * n * d)) (z : ℍ), F (γ • z) = F z := fun γ z =>
        hF.1.2.1 ⟨γ.1, gamma0_mono_eff ⟨n * d, by ring⟩ γ.2⟩ z
      exact unfold_gamma0 (N * n * d) K hKle hFi (by simpa using integrable_star_mul_gj b hF v ((u : ℚ) / d) hv)
    have hKN : K ≤ effectiveGamma0 N := gamma0_mono_eff ⟨4 * N, rfl⟩
    have hrN : K.relIndex (effectiveGamma0 N) ≠ 0 := by
      intro h0
      have h := Subgroup.relIndex_mul_index hKN
      rw [h0, zero_mul] at h
      exact Subgroup.FiniteIndex.index_ne_zero (H := K) h.symm
    -- the index quotient is `ι(nd)⁻¹`
    have hKrel : ∀ n ∈ (4 * N).divisors, ∀ d ∈ (4 * N / n).divisors,
        ((K.relIndex (effectiveGamma0 N) : ℕ) : ℂ)⁻¹ * ((K.relIndex (effectiveGamma0 (N * n * d)) : ℕ) : ℂ) =
          (((levelIndex N (n * d))⁻¹ : ℚ) : ℂ) := by
      intro n hn d hd
      have hn0 : 0 < n := Nat.pos_of_mem_divisors hn
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      haveI : NeZero (n * d) := ⟨by positivity⟩
      haveI : NeZero (N * n * d) := ⟨by have := NeZero.pos N; positivity⟩
      have hnd : n * d ∣ 4 * N := Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors hn) (Nat.dvd_of_mem_divisors hd)
      have hdvd : N * n * d ∣ N * (4 * N) := by rw [mul_assoc]; exact mul_dvd_mul_left N hnd
      have hKle : K ≤ effectiveGamma0 (N * n * d) := gamma0_mono_eff hdvd
      have hle2 : effectiveGamma0 (N * n * d) ≤ effectiveGamma0 N := gamma0_mono_eff ⟨n * d, by ring⟩
      have e1 := Subgroup.relIndex_mul_relIndex K (effectiveGamma0 (N * n * d)) (effectiveGamma0 N) hKle hle2
      have e2 := relIndex_effectiveGamma0 N (n * d)
      rw [← mul_assoc] at e2
      have e3 : ((K.relIndex (effectiveGamma0 (N * n * d)) : ℕ) : ℂ) * (levelIndex N (n * d) : ℂ) =
          ((K.relIndex (effectiveGamma0 N) : ℕ) : ℂ) := by
        rw [← e1, ← e2]
        push_cast
        ring
      have hr0 : ((K.relIndex (effectiveGamma0 N) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hrN
      have ha0 : ((K.relIndex (effectiveGamma0 (N * n * d)) : ℕ) : ℂ) ≠ 0 := by
        intro h; rw [h, zero_mul] at e3; exact hr0 e3.symm
      have hL0 : (levelIndex N (n * d) : ℂ) ≠ 0 := by
        intro h; rw [h, mul_zero] at e3; exact hr0 e3.symm
      rw [← e3]
      push_cast
      field_simp
    have hJ : ∀ d u : ℕ, J b v (transl (-((u : ℝ) / d)) F) = ∫ z, star (F z) * gj b v ((u : ℝ) / d) z :=
      fun d u => J_transl b v _ F
    have key : (((K.relIndex (effectiveGamma0 N) : ℕ) : ℂ))⁻¹ *
        ∫ z in subgroupDomain K, star (F z) * thetaR q b v z =
        (cfun b v : ℂ) * ∑ n ∈ (4 * N).divisors, ∑ d ∈ (4 * N / n).divisors,
          ∑ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d),
            coef d * (((levelIndex N (n * d))⁻¹ : ℚ) : ℂ) * J b v (transl (-((u : ℝ) / d)) F) := by
      have e0 : ∀ z : ℍ, star (F z) * thetaR q b v z =
          (cfun b v : ℂ) * ∑ n ∈ (4 * N).divisors, ∑ d ∈ (4 * N / n).divisors,
            ∑ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d),
              coef d * (star (F z) * orbitSum (N * n * d) b v ((u : ℝ) / d) z) := by
        intro z
        unfold thetaR
        rw [mul_left_comm]
        congr 1
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun u _ => ?_
        simp only [coef]
        ring
      simp_rw [e0]
      rw [integral_const_mul, integral_finset_sum _ fun n hn => ?_]
      · rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [integral_finset_sum _ fun d hd => ?_]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [integral_finset_sum _ fun u hu => ?_]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [integral_const_mul, (hterm n hn d hd u).2, hJ d u, ← hKrel n hn d hd]
            ring
          · exact ((hterm n hn d hd u).1).const_mul _
        · exact integrable_finset_sum _ fun u hu => ((hterm n hn d hd u).1).const_mul _
      · exact integrable_finset_sum _ fun d hd => integrable_finset_sum _ fun u hu =>
          ((hterm n hn d hd u).1).const_mul _
    rw [key]
    congr 1
    unfold Jcombo
    have h4 : (4 * N) ≠ 0 := by have := NeZero.pos N; positivity
    rw [Finset.sum_comm' (t' := (4 * N).divisors) (s' := fun d => (4 * N / d).divisors)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_mul]
      congr 1
      simp only [wLocal, innerSum, coef]
      push_cast
      rw [Finset.mul_sum]
      try (refine Finset.sum_congr rfl fun n hn => ?_; push_cast; try ring)
    · intro n d
      simp only [Nat.mem_divisors]
      have hdiv : ∀ a : ℕ, a ∣ 4 * N → 4 * N / a ≠ 0 := fun a ha =>
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h4) ha)
          (Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero h4))).ne'
      constructor
      · rintro ⟨⟨hn, -⟩, hd, -⟩
        have hnd : n * d ∣ 4 * N := Nat.mul_dvd_of_dvd_div hn hd
        have hdn : d * n ∣ 4 * N := by rwa [mul_comm]
        have hd4 : d ∣ 4 * N := (dvd_mul_left d n).trans hnd
        exact ⟨⟨Nat.dvd_div_of_mul_dvd hdn, hdiv d hd4⟩, hd4, h4⟩
      · rintro ⟨⟨hn, -⟩, hd, -⟩
        have hdn : d * n ∣ 4 * N := Nat.mul_dvd_of_dvd_div hd hn
        have hnd : n * d ∣ 4 * N := by rwa [mul_comm]
        have hn4 : n ∣ 4 * N := (dvd_mul_left n d).trans hdn
        exact ⟨⟨hn4, h4⟩, Nat.dvd_div_of_mul_dvd hnd, hdiv n hn4⟩

end DirichletWeylBound.POS.Unit.Xi
