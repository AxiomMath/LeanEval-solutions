module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ProjectedLiftExpDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.OrbitUnfolding
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaNilpotentCusp
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaEffectiveOrbits
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourceCovariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorDecomposition

set_option maxSynthPendingDepth 3

/-!
# The `Γ(N)`-action on the projected lattice index set

`Idx N = image N × (Fin 3 → ℤ)` carries (for each component `r`) an action of `Γ₀(N)` by
`g • (h, w) = (ρ(g) h, reindex g (h r) w)`, which covers the conjugation action on the physical dual
coordinates `parameter N (rep (h r) + scale w)`.  It descends to the effective principal group
`group N`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ProjectedZeroMode
open MeasureTheory Set UpperHalfPlane CongruenceSubgroup TernaryThetaAffineCoordinates
open TernaryThetaAffineSourceSpace TernaryThetaRectangularDiscriminant
    TernaryThetaRectangularCosetArithmetic
open TernaryThetaAffineSourceAction TernaryThetaAffineSourceDual TernaryThetaAffineSourceCovariance
open TernaryThetaInvariant TernaryTraceZero HyperbolicQuotient TernaryThetaRectangularVectorKernel
open scoped MatrixGroups

variable {N : ℕ} [NeZero N]

lemma reindex_eq_of_coords {g : Gamma0 N} {s s' : Residues (width N) (period N)} {w w' : Fin 3 → ℤ}
    (hs : s' = act g s)
    (h : representative (width N) (period N) s' + scale (width N) (period N) w' =
      action g (representative (width N) (period N) s + scale (width N) (period N) w)) :
    w' = reindex g s w := by
  subst hs
  have h2 := reindex_coordinates g s w
  exact TernaryThetaRectangularVectorDecomposition.scale_injective (width N) (period N)
    (add_left_cancel (h.trans h2.symm))

lemma reindex_one (s : Residues (width N) (period N)) (w : Fin 3 → ℤ) :
    reindex (1 : Gamma0 N) s w = w := by
  symm
  refine reindex_eq_of_coords (act_one N s).symm ?_
  rw [action_one]

lemma reindex_mul' (g1 g2 : Gamma0 N) (s : Residues (width N) (period N)) (w : Fin 3 → ℤ) :
    reindex (g1 * g2) s w = reindex g1 (act g2 s) (reindex g2 s w) := by
  symm
  refine reindex_eq_of_coords (act_mul g1 g2 s).symm ?_
  rw [reindex_coordinates, reindex_coordinates, action_mul]

/-- The `Γ₀(N)`-action on the index set, for a fixed component `r`. -/
def smulG0 (r : Residues (width N) (period N)) (g : Gamma0 N) (i : image N × (Fin 3 → ℤ)) :
    image N × (Fin 3 → ℤ) :=
  (⟨representation N g * i.1.1, Subgroup.mul_mem _ ⟨g, rfl⟩ i.1.2⟩, reindex g (i.1.1 r) i.2)

/-- Dual integral coordinates of the lattice point `i`. -/
def coord (r : Residues (width N) (period N)) (i : image N × (Fin 3 → ℤ)) : Fin 3 → ℤ :=
  representative (width N) (period N) (i.1.1 r) + scale (width N) (period N) i.2

lemma coord_smulG0 (r : Residues (width N) (period N)) (g : Gamma0 N) (i : image N × (Fin 3 → ℤ)) :
    coord r (smulG0 r g i) = action g (coord r i) :=
  reindex_coordinates g (i.1.1 r) i.2

lemma smulG0_one (r : Residues (width N) (period N)) (i : image N × (Fin 3 → ℤ)) :
    smulG0 r (1 : Gamma0 N) i = i := by
  refine Prod.ext (Subtype.ext ?_) (reindex_one _ _)
  simp [smulG0]

lemma smulG0_mul (r : Residues (width N) (period N)) (g1 g2 : Gamma0 N) (i : image N × (Fin 3 → ℤ))
    :
    smulG0 r (g1 * g2) i = smulG0 r g1 (smulG0 r g2 i) := by
  refine Prod.ext (Subtype.ext ?_) (reindex_mul' g1 g2 _ _)
  simp [smulG0, mul_assoc]

/-- Permutation of the index set by an element of `Γ₀(N)`. -/
def idxPerm (r : Residues (width N) (period N)) : Gamma0 N →* Equiv.Perm (image N × (Fin 3 → ℤ))
    where
  toFun g :=
    { toFun := smulG0 r g
      invFun := smulG0 r g⁻¹
      left_inv := fun i => by rw [← smulG0_mul, inv_mul_cancel, smulG0_one]
      right_inv := fun i => by rw [← smulG0_mul, mul_inv_cancel, smulG0_one] }
  map_one' := Equiv.ext (smulG0_one r)
  map_mul' g h := Equiv.ext (smulG0_mul r g h)

/-- `Γ(N) ≤ Γ₀(N)` as a homomorphism. -/
def toG0 (N : ℕ) : Gamma N →* Gamma0 N :=
  Subgroup.inclusion (fun a ha => (Gamma_mem.mp ha).2.2.1)

@[simp] lemma toG0_val (a : Gamma N) : (toG0 N a).val = a.val := rfl

lemma action_of_neg_one (g : Gamma0 N) (hg : g.val = -1) (v : Fin 3 → ℤ) : action g v = v := by
  have h10 : g.val 1 0 = 0 := by simp [hg]
  funext i
  fin_cases i <;> simp [action, TernaryThetaAffineSourceLattice.lower, hg] <;> ring_nf

lemma smulG0_of_neg_one (r : Residues (width N) (period N)) (g : Gamma0 N) (hg : g.val = -1)
    (i : image N × (Fin 3 → ℤ)) : smulG0 r g i = i := by
  have hact : ∀ s, act g s = s := fun s => by
    rw [act, action_of_neg_one g hg, residue_representative]
  have hrep : representation N g = 1 := Equiv.ext hact
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp [smulG0, hrep]
  · symm
    refine reindex_eq_of_coords (hact _).symm ?_
    rw [action_of_neg_one g hg]

lemma idxPerm_ker (r : Residues (width N) (period N)) :
    (TernaryThetaEffectiveOrbits.projection N).ker ≤ ((idxPerm r).comp (toG0 N)).ker := by
  intro a ha
  have hh : effectiveProjection a.val = 1 := congrArg Subtype.val ha
  obtain h | h := (effectiveProjection_eq_one_iff a.val).mp hh
  · have : a = 1 := Subtype.ext h
    simp [this]
  · refine MonoidHom.mem_ker.mpr (Equiv.ext fun i => ?_)
    exact smulG0_of_neg_one r (toG0 N a) h i

/-- The descended homomorphism `group N →* Perm (Idx N)`. -/
def idxHom (r : Residues (width N) (period N)) :
    TernaryThetaPrincipalDomain.group N →* Equiv.Perm (image N × (Fin 3 → ℤ)) :=
  (TernaryThetaEffectiveOrbits.projection N).liftOfSurjective
    (TernaryThetaEffectiveOrbits.projection_surjective N) ⟨(idxPerm r).comp (toG0 N), idxPerm_ker r⟩

lemma idxHom_projection (r : Residues (width N) (period N)) (a : Gamma N) :
    idxHom r (TernaryThetaEffectiveOrbits.projection N a) = idxPerm r (toG0 N a) := by
  simp [idxHom, MonoidHom.liftOfSurjective]

/-- The index set `Idx N` with the `group N`-action attached to the component `r`. -/
def IdxR (N : ℕ) [NeZero N] (_r : Residues (width N) (period N)) : Type := image N × (Fin 3 → ℤ)

instance (r : Residues (width N) (period N)) :
    MulAction (TernaryThetaPrincipalDomain.group N) (IdxR N r) :=
  MulAction.compHom (image N × (Fin 3 → ℤ)) (idxHom r)

/-- Underlying pair of an element of `IdxR`. -/
def IdxR.val {r : Residues (width N) (period N)} (i : IdxR N r) : image N × (Fin 3 → ℤ) := i

lemma smul_projection (r : Residues (width N) (period N)) (a : Gamma N) (i : IdxR N r) :
    ((TernaryThetaEffectiveOrbits.projection N a) • i).val = smulG0 r (toG0 N a) i.val := by
  change (idxHom r (TernaryThetaEffectiveOrbits.projection N a)) i.val = _
  rw [idxHom_projection]
  rfl

/-! ### The weight family -/

open ProjectedLiftExpDecay TernaryThetaSelectedDilation

/-- Polynomial weight times Gaussian, in the physical dual coordinates. -/
def Phi (b : Bool) (v : ℝ) (z : ℍ) (q : Fin 3 → ℝ) : ℝ := wt b z q * Eg v z q

lemma Phi_action (b : Bool) (v : ℝ) (a : SL(2,ℤ)) (z : ℍ) (q : Fin 3 → ℝ) :
    Phi b v (a • z) (conjugate (realMatrix a) q) = Phi b v z q := by
  rw [← realMatrix_smul]
  unfold Phi wt Eg
  rw [TernaryThetaMajorant.invariant, TernaryThetaOddSchwartz.negative_invariant]

lemma Phi_param_eq (b : Bool) (v : ℝ) (s : Residues (width N) (period N)) (w : Fin 3 → ℤ) (z : ℍ) :
    Phi b v z (parameter N (representative (width N) (period N) s + scale (width N) (period N) w)) =
      wt b (halfSource z) (point (width N) (period N) s w) *
        Eg v (halfSource z) (point (width N) (period N) s w) := by
  have h1 : parameter N (representative (width N) (period N) s + scale (width N) (period N) w) =
      dilateVector (point (width N) (period N) s w) := rfl
  have hw : ∀ p : Fin 3 → ℝ, wt b z (dilateVector p) = wt b (halfSource z) p := fun p => by
    unfold wt
    split_ifs
    · exact negative_dilate z p
    · rfl
  have hE : ∀ p : Fin 3 → ℝ, Eg v z (dilateVector p) = Eg v (halfSource z) p := fun p => by
    unfold Eg
    rw [majorant_dilate]
  unfold Phi
  rw [h1, hw, hE]

lemma wperiod_eq (b : Bool) (F : ℍ → ℂ) (s : Residues (width N) (period N)) (w : Fin 3 → ℤ) (v : ℝ)
    :
    wperiod b F N s w v = ∫ z in TernaryThetaPrincipalDomain.domain N,
      star (F z) * ((Phi b v z (parameter N (representative (width N) (period N) s + scale (width
          N) (period N) w)) : ℝ) : ℂ) := by
  unfold wperiod
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  rw [Phi_param_eq]

lemma Phi_zero (b : Bool) (v : ℝ) (z : ℍ) : Phi b v z 0 = if b then 0 else 1 := by
  unfold Phi wt Eg
  cases b <;> simp [TernaryThetaOddSchwartz.negative_formula,
      TernaryThetaCoordinates.majorant_coordinates]

/-- The lattice points with `Q = 0` and nonzero physical vector. -/
def Good (r : Residues (width N) (period N)) (i : image N × (Fin 3 → ℤ)) : Prop :=
  quadratic (parameter N (coord r i)) = 0 ∧ parameter N (coord r i) ≠ 0

open Classical in
/-- The weight family indexed by good lattice points (zero elsewhere). -/
def aFam (b : Bool) (v : ℝ) (r : Residues (width N) (period N)) (i : IdxR N r) (z : ℍ) : ℂ :=
  if Good r i.val then ((Phi b v z (parameter N (coord r i.val)) : ℝ) : ℂ) else 0

lemma good_smul (r : Residues (width N) (period N)) (g : Gamma0 N) (i : image N × (Fin 3 → ℤ)) :
    Good r (smulG0 r g i) ↔ Good r i := by
  unfold Good
  rw [coord_smulG0, parameter_action, quadratic_conjugate]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h h0
    apply h
    rw [h0]
    funext j
    fin_cases j <;> simp [conjugate]
  · intro h h0
    apply h
    exact TernaryThetaNilpotentCusp.conjugate_injective (realMatrix g.val)
      (by rw [h0]; funext j; fin_cases j <;> simp [conjugate])

lemma aFam_smul (b : Bool) (v : ℝ) (r : Residues (width N) (period N))
    (g : TernaryThetaPrincipalDomain.group N) (i : IdxR N r) (z : ℍ) :
    aFam b v r (g • i) (g • z) = aFam b v r i z := by
  obtain ⟨a, rfl⟩ := TernaryThetaEffectiveOrbits.projection_surjective N g
  have hz : (TernaryThetaEffectiveOrbits.projection N a) • z = a.val • z := rfl
  have hi := smul_projection r a i
  unfold aFam
  rw [hz]
  have hg : Good r ((TernaryThetaEffectiveOrbits.projection N a • i).val) ↔ Good r i.val := by
    rw [hi]; exact good_smul r (toG0 N a) i.val
  by_cases h : Good r i.val
  · rw [if_pos (hg.mpr h), if_pos h, hi, coord_smulG0, parameter_action]
    have := Phi_action b v a.val z (parameter N (coord r i.val))
    simpa using this
  · rw [if_neg (fun h' => h (hg.mp h')), if_neg h]

end DirichletWeylBound.ProjectedZeroMode
