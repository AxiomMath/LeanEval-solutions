module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeTau
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ReflectionKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourceSpace

set_option maxSynthPendingDepth 3

/-!
# POS-U API (U1, U2): the unit scalings and the projector `projectU` (BLUEPRINT-POS-R7 §5)

* U1: `σ_a` is an isometry of the discriminant form: it preserves `sPhase`/`tPhase`
  (`sPhase_unitAct`, `tPhase_unitAct`, **sorried leaves**) hence commutes with the Weil `S`, `T`.
* U2: `imageU`/`projectU` API: membership, idempotence, self-adjointness, fixing `residueIndex` (proved),
  `S_projectU`, `T_projectU` (proved from the U1 leaves by closure induction), and the sorried leaves
  `reflection_projectU`; `tauHecke_projectU` proved.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit

open UpperHalfPlane TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
  TernaryThetaRectangularVectorPhase TernaryThetaRectangularVectorTranslation TernaryThetaPolar
  TernaryThetaRectangularDual TernaryThetaRectangularCosetArithmetic TernaryThetaRectangularVectorKernel TernaryTraceZero

variable (N : ℕ) [NeZero N]

/-! ### U1: invariance under `unitAct` -/

/-- Integer lift of `unitAct a r`: `(r₀, ã r₁, ã⁻¹ r₂)` for the representatives. -/
def unitRep (a : (ZMod (period N))ˣ) (r : Residues (width N) (period N)) : Fin 3 → ℤ :=
  ![representative (width N) (period N) r 0,
    (((a : ZMod (period N)).val : ℕ) : ℤ) * representative (width N) (period N) r 1,
    ((((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)).val : ℕ) : ℤ) * representative (width N) (period N) r 2]

lemma residue_unitRep (a : (ZMod (period N))ˣ) (r : Residues (width N) (period N)) :
    residue (width N) (period N) (unitRep N a r) = unitAct N a r := by
  obtain ⟨r₀, r₁, r₂⟩ := r
  simp [residue, unitRep, representative, unitAct, ZMod.natCast_zmod_val]

lemma unit_mul_exists (a : (ZMod (period N))ˣ) :
    ∃ k : ℤ, (((a : ZMod (period N)).val : ℕ) : ℤ) *
      ((((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)).val : ℕ) : ℤ) = 1 + (period N : ℤ) * k := by
  have h : (((((a : ZMod (period N)).val : ℕ) : ℤ) *
      ((((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)).val : ℕ) : ℤ) : ℤ) : ZMod (period N)) =
      ((1 : ℤ) : ZMod (period N)) := by
    simp [ZMod.natCast_zmod_val]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by linarith⟩

lemma polar_unitRep (a : (ZMod (period N))ˣ) (r s : Residues (width N) (period N)) :
    ∃ m : ℤ, polar (parameter (width N) (period N) (unitRep N a r)) (parameter (width N) (period N) (unitRep N a s))
      - polar (parameter (width N) (period N) (representative (width N) (period N) r))
        (parameter (width N) (period N) (representative (width N) (period N) s)) = (m : ℚ) := by
  obtain ⟨k, hk⟩ := unit_mul_exists N a
  have hP : ((period N : ℕ) : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne (period N)
  refine ⟨k * (representative (width N) (period N) r 1 * representative (width N) (period N) s 2 +
    representative (width N) (period N) r 2 * representative (width N) (period N) s 1), ?_⟩
  rw [polar_parameter, polar_parameter]
  simp only [unitRep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hk' : ((((a : ZMod (period N)).val : ℕ) : ℚ)) * (((((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)).val : ℕ) : ℚ))
      = 1 + (period N : ℚ) * k := by exact_mod_cast hk
  push_cast
  have hPi : (period N : ℚ) * (period N : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hP
  linear_combination ((representative (width N) (period N) r 1 * representative (width N) (period N) s 2 +
    representative (width N) (period N) r 2 * representative (width N) (period N) s 1) * (period N : ℚ)⁻¹) * hk' +
    (k * (representative (width N) (period N) r 1 * representative (width N) (period N) s 2 +
    representative (width N) (period N) r 2 * representative (width N) (period N) s 1)) * hPi

/-- **(U1)** `σ_a` preserves the Weil pairing phase `sPhase` (`polar` changes by an integer;
R7 §9: `polar(rep r, rep s) = 2 r₀s₀/(16N²) + (r₁s₂ + r₂s₁)/(4N)`). -/
theorem sPhase_unitAct (a : (ZMod (period N))ˣ) (r s : Residues (width N) (period N)) :
    sPhase (width N) (period N) (unitAct N a r) (unitAct N a s) = sPhase (width N) (period N) r s := by
  unfold sPhase
  apply TernaryThetaCosetTranslation.e_eq_of_integral_sub
  rw [polar_realParameter, polar_realParameter]
  obtain ⟨m₁, h₁⟩ := polar_residue_integral (width N) (period N)
    (representative (width N) (period N) (unitAct N a r)) (unitRep N a r)
    (representative (width N) (period N) (unitAct N a s)) (unitRep N a s)
    (by rw [residue_representative, residue_unitRep]) (by rw [residue_representative, residue_unitRep])
  obtain ⟨m₂, h₂⟩ := polar_unitRep N a r s
  refine ⟨m₁ + m₂, ?_⟩
  rw [← Rat.cast_sub, show ((m₁ + m₂ : ℤ) : ℝ) = (((m₁ + m₂ : ℤ) : ℚ) : ℝ) by norm_cast,
    Rat.cast_inj]
  push_cast
  linarith

/-- **(U1)** `σ_a` preserves the quadratic phase `tPhase` (`Q = A² + BC` changes by an integer). -/
theorem tPhase_unitAct (a : (ZMod (period N))ˣ) (r : Residues (width N) (period N)) :
    tPhase (width N) (period N) (unitAct N a r) = tPhase (width N) (period N) r := by
  unfold tPhase
  apply TernaryThetaCosetTranslation.e_eq_of_integral_sub
  rw [quadratic_realParameter, quadratic_realParameter]
  obtain ⟨m₁, h₁⟩ := quadratic_residue_integral (width N) (period N)
    (representative (width N) (period N) (unitAct N a r)) (unitRep N a r)
    (by rw [residue_representative, residue_unitRep])
  obtain ⟨k, hk⟩ := unit_mul_exists N a
  have hP : ((period N : ℕ) : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne (period N)
  have hk' : ((((a : ZMod (period N)).val : ℕ) : ℚ)) * (((((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)).val : ℕ) : ℚ))
      = 1 + (period N : ℚ) * k := by exact_mod_cast hk
  have h₂ : quadratic (parameter (width N) (period N) (unitRep N a r)) -
      quadratic (parameter (width N) (period N) (representative (width N) (period N) r)) =
      ((k * (representative (width N) (period N) r 1 * representative (width N) (period N) r 2) : ℤ) : ℚ) := by
    rw [quadratic_parameter, quadratic_parameter]
    simp only [unitRep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    have hPi : (period N : ℚ) * (period N : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hP
    linear_combination ((representative (width N) (period N) r 1 * representative (width N) (period N) r 2) * (period N : ℚ)⁻¹) * hk' +
      (k * (representative (width N) (period N) r 1 * representative (width N) (period N) r 2)) * hPi
  refine ⟨m₁ + k * (representative (width N) (period N) r 1 * representative (width N) (period N) r 2), ?_⟩
  rw [← Rat.cast_sub, show ((m₁ + k * (representative (width N) (period N) r 1 *
      representative (width N) (period N) r 2) : ℤ) : ℝ) = (((m₁ + k * (representative (width N) (period N) r 1 *
      representative (width N) (period N) r 2) : ℤ) : ℚ) : ℝ) by norm_cast, Rat.cast_inj]
  push_cast at h₂ ⊢
  linarith

/-- `σ_a` fixes the Kohnen coset `residueIndex = (·, 0, 0)`. -/
theorem unitAct_residueIndex (a : (ZMod (period N))ˣ) :
    unitAct N a (TernaryThetaAffineIndex.residueIndex N) = TernaryThetaAffineIndex.residueIndex N := by
  simp [unitAct, TernaryThetaAffineIndex.residueIndex, TernaryThetaRamifiedVectorComponents.index]

/-- `σ_a` commutes with the Weil `S` (on the pull-back by `σ_a`). -/
theorem S_pull_unitAct (a : (ZMod (period N))ˣ) (U : Residues (width N) (period N) → ℂ) :
    TernaryThetaAffineSourceSpace.S N (fun r => U (unitAct N a r)) =
      fun r => TernaryThetaAffineSourceSpace.S N U (unitAct N a r) := by
  funext r
  change ∑ s, sPhase (width N) (period N) r s * U (unitAct N a s) =
    ∑ s, sPhase (width N) (period N) (unitAct N a r) s * U s
  rw [← Equiv.sum_comp (unitAct N a) (fun s => sPhase (width N) (period N) (unitAct N a r) s * U s)]
  exact Finset.sum_congr rfl fun s _ => by rw [sPhase_unitAct]

/-- `σ_a` commutes with the Weil `T`. -/
theorem T_pull_unitAct (a : (ZMod (period N))ˣ) (U : Residues (width N) (period N) → ℂ) :
    TernaryThetaAffineSourceSpace.T N (fun r => U (unitAct N a r)) =
      fun r => TernaryThetaAffineSourceSpace.T N U (unitAct N a r) := by
  funext r
  change tPhase (width N) (period N) r * U (unitAct N a r) = tPhase (width N) (period N) (unitAct N a r) * U (unitAct N a r)
  rw [tPhase_unitAct]

/-! ### U2: the projector -/

/-- Commutation of a linear map with pull-back by a permutation. -/
def CommPull (L : (Residues (width N) (period N) → ℂ) →ₗ[ℂ] (Residues (width N) (period N) → ℂ))
    (h : Equiv.Perm (Residues (width N) (period N))) : Prop :=
  ∀ U, L (fun r => U (h r)) = fun r => L U (h r)

omit [NeZero N] in
theorem commPull_mul (L : (Residues (width N) (period N) → ℂ) →ₗ[ℂ] (Residues (width N) (period N) → ℂ))
    {h₁ h₂ : Equiv.Perm (Residues (width N) (period N))} (H₁ : CommPull N L h₁) (H₂ : CommPull N L h₂) :
    CommPull N L (h₁ * h₂) := by
  intro U
  have := H₂ (fun r => U (h₁ r))
  rw [H₁] at this
  exact this

omit [NeZero N] in
theorem commPull_inv (L : (Residues (width N) (period N) → ℂ) →ₗ[ℂ] (Residues (width N) (period N) → ℂ))
    {h : Equiv.Perm (Residues (width N) (period N))} (H : CommPull N L h) : CommPull N L h⁻¹ := by
  intro U
  have := H (fun r => U (h⁻¹ r))
  have e : (fun r => U (h⁻¹ (h r))) = U := by funext r; simp
  rw [e] at this
  funext r
  rw [this]
  simp

/-- A linear map commuting with the pull-back by all generators of `imageU` commutes with all of `imageU`. -/
theorem commPull_imageU (L : (Residues (width N) (period N) → ℂ) →ₗ[ℂ] (Residues (width N) (period N) → ℂ))
    (hγ : ∀ g : CongruenceSubgroup.Gamma0 N, CommPull N L (TernaryThetaAffineSourceAction.representation N g))
    (hu : ∀ a, CommPull N L (unitAct N a)) (h : imageU N) : CommPull N L h.val := by
  obtain ⟨h, hh⟩ := h
  unfold imageU at hh
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨g, rfl⟩ | ⟨a, rfl⟩
    · exact hγ g
    · exact hu a
  | one => intro U; rfl
  | mul x y _ _ hx hy => exact commPull_mul N L hx hy
  | inv x _ hx => exact commPull_inv N L hx

/-- `projectU` is the projector onto `imageU`-invariant vectors. -/
theorem projectU_mem (U : Residues (width N) (period N) → ℂ) :
    projectU N U ∈ FinitePermutationProjector.fixed (imageU N) :=
  FinitePermutationProjector.project_mem_fixed (imageU N) U

theorem projectU_idempotent (U : Residues (width N) (period N) → ℂ) :
    projectU N (projectU N U) = projectU N U :=
  FinitePermutationProjector.project_idempotent (imageU N) U

theorem projectU_self_adjoint (U V : Residues (width N) (period N) → ℂ) :
    FinitePermutationProjector.gram (projectU N U) V = FinitePermutationProjector.gram U (projectU N V) :=
  FinitePermutationProjector.project_self_adjoint (imageU N) U V

/-- Every element of `imageU` fixes `residueIndex`. -/
theorem imageU_fixes_residueIndex (h : imageU N) :
    h.val (TernaryThetaAffineIndex.residueIndex N) = TernaryThetaAffineIndex.residueIndex N := by
  obtain ⟨h, hh⟩ := h
  unfold imageU at hh
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨g, rfl⟩ | ⟨a, rfl⟩
    · exact TernaryThetaAffineSourceAction.affine_index_fixed g
    · exact unitAct_residueIndex N a
  | one => rfl
  | mul x y _ _ hx hy => simp only [Equiv.Perm.mul_apply, hy, hx]
  | inv x _ hx => 
    have := hx
    conv_lhs => rw [← this]
    simp

/-- `projectU` does not change the `residueIndex` coordinate. -/
theorem projectU_affine (U : Residues (width N) (period N) → ℂ) :
    projectU N U (TernaryThetaAffineIndex.residueIndex N) = U (TernaryThetaAffineIndex.residueIndex N) :=
  FinitePermutationProjector.project_fixed_coordinate (imageU N) _ (imageU_fixes_residueIndex N) U

theorem S_projectU (U : Residues (width N) (period N) → ℂ) :
    TernaryThetaAffineSourceSpace.S N (projectU N U) = projectU N (TernaryThetaAffineSourceSpace.S N U) := by
  refine FinitePermutationProjector.commute (imageU N) (TernaryThetaAffineSourceSpace.S N) ?_ U
  exact commPull_imageU N _ (fun g U => TernaryThetaAffineSourcePhases.transform_pull g U)
    (fun a U => S_pull_unitAct N a U)

theorem T_projectU (U : Residues (width N) (period N) → ℂ) :
    TernaryThetaAffineSourceSpace.T N (projectU N U) = projectU N (TernaryThetaAffineSourceSpace.T N U) := by
  refine FinitePermutationProjector.commute (imageU N) (TernaryThetaAffineSourceSpace.T N) ?_ U
  exact commPull_imageU N _ (fun g U => TernaryThetaAffineSourcePhases.T_pull g U)
    (fun a U => T_pull_unitAct N a U)

/-- `projectU` commutes with pull-back by any permutation commuting with all of `imageU`. -/
theorem projectU_commPull_of_commute (s : Equiv.Perm (Residues (width N) (period N)))
    (hs : ∀ k : imageU N, ∀ r, s (k.val r) = k.val (s r)) : CommPull N (projectU N) s := by
  intro U
  funext r
  change FinitePermutationProjector.project (imageU N) (fun r => U (s r)) r =
    FinitePermutationProjector.project (imageU N) U (s r)
  simp only [FinitePermutationProjector.project, hs]

/-- A permutation commuting with the generators of `imageU` commutes with all of `imageU`. -/
theorem commute_imageU (s : Equiv.Perm (Residues (width N) (period N)))
    (hγ : ∀ (g : CongruenceSubgroup.Gamma0 N) r,
      s (TernaryThetaAffineSourceAction.representation N g r) =
        TernaryThetaAffineSourceAction.representation N g (s r))
    (hu : ∀ a r, s (unitAct N a r) = unitAct N a (s r)) :
    ∀ k : imageU N, ∀ r, s (k.val r) = k.val (s r) := by
  have key : ∀ k : Equiv.Perm (Residues (width N) (period N)), k ∈ imageU N →
      ∀ r, s (k r) = k (s r) := by
    intro k hk
    unfold imageU at hk
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨g, rfl⟩ | ⟨a, rfl⟩
      · exact hγ g
      · exact hu a
    | one => intro r; rfl
    | mul x y _ _ hx hy => intro r; simp only [Equiv.Perm.mul_apply, hy, hx]
    | inv x _ hx =>
      intro r
      have := hx (x⁻¹ r)
      simp at this
      rw [this]
      simp
  exact fun k r => key k.val k.property r

/-- `projectU` commutes with pull-back by any element of `imageU`. -/
theorem projectU_commPull_mem (k : Equiv.Perm (Residues (width N) (period N))) (hk : k ∈ imageU N) :
    CommPull N (projectU N) k := by
  intro U
  funext r
  change FinitePermutationProjector.project (imageU N) (fun r => U (k r)) r =
    FinitePermutationProjector.project (imageU N) U (k r)
  rw [FinitePermutationProjector.project_pull (imageU N) U ⟨k, hk⟩]
  exact (FinitePermutationProjector.project_apply_perm (imageU N) U ⟨k, hk⟩ r).symm

lemma unitAct_mem (a : (ZMod (period N))ˣ) : unitAct N a ∈ imageU N :=
  Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)

/-- `FullThetaPrimeResidue.delta` is the unit scaling by `p⁻¹`. -/
lemma delta_eq_unitAct (p : ℕ) (h : p.Coprime (2 * N)) :
    FullThetaPrimeResidue.delta p N h =
      unitAct N (ZMod.unitOfCoprime p (FullThetaPrimeScalar.good_second p N h))⁻¹ := by
  ext r <;> simp [FullThetaPrimeResidue.delta, unitAct, FullThetaPrimeScalar.unitMul]

lemma scalar_commute (p : ℕ) (h : p.Coprime (2 * N)) :
    ∀ k : imageU N, ∀ r, FullThetaPrimeScalar.scalar p N h (k.val r) =
      k.val (FullThetaPrimeScalar.scalar p N h r) := by
  refine commute_imageU N _ (fun g r => FullThetaPrimeScalar.scalar_act p N h g r) ?_
  intro a r
  obtain ⟨r₀, r₁, r₂⟩ := r
  simp only [FullThetaPrimeScalar.scalar_formula, unitAct, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
  constructor <;> ring

theorem tauHecke_projectU (p : ℕ) [Fact p.Prime] (h : p.Coprime (2 * N)) (b : Bool)
    (A : Equiv.VecFun N) (r : Residues (width N) (period N)) (τ : ℍ) :
    Equiv.tauHecke p N h b (fun s τ => projectU N (fun s' => A s' τ) s) r τ =
      projectU N (fun s' => Equiv.tauHecke p N h b A s' τ) r := by
  have hδ : CommPull N (projectU N) (FullThetaPrimeResidue.delta p N h) := by
    rw [delta_eq_unitAct]; exact projectU_commPull_mem N _ (unitAct_mem N _)
  have hσ : CommPull N (projectU N) (FullThetaPrimeScalar.scalar p N h) :=
    projectU_commPull_of_commute N _ (scalar_commute N p h)
  have hσ' := commPull_inv N _ hσ
  have hc : ∀ c : Equiv.Coset p, CommPull N (projectU N) (Equiv.Coset.permEquiv p N h c) := by
    intro c
    cases c with
    | dil => exact commPull_mul N _ (h₁ := (FullThetaPrimeScalar.scalar p N h)⁻¹) hσ' hδ
    | shift _ => exact commPull_mul N _ (h₁ := FullThetaPrimeScalar.scalar p N h) hσ hδ
    | twist _ => exact hδ
  have e : (fun s' => Equiv.tauHecke p N h b A s' τ) =
      ∑ c : Equiv.Coset p, Equiv.Coset.coeff p b c •
        (fun s' => A (Equiv.Coset.perm p N h c s') (Equiv.Coset.point p N c τ)) := by
    funext s'
    simp [Equiv.tauHecke]
  rw [e, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  unfold Equiv.tauHecke
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  exact (congrFun (hc c (fun s => A s (Equiv.Coset.point p N c τ))) r).symm

/-- **(U2, leaf)** `projectU` commutes with the reflection permutation `resRefl` (negate the first coordinate):
`σ_a` commutes with it, and the `Γ₀(N)`-image is normalised by it. -/
theorem reflection_projectU (U : Residues (width N) (period N) → ℂ) :
    projectU N (fun r => U (POS.resRefl N r)) = fun r => projectU N U (POS.resRefl N r) := by
  let π : Equiv.Perm (Residues (width N) (period N)) :=
    Function.Involutive.toPerm (POS.resRefl N) (POS.resRefl_involutive N)
  have hππ : π * π = 1 := Equiv.ext fun s => POS.resRefl_involutive N s
  have hconj : ∀ h ∈ imageU N, π * h * π ∈ imageU N := by
    intro h hh
    unfold imageU at hh ⊢
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨g, rfl⟩ | ⟨a, rfl⟩
      · apply Subgroup.subset_closure
        refine Or.inl ⟨POS.gammaRefl g, ?_⟩
        refine Equiv.ext fun s => ?_
        have h := POS.act_gammaRefl g (POS.resRefl N s)
        rw [POS.resRefl_involutive] at h
        exact h
      · apply Subgroup.subset_closure
        refine Or.inr ⟨a, ?_⟩
        refine Equiv.ext fun s => ?_
        obtain ⟨r₀, r₁, r₂⟩ := s
        simp [π, Function.Involutive.toPerm, POS.resRefl, unitAct]
    | one => simpa [mul_assoc, hππ] using (Subgroup.one_mem _)
    | mul x y _ _ hx hy =>
      have : π * (x * y) * π = (π * x * π) * (π * y * π) := by
        calc π * (x * y) * π = π * x * (π * π) * y * π := by simp only [hππ, mul_one, mul_assoc]
          _ = _ := by simp only [mul_assoc]
      rw [this]; exact Subgroup.mul_mem _ hx hy
    | inv x _ hx =>
      have : π * x⁻¹ * π = (π * x * π)⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev]
        have : π⁻¹ = π := inv_eq_of_mul_eq_one_right hππ
        rw [this, mul_assoc]
      rw [this]; exact Subgroup.inv_mem _ hx
  have this : ∀ h : imageU N, π * (π * h.val * π) * π = h.val := fun h => by
    calc π * (π * h.val * π) * π = (π * π) * h.val * (π * π) := by simp only [mul_assoc]
      _ = h.val := by rw [hππ, one_mul, mul_one]
  let e : imageU N ≃ imageU N :=
    { toFun := fun h => ⟨π * h.val * π, hconj _ h.2⟩
      invFun := fun h => ⟨π * h.val * π, hconj _ h.2⟩
      left_inv := fun h => by
        apply Subtype.ext
        simpa [hππ] using this h
      right_inv := fun h => by
        apply Subtype.ext
        simpa [hππ] using this h }
  funext r
  unfold projectU FinitePermutationProjector.linear
  simp only [LinearMap.coe_mk, AddHom.coe_mk, FinitePermutationProjector.project]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp e (fun h : imageU N => U (h.val (POS.resRefl N r))))
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [e, π, Function.Involutive.toPerm, POS.resRefl_involutive]

end DirichletWeylBound.POS.Unit
