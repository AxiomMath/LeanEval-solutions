module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernels
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSourceReflection

set_option maxSynthPendingDepth 3

/-!
# EQ-R1: reflection law for the projected even/odd vector kernels (POS-EQUIV)

With `J z = -conj z` (`ReflectionMatrix.J`) and `π = resRefl N` the involution `(a, b, c) ↦ (-a, b,
c)` of
the refined residue set (negation of the first coordinate), the projected kernels satisfy
`Θ^{even}_r(J z, τ) = Θ^{even}_{π r}(z, τ)` and `Θ^{odd}_r(J z, τ) = Θ^{odd}_{π r}(z, τ)`.

Math (notes/POS-EQUIV.md §3): `halfSource (J • z) = J • halfSource z`; for the rectangular raw
kernels the
integer reindexing `w ↦ w'` with `rep (π s) + scale w' = σ (rep s + scale w)`, `σ = (-·, ·, ·)`, is
a
bijection of `ℤ³` (as in `TernaryThetaSourceReflection.reindex`); the Gaussian is `σ`-invariant for
`J z`, and the
odd polynomial factor (linear in the first coordinate) changes sign. This gives the unprojected
statement
`Θ^{raw}_s(J z) = ± Θ^{raw}_{π s}(z)`. Finally `project N` commutes with `π` because `π` normalises
the finite
source image `image N` (conjugation by `diag(-1, 1)` preserves `Γ₀(N)`: `[[a,b],[c,d]] ↦
[[a,-b],[-c,d]]`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
    ReflectionMatrix
open TernaryThetaRectangularCosetArithmetic

/-- The reflection permutation of the refined residue set: negate the first coordinate. -/
def resRefl (N : ℕ) : Residues (width N) (period N) → Residues (width N) (period N) :=
  fun r => (-r.1, r.2.1, r.2.2)

theorem resRefl_involutive (N : ℕ) (r : Residues (width N) (period N)) :
    resRefl N (resRefl N r) = r := by
  simp [resRefl]

open TernaryThetaRectangularCosetArithmetic in
lemma exists_rectShift (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) :
    ∃ k : ℤ, (representative (width N) (period N) s 0 +
      representative (width N) (period N) (resRefl N s) 0) = 2 * ((width N : ℕ) : ℤ) ^ 2 * k := by
  have h : (((representative (width N) (period N) s 0 +
      representative (width N) (period N) (resRefl N s) 0 : ℤ)) : ZMod (2 * (width N) ^ 2)) = 0 :=
          by
    have h1 := congrArg Prod.fst (residue_representative (width N) (period N) s)
    have h2 := congrArg Prod.fst (residue_representative (width N) (period N) (resRefl N s))
    simp only [residue, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1 h2
    push_cast
    rw [h1, h2]; simp [resRefl]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  exact ⟨k, by simpa using hk⟩

/-- The integer shift in the reflected reindexing. -/
def rectShift (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) : ℤ :=
  (exists_rectShift N s).choose

/-- Integer reindexing of the rectangular lattice induced by the reflection. -/
def rectReindex (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ)
    where
  toFun w := ![-w 0 - rectShift N s, w 1, w 2]
  invFun w := ![-w 0 - rectShift N s, w 1, w 2]
  left_inv w := by funext i; fin_cases i <;> simp
  right_inv w := by funext i; fin_cases i <;> simp

open TernaryThetaRectangularVectorKernel TernaryThetaRectangularCosetArithmetic in
lemma rectReindex_term (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ)
    (w : Fin 3 → ℤ) :
    TernaryThetaRectangularEvenKernel.term (width N) (period N) (resRefl N s)
      (TernaryThetaSelectedDilation.halfSource z) τ (rectReindex N s w) =
    TernaryThetaRectangularEvenKernel.term (width N) (period N) s
      (TernaryThetaSelectedDilation.halfSource (J • z)) τ w := by
  have hJ : TernaryThetaSelectedDilation.halfSource (J • z) =
      J • TernaryThetaSelectedDilation.halfSource z := by
    apply UpperHalfPlane.ext
    simp only [TernaryThetaSelectedDilation.halfSource, coe_J_smul, map_mul, map_div₀, map_neg,
      map_one, map_ofNat]
    ring
  have hp : point (width N) (period N) (resRefl N s) (rectReindex N s w) =
      TernaryThetaSourceReflection.sigma (point (width N) (period N) s w) := by
    have hk : representative (width N) (period N) s 0 +
        representative (width N) (period N) (resRefl N s) 0 =
        2 * ((width N : ℕ) : ℤ) ^ 2 * rectShift N s := (exists_rectShift N s).choose_spec
    have h1 : representative (width N) (period N) (resRefl N s) 1 =
        representative (width N) (period N) s 1 := by simp [representative, resRefl]
    have h2 : representative (width N) (period N) (resRefl N s) 2 =
        representative (width N) (period N) s 2 := by simp [representative, resRefl]
    rw [point_eq_shift, point_eq_shift]
    have hk' : (representative (width N) (period N) (resRefl N s) 0 : ℝ) =
        -(representative (width N) (period N) s 0 : ℝ) + 2 * ((width N : ℕ) : ℝ) ^ 2 *
          (rectShift N s : ℝ) := by
      have := congrArg (fun x : ℤ => (x : ℝ)) hk
      push_cast at this ⊢
      linarith
    funext i
    fin_cases i
    · simp [realParameter_formula, TernaryThetaSourceReflection.sigma, rectReindex, hk']
      field_simp
      ring
    · simp [realParameter_formula, TernaryThetaSourceReflection.sigma, rectReindex, h1]
    · simp [realParameter_formula, TernaryThetaSourceReflection.sigma, rectReindex, h2]
  unfold TernaryThetaRectangularEvenKernel.term
  rw [hp, hJ, TernaryThetaSchwartz.gaussian_apply, TernaryThetaSchwartz.gaussian_apply]
  have hss : ∀ p : Fin 3 → ℝ, TernaryThetaSourceReflection.sigma
      (TernaryThetaSourceReflection.sigma p) = p := fun p => by
    funext i; fin_cases i <;> simp [TernaryThetaSourceReflection.sigma]
  have := TernaryThetaSourceReflection.scalar_reflection
    (TernaryThetaSelectedDilation.halfSource z) τ.re τ.im
    (TernaryThetaSourceReflection.sigma (point (width N) (period N) s w))
  rw [hss] at this
  exact this.symm

/-- **EQ-R1a (even, unprojected)**: reflection law of the rectangular even kernel on a half-source.
-/
theorem rect_even_reflection (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) :
    TernaryThetaRectangularEvenKernel.normalized (width N) (period N) s
        (TernaryThetaSelectedDilation.halfSource (J • z)) τ =
      TernaryThetaRectangularEvenKernel.normalized (width N) (period N) (resRefl N s)
        (TernaryThetaSelectedDilation.halfSource z) τ := by
  unfold TernaryThetaRectangularEvenKernel.normalized TernaryThetaRectangularEvenKernel.raw
  congr 1
  rw [← (rectReindex N s).tsum_eq
    (fun w => TernaryThetaRectangularEvenKernel.term (width N) (period N) (resRefl N s)
      (TernaryThetaSelectedDilation.halfSource z) τ w)]
  exact tsum_congr fun w => (rectReindex_term N s z τ w).symm

/-- Integer offset `k` with `rep s 0 + rep (π s) 0 = 2 M² k`. -/
private theorem exists_reflOffset (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) :
    ∃ k : ℤ, representative (width N) (period N) s 0 + representative (width N) (period N) (resRefl
        N s) 0 =
      2 * (width N : ℤ) ^ 2 * k := by
  have h1 := congrArg Prod.fst (residue_representative (width N) (period N) s)
  have h2 := congrArg Prod.fst (residue_representative (width N) (period N) (resRefl N s))
  simp only [residue, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1 h2
  have h : (((representative (width N) (period N) s 0 +
      representative (width N) (period N) (resRefl N s) 0 : ℤ)) : ZMod (2 * (width N) ^ 2)) = 0 :=
          by
    push_cast
    rw [h1, h2]
    simp [resRefl]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  exact ⟨k, by simpa using hk⟩

/-- The integer reindexing for the reflection `π` of the rectangular residues. -/
private def reflReindex (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) : (Fin 3 → ℤ) ≃ (Fin
    3 → ℤ) where
  toFun w := ![-w 0 - (exists_reflOffset N s).choose, w 1, w 2]
  invFun w := ![-w 0 - (exists_reflOffset N s).choose, w 1, w 2]
  left_inv w := by funext i; fin_cases i <;> simp
  right_inv w := by funext i; fin_cases i <;> simp

private theorem point_reflReindex (N : ℕ) [NeZero N] [NeZero (width N)] [NeZero (period N)]
    (s : Residues (width N) (period N)) (w : Fin 3 → ℤ) :
    TernaryThetaRectangularVectorKernel.point (width N) (period N) (resRefl N s) (reflReindex N s
        w) =
      TernaryThetaSourceReflection.sigma
        (TernaryThetaRectangularVectorKernel.point (width N) (period N) s w) := by
  have hk := (exists_reflOffset N s).choose_spec
  set k := (exists_reflOffset N s).choose
  have hM : (width N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have hk' : ((representative (width N) (period N) s 0 : ℤ) : ℝ) +
      (representative (width N) (period N) (resRefl N s) 0 : ℤ) = 2 * (width N : ℝ) ^ 2 * k := by
    exact_mod_cast hk
  have h1 : representative (width N) (period N) (resRefl N s) 1 = representative (width N) (period
      N) s 1 := by
    simp [representative, resRefl]
  have h2 : representative (width N) (period N) (resRefl N s) 2 = representative (width N) (period
      N) s 2 := by
    simp [representative, resRefl]
  rw [TernaryThetaRectangularVectorKernel.point_eq_shift,
      TernaryThetaRectangularVectorKernel.point_eq_shift]
  funext i
  fin_cases i
  · simp only [TernaryThetaRectangularVectorKernel.realParameter_formula,
      TernaryThetaSourceReflection.sigma,
      reflReindex, Equiv.coe_fn_mk]
    simp
    field_simp
    push_cast
    linarith
  · simp [TernaryThetaRectangularVectorKernel.realParameter_formula,
      TernaryThetaSourceReflection.sigma,
      reflReindex, h1]
  · simp [TernaryThetaRectangularVectorKernel.realParameter_formula,
      TernaryThetaSourceReflection.sigma,
      reflReindex, h2]

private theorem halfSource_J (z : ℍ) :
    TernaryThetaSelectedDilation.halfSource (J • z) = J • TernaryThetaSelectedDilation.halfSource z
        := by
  apply UpperHalfPlane.ext
  rw [coe_J_smul]
  simp only [TernaryThetaSelectedDilation.halfSource, coe_J_smul]
  simp [map_div₀, Complex.conj_ofNat]
  ring

/-- **EQ-R1a (odd, unprojected)**: reflection law of the rectangular odd kernel.

The sign is `+1`: the odd polynomial factor `negative z w` is invariant under `(z, w) ↦ (J • z, σ
w)`
(`TernaryThetaOddSchwartz.test_sigma`), so the coset-preserving reflection leaves the kernel
unchanged. -/
theorem rect_odd_reflection (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) (z τ : ℍ) :
    TernaryThetaRectangularVectorKernel.normalized (width N) (period N) s
        (TernaryThetaSelectedDilation.halfSource (J • z)) τ =
      TernaryThetaRectangularVectorKernel.normalized (width N) (period N) (resRefl N s)
        (TernaryThetaSelectedDilation.halfSource z) τ := by
  haveI : NeZero (width N) := ⟨by unfold width; have := NeZero.ne N; omega⟩
  haveI : NeZero (period N) := ⟨by unfold period; have := NeZero.ne N; omega⟩
  unfold TernaryThetaRectangularVectorKernel.normalized TernaryThetaRectangularVectorKernel.raw
  congr 1
  rw [← (reflReindex N s).tsum_eq (fun w => TernaryThetaRectangularVectorKernel.term (width N)
      (period N)
    (resRefl N s) (TernaryThetaSelectedDilation.halfSource z) τ w)]
  refine tsum_congr fun w => ?_
  simp only [TernaryThetaRectangularVectorKernel.term, point_reflReindex, halfSource_J]
  have hs : ∀ x, TernaryThetaSourceReflection.sigma (TernaryThetaSourceReflection.sigma x) = x := by
    intro x; funext i; fin_cases i <;> simp [TernaryThetaSourceReflection.sigma]
  have := TernaryThetaOddSchwartz.test_sigma (TernaryThetaSelectedDilation.halfSource z) τ
    (TernaryThetaSourceReflection.sigma (TernaryThetaRectangularVectorKernel.point (width N)
        (period N) s w))
  rw [hs] at this
  exact this

/-- Conjugation of `SL₂(ℤ)` by `diag(-1, 1)`: `[[a,b],[c,d]] ↦ [[a,-b],[-c,d]]`. -/
def slRefl (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![(g : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(g : Matrix (Fin 2) (Fin 2) ℤ) 0 1;
      -(g : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1], by
    have := g.property
    rw [Matrix.det_fin_two] at this ⊢
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
    linarith⟩

@[simp] lemma slRefl_00 (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (slRefl g) 0 0 = g 0 0 := rfl
@[simp] lemma slRefl_01 (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (slRefl g) 0 1 = -g 0 1 := rfl
@[simp] lemma slRefl_10 (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (slRefl g) 1 0 = -g 1 0 := rfl
@[simp] lemma slRefl_11 (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (slRefl g) 1 1 = g 1 1 := rfl

/-- Conjugation of `Γ₀(N)` by `diag(-1, 1)`. -/
def gammaRefl {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) : CongruenceSubgroup.Gamma0 N :=
  ⟨slRefl g.val, by
    rw [CongruenceSubgroup.Gamma0_mem]
    have := CongruenceSubgroup.Gamma0_mem.mp g.property
    simp [this]⟩

@[simp] lemma gammaRefl_val {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) :
    (gammaRefl g).val = slRefl g.val := rfl

theorem resRefl_residue (N : ℕ) (v : Fin 3 → ℤ) :
    resRefl N (residue (width N) (period N) v) =
      residue (width N) (period N) ![-v 0, v 1, v 2] := by
  simp [resRefl, residue]

theorem act_gammaRefl {N : ℕ} [NeZero N] (g : CongruenceSubgroup.Gamma0 N) (r) :
    TernaryThetaAffineSourceAction.act (gammaRefl g) (resRefl N r) =
      resRefl N (TernaryThetaAffineSourceAction.act g r) := by
  obtain ⟨v, rfl⟩ := residue_surjective (width N) (period N) r
  rw [resRefl_residue, TernaryThetaAffineSourceAction.act_residue,
    TernaryThetaAffineSourceAction.act_residue, resRefl_residue]
  congr 1
  have hc := (TernaryThetaAffineSourceLattice.lower_mul g).symm
  have hl : TernaryThetaAffineSourceLattice.lower (gammaRefl g) =
      -TernaryThetaAffineSourceLattice.lower g := by
    have h1 := TernaryThetaAffineSourceLattice.lower_mul (gammaRefl g)
    have h2 := TernaryThetaAffineSourceLattice.lower_mul g
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    apply mul_left_cancel₀ hN
    rw [h1, mul_neg, h2]
    simp
  funext i
  fin_cases i <;> simp [TernaryThetaAffineSourceDual.action, hl] <;> ring

/-- **EQ-R1b**: the source-invariance projector commutes with the reflection permutation `π`
(`π` normalises the finite image of `Γ₀(N)`: conjugation by `diag(-1,1)`). -/
theorem project_resRefl (N : ℕ) [NeZero N] (U : Residues (width N) (period N) → ℂ) (r) :
    TernaryThetaAffineSourceSpace.project N (fun s => U (resRefl N s)) r =
      TernaryThetaAffineSourceSpace.project N U (resRefl N r) := by
  let H := TernaryThetaAffineSourceSpace.image N
  let π : Equiv.Perm (Residues (width N) (period N)) :=
    Function.Involutive.toPerm (resRefl N) (resRefl_involutive N)
  have hππ : π * π = 1 := Equiv.ext fun s => resRefl_involutive N s
  have hconj : ∀ h : H, π * h.val * π ∈ H := by
    rintro ⟨_, g, rfl⟩
    refine ⟨gammaRefl g, ?_⟩
    refine Equiv.ext fun s => ?_
    have h := act_gammaRefl g (resRefl N s)
    rw [resRefl_involutive] at h
    exact h
  have this : ∀ h : H, π * (π * h.val * π) * π = h.val := fun h => by
    calc π * (π * h.val * π) * π = (π * π) * h.val * (π * π) := by simp only [mul_assoc]
      _ = h.val := by rw [hππ, one_mul, mul_one]
  let e : H ≃ H :=
    { toFun := fun h => ⟨π * h.val * π, hconj h⟩
      invFun := fun h => ⟨π * h.val * π, hconj h⟩
      left_inv := fun h => by
        apply Subtype.ext
        simpa [hππ] using this h
      right_inv := fun h => by
        apply Subtype.ext
        simpa [hππ] using this h }
  unfold TernaryThetaAffineSourceSpace.project FinitePermutationProjector.linear
  simp only [LinearMap.coe_mk, AddHom.coe_mk, FinitePermutationProjector.project]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp e (fun h : H => U (h.val (resRefl N r))))
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [e, π, Function.Involutive.toPerm, resRefl_involutive]

/-- **EQ-R1 (even)**: reflection law of the projected even kernel. -/
theorem even_reflection (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) :
    TernaryThetaAffineProjectedKernels.even N r (J • z) τ =
      TernaryThetaAffineProjectedKernels.even N (resRefl N r) z τ := by
  unfold TernaryThetaAffineProjectedKernels.even
  simp only [rect_even_reflection]
  exact project_resRefl N (fun s => TernaryThetaRectangularEvenKernel.normalized (width N) (period
      N) s
    (TernaryThetaSelectedDilation.halfSource z) τ) r

/-- **EQ-R1 (odd)**: reflection law of the projected odd kernel (sign `+1`). -/
theorem odd_reflection (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) :
    TernaryThetaAffineProjectedKernels.odd N r (J • z) τ =
      TernaryThetaAffineProjectedKernels.odd N (resRefl N r) z τ := by
  unfold TernaryThetaAffineProjectedKernels.odd
  simp only [rect_odd_reflection]
  exact project_resRefl N (fun s => TernaryThetaRectangularVectorKernel.normalized (width N)
      (period N) s
    (TernaryThetaSelectedDilation.halfSource z) τ) r

end DirichletWeylBound.POS
