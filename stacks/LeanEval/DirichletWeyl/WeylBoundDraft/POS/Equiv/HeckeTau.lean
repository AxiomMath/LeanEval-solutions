module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.WeilInvariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFullProjectedThetaPrimeHecke
public import Mathlib.NumberTheory.GaussSum

set_option maxSynthPendingDepth 3

/-!
# POS-EQUIV-T: the `τ`-side Hecke operator `𝒯_p` on vector functions

`𝒯_p` is the finite coset sum
`(𝒯_p A)_r(τ) = Σ_c coeff_c · A_{π_c r}(M_c τ)` over the `p² + p` coset representatives
(`Coset.dil`: `M = diag(p²,1)`, `Coset.shift b`: `M = (1 (4N)²b; 0 p²)`, `Coset.twist k`: `M = (p, k·s; 0, p)`, `k ∈ ℤ/p`),
with residue permutations `π_c ∈ {σ⁻¹δ, σδ, δ}` of `FullThetaPrimeResidue`/`FullThetaPrimeScalar`.  The three
types are exactly the three terms of `FullProjectedThetaPrimeHecke.evenTarget/oddTarget`; the (lattice) twist term
is rewritten as a quadratic Gauss-sum combination of translates (**EQ-T3a′**, sorried), which is what lets `𝒯_p`
be defined on *arbitrary* vector functions.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
open TernaryThetaCosetTranslation TernaryThetaFourierInversion FullThetaPrimeScalar FullThetaPrimeResidue AffinePrimeKernelReindex
  FullThetaPrimeFilter

/-- Vector functions `A : Residues → ℍ → ℂ` (the shape of `shintaniVec` and of `Θ(z,·)`). -/
abbrev VecFun (N : ℕ) : Type := Residues (width N) (period N) → ℍ → ℂ

/-- **Weil law** for parity `b` (the common law of `Θ(z,·)` and `θ*F`): `A(τ+1) = T A(τ)`,
`A(-1/τ) = s_b(τ) S A(τ)`, and `A(τ) ∈ fixed N` (invariance under `Γ₀(N)`-residue action). -/
structure IsWeil (N : ℕ) [NeZero N] (b : Bool) (A : VecFun N) : Prop where
  translate : ∀ τ r, A r (translate τ) = T N (fun s => A s τ) r
  inverted : ∀ τ r, A r (inverted τ) = sFactor N b τ * S N (fun s => A s τ) r
  fixed : ∀ τ, (fun s => A s τ) ∈ fixed N

/-- Horizontal translation `τ ↦ τ + s`. -/
def shiftBy (s : ℝ) (τ : ℍ) : ℍ := ⟨(τ : ℂ) + s, by simpa using τ.im_pos⟩

@[simp] lemma shiftBy_im (s : ℝ) (τ : ℍ) : (shiftBy s τ).im = τ.im := by simp [shiftBy]

/-- The three coset types of the double coset `Γ diag(1,p²) Γ` (the scalar coset has weight `0`). -/
inductive Coset (p : ℕ)
  | dil : Coset p
  | shift (b : ZMod (p ^ 2)) : Coset p
  | twist (k : ZMod p) : Coset p

/-- Equivalence of `Coset p` with the disjoint union of its three index types. -/
def cosetEquiv (p : ℕ) : Coset p ≃ Unit ⊕ ZMod (p ^ 2) ⊕ ZMod p where
  toFun := fun
    | .dil => .inl ()
    | .shift b => .inr (.inl b)
    | .twist k => .inr (.inr k)
  invFun := fun
    | .inl _ => .dil
    | .inr (.inl b) => .shift b
    | .inr (.inr k) => .twist k
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

instance (p : ℕ) [Fact p.Prime] : Fintype (Coset p) := Fintype.ofEquiv _ (cosetEquiv p).symm

lemma sum_coset (p : ℕ) [Fact p.Prime] (f : Coset p → ℂ) :
    ∑ c, f c = f .dil + ∑ b : ZMod (p ^ 2), f (.shift b) + ∑ k : ZMod p, f (.twist k) := by
  rw [← (cosetEquiv p).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [cosetEquiv, add_assoc]

variable (p N : ℕ) [Fact p.Prime] [NeZero N]

/-- Translation amount of the twist coset `k`: `τ ↦ τ + (4N)² k / p`.  (Normalization to be confirmed/adjusted by the
prover of EQ-T3a′: it must make `e((4N)² k Q/p)`, `Q = quadratic (clear N v)/(4N)²`, the phase of `τ ↦ τ + s_k`.) -/
def twistShift (k : ZMod p) : ℝ := (k.val : ℝ) * (4 * (N : ℝ)) ^ 2 / p

/-- `ℂ`-valued quadratic Gauss sum `G_p = Σ_k (k/p) e(k/p)`. -/
def gaussP : ℂ :=
  gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar

/-- Weight of the Gauss-sum translate `k`:  `(k/p) / G_p`, so that `Σ_k twistWeight k · e(k n/p) = (n/p)`. -/
def twistWeight (k : ZMod p) : ℂ := (gaussP p)⁻¹ * ((quadraticChar (ZMod p) k : ℤ) : ℂ)

variable (h : p.Coprime (2 * N))

/-- The point `M_c • τ` of the coset `c`. -/
def Coset.point : Coset p → ℍ → ℍ
  | .dil, τ => up p τ
  | .shift b, τ => target N (p ^ 2) b τ
  | .twist k, τ => shiftBy (twistShift p N k) τ

/-- The residue permutation `π_c` of the coset `c` (`σ⁻¹δ`, `σδ`, `δ`; `FullThetaPrimeResidue`). -/
def Coset.permEquiv : Coset p → Equiv.Perm (Residues (width N) (period N))
  | .dil => (delta p N h).trans (scalar p N h).symm
  | .shift _ => (delta p N h).trans (scalar p N h)
  | .twist _ => delta p N h

/-- `π_c` as a function. -/
def Coset.perm (c : Coset p) (r : Residues (width N) (period N)) : Residues (width N) (period N) :=
  Coset.permEquiv p N h c r

/-- The scalar coefficient of the coset `c` for parity `b` (even: `√p⁻¹ · (1, p⁻¹, G⁻¹χ(k))`, odd: the `p`-powers
are redistributed as in `oddTarget`). -/
def Coset.coeff (b : Bool) : Coset p → ℂ
  | .dil => (Real.sqrt p : ℂ)⁻¹ * (if b then (p : ℂ)⁻¹ else 1)
  | .shift _ => (Real.sqrt p : ℂ)⁻¹ * (if b then 1 else (p : ℂ)⁻¹)
  | .twist k => (Real.sqrt p : ℂ)⁻¹ * twistWeight p k

/-- **The `τ`-side Hecke operator** `𝒯_p` (weight `1/2`, level `N`, `p ∤ 2N`) on vector functions. -/
def tauHecke (b : Bool) (A : VecFun N) (r : Residues (width N) (period N)) (τ : ℍ) : ℂ :=
  ∑ c : Coset p, Coset.coeff p b c * A (Coset.perm p N h c r) (Coset.point p N c τ)

omit [NeZero N] in
/-- Elementary Gauss-sum identity: `Σ_k (k/p)/G_p · e(k m/p) = (m/p)` for odd `p` and every `m : ZMod p`
(both sides vanish for `m = 0`). -/
lemma twistWeight_sum (hp2 : p ≠ 2) (m : ZMod p) :
    ∑ k : ZMod p, twistWeight p k * (ZMod.stdAddChar (k * m) : ℂ) =
      ((quadraticChar (ZMod p) m : ℤ) : ℂ) := by
  have hp : p.Prime := Fact.out
  have hne : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  set χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχ
  have hχa : ∀ a, χ a = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := fun a => rfl
  have hχ1 : χ ≠ 1 := by
    intro h
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hne
    have := congrArg (fun f : MulChar (ZMod p) ℂ => f a) h
    simp only [hχa, ha, MulChar.one_apply a.isUnit] at this
    norm_num at this
  have hψ := ZMod.isPrimitive_stdAddChar p
  have hG : gaussP p ≠ 0 := by
    apply gaussSum_ne_zero_of_nontrivial _ hχ1 hψ
    simp [hp.ne_zero]
  have hχq : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hw : ∀ k, twistWeight p k = (gaussP p)⁻¹ * χ k := fun k => rfl
  simp_rw [hw, mul_assoc, ← Finset.mul_sum]
  by_cases hm : m = 0
  · subst hm
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, quadraticChar_zero]
    rw [MulChar.sum_eq_zero_of_ne_one hχ1]; simp
  · have hu : IsUnit m := Ne.isUnit hm
    have key := gaussSum_mulShift_eq χ ZMod.stdAddChar hu.unit
    have hs : ∑ k : ZMod p, χ k * (ZMod.stdAddChar (k * m) : ℂ) = gaussSum χ (ZMod.stdAddChar.mulShift hu.unit) := by
      simp only [gaussSum, AddChar.mulShift_apply, IsUnit.unit_spec, mul_comm m]
    rw [hs, key, hχq.inv]
    simp only [IsUnit.unit_spec]
    change (gaussP p)⁻¹ * (χ m * gaussP p) = _
    rw [mul_comm (χ m), ← mul_assoc, inv_mul_cancel₀ hG, one_mul]
    rfl

/-- Phase of a horizontal translate on the even Gaussian. -/
lemma gaussian_shiftBy (z τ : ℍ) (s : ℝ) (w : Fin 3 → ℝ) :
    TernaryThetaSchwartz.gaussian z (shiftBy s τ) w =
      Complex.exp (2 * Real.pi * Complex.I * ((s * TernaryTraceZero.quadratic w : ℝ) : ℂ)) *
        TernaryThetaSchwartz.gaussian z τ w := by
  rw [TernaryThetaSchwartz.gaussian_apply, TernaryThetaSchwartz.gaussian_apply]
  simp only [TernaryThetaPartialDerivatives.scalarTerm, TernaryThetaPartialDerivatives.uFactor, shiftBy_im]
  rw [← Complex.exp_add]
  congr 1
  simp [shiftBy]
  push_cast
  ring

/-- Phase of a horizontal translate on the odd test function. -/
lemma test_shiftBy (z τ : ℍ) (s : ℝ) (w : Fin 3 → ℝ) :
    TernaryThetaOddSchwartz.test z (shiftBy s τ) w =
      Complex.exp (2 * Real.pi * Complex.I * ((s * TernaryTraceZero.quadratic w : ℝ) : ℂ)) *
        TernaryThetaOddSchwartz.test z τ w := by
  rw [TernaryThetaOddSchwartz.test_apply, TernaryThetaOddSchwartz.test_apply, mul_left_comm,
    ← TernaryThetaSchwartz.gaussian_apply, ← TernaryThetaSchwartz.gaussian_apply,
    gaussian_shiftBy]

/-- Linearity of `project ∘ sum` over a finite combination of summable families. -/
lemma project_sum_finset {ι : Type*} (S : Finset ι) (c : ι → ℂ) (F : ι → (Fin 3 → ℤ) → ℂ)
    (hF : ∀ i r, Summable (fun v : FullThetaPrimeFiber.Fiber N r => F i v.val))
    (r : Residues (width N) (period N)) :
    TernaryThetaAffineSourceSpace.project N
        (FullThetaPrimeFiber.sum N (fun v => ∑ i ∈ S, c i * F i v)) r =
      ∑ i ∈ S, c i * TernaryThetaAffineSourceSpace.project N (FullThetaPrimeFiber.sum N (F i)) r := by
  have : FullThetaPrimeFiber.sum N (fun v => ∑ i ∈ S, c i * F i v) =
      ∑ i ∈ S, c i • FullThetaPrimeFiber.sum N (F i) := by
    funext r'
    simp only [FullThetaPrimeFiber.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Summable.tsum_finsetSum (fun i _ => (hF i r').mul_left (c i))]
    exact Finset.sum_congr rfl fun i _ => tsum_mul_left
  rw [this, map_sum]
  simp [map_smul]

omit [NeZero N] in
/-- The real phase picked up by the Gaussian lattice term under the twist translate `k`. -/
lemma twistShift_mul_quadratic [NeZero N] (k : ZMod p) (v : Fin 3 → ℤ) :
    twistShift p N k * TernaryTraceZero.quadratic (TernaryThetaAffineSourceDual.parameter N v) =
      (((k.val : ℤ) * TernaryTraceZero.quadratic (FullThetaPrimeDual.clear N v) : ℤ) : ℝ) / p := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hq : TernaryTraceZero.quadratic (TernaryThetaAffineSourceDual.parameter N v) =
      ((TernaryTraceZero.quadratic (FullThetaPrimeDual.clear N v) : ℤ) : ℝ) / (4 * (N : ℝ)) ^ 2 := by
    rw [FullThetaPrimeDual.parameter_eq]
    simp only [TernaryTraceZero.quadratic, Pi.smul_apply, smul_eq_mul, TernaryGaussianLattice.real]
    push_cast
    field_simp
  rw [hq, twistShift]
  push_cast
  field_simp

omit [NeZero N] in
lemma stdAddChar_twist (k : ZMod p) (n : ℤ) :
    (ZMod.stdAddChar (k * (n : ZMod p)) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((((k.val : ℤ) * n : ℤ) : ℝ) / p : ℝ)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : k * (n : ZMod p) = (((k.val : ℤ) * n : ℤ) : ZMod p) := by simp
  rw [this, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Pointwise Gauss-sum expansion of the twist character against the translated Gaussians (generic in the
translated function `g τ' w`, which must satisfy the phase law). -/
lemma character_expand [NeZero N] (hp2 : p ≠ 2) (g : ℝ → (Fin 3 → ℝ) → ℂ)
    (hg : ∀ (s : ℝ) w, g s w = Complex.exp (2 * Real.pi * Complex.I * ((s * TernaryTraceZero.quadratic w : ℝ) : ℂ)) * g 0 w)
    (v : Fin 3 → ℤ) :
    FullThetaPrimeMultiplicity.character p N v * g 0 (TernaryThetaAffineSourceDual.parameter N v) =
      ∑ k : ZMod p, twistWeight p k * g (twistShift p N k) (TernaryThetaAffineSourceDual.parameter N v) := by
  set m : ℤ := TernaryTraceZero.quadratic (FullThetaPrimeDual.clear N v)
  have h1 : ∀ k : ZMod p, twistWeight p k *
      g (twistShift p N k) (TernaryThetaAffineSourceDual.parameter N v) =
      (twistWeight p k * (ZMod.stdAddChar (k * (m : ZMod p)) : ℂ)) *
        g 0 (TernaryThetaAffineSourceDual.parameter N v) := by
    intro k
    rw [hg (twistShift p N k), twistShift_mul_quadratic, ← stdAddChar_twist]
    ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Finset.sum_mul, twistWeight_sum p hp2]
  rfl

@[simp] lemma shiftBy_zero (τ : ℍ) : shiftBy 0 τ = τ := by
  ext; simp [shiftBy]

theorem evenTwist_eq (hp2 : p ≠ 2) (r : Residues (width N) (period N)) (z τ : ℍ) :
    FullThetaPrimeKernels.evenTwist N p r z τ =
      ∑ k : ZMod p, twistWeight p k *
        TernaryThetaAffineProjectedKernels.even N r z (shiftBy (twistShift p N k) τ) := by
  have hk : ∀ v, FullThetaPrimeMultiplicity.character p N v *
      TernaryThetaSchwartz.gaussian z τ (TernaryThetaAffineSourceDual.parameter N v) =
      ∑ k : ZMod p, twistWeight p k * TernaryThetaSchwartz.gaussian z (shiftBy (twistShift p N k) τ)
        (TernaryThetaAffineSourceDual.parameter N v) := fun v => by
    simpa only [shiftBy_zero] using character_expand p N hp2
      (fun s => TernaryThetaSchwartz.gaussian z (shiftBy s τ))
      (fun s w => by simp only [gaussian_shiftBy z τ s w, shiftBy_zero]) v
  unfold FullThetaPrimeKernels.evenTwist FullThetaPrimeKernels.evenTwistRaw
  rw [show (fun v => FullThetaPrimeMultiplicity.character p N v *
      TernaryThetaSchwartz.gaussian z τ (TernaryThetaAffineSourceDual.parameter N v)) = _ from funext hk,
    project_sum_finset N _ _ (fun k v => TernaryThetaSchwartz.gaussian z (shiftBy (twistShift p N k) τ)
        (TernaryThetaAffineSourceDual.parameter N v))
      (fun k r => FullThetaPrimeTests.summable_gaussian N r z _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [FullThetaPrimeKernels.even_normalized, shiftBy_im]
  unfold FullThetaPrimeKernels.evenRaw
  ring

theorem oddTwist_eq (hp2 : p ≠ 2) (r : Residues (width N) (period N)) (z τ : ℍ) :
    FullThetaPrimeKernels.oddTwist N p r z τ =
      ∑ k : ZMod p, twistWeight p k *
        TernaryThetaAffineProjectedKernels.odd N r z (shiftBy (twistShift p N k) τ) := by
  have hk : ∀ v, FullThetaPrimeMultiplicity.character p N v *
      TernaryThetaOddSchwartz.test z τ (TernaryThetaAffineSourceDual.parameter N v) =
      ∑ k : ZMod p, twistWeight p k * TernaryThetaOddSchwartz.test z (shiftBy (twistShift p N k) τ)
        (TernaryThetaAffineSourceDual.parameter N v) := fun v => by
    simpa only [shiftBy_zero] using character_expand p N hp2
      (fun s => TernaryThetaOddSchwartz.test z (shiftBy s τ))
      (fun s w => by simp only [test_shiftBy z τ s w, shiftBy_zero]) v
  unfold FullThetaPrimeKernels.oddTwist FullThetaPrimeKernels.oddTwistRaw
  rw [show (fun v => FullThetaPrimeMultiplicity.character p N v *
      TernaryThetaOddSchwartz.test z τ (TernaryThetaAffineSourceDual.parameter N v)) = _ from funext hk,
    project_sum_finset N _ _ (fun k v => TernaryThetaOddSchwartz.test z (shiftBy (twistShift p N k) τ)
        (TernaryThetaAffineSourceDual.parameter N v))
      (fun k r => FullThetaPrimeTests.summable_test N r z _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [FullThetaPrimeKernels.odd_normalized, shiftBy_im]
  unfold FullThetaPrimeKernels.oddRaw
  ring

/-- **Kernel Hecke identity in `𝒯_p` form** (Niwa–Shintani): `T_p^{(z)} Θ_r(·,τ)(z) = (𝒯_p Θ(z,·))_r(τ)`. -/
theorem tauHecke_kernel (hp2 : p ≠ 2) (b : Bool) (r : Residues (width N) (period N)) (z τ : ℍ) :
    PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N)
        (fun z => if b then TernaryThetaAffineProjectedKernels.odd N r z τ
          else TernaryThetaAffineProjectedKernels.even N r z τ) z =
      tauHecke p N h b (fun s τ => if b then TernaryThetaAffineProjectedKernels.odd N s z τ
          else TernaryThetaAffineProjectedKernels.even N s z τ) r τ := by
  cases b
  · have h1 := FullProjectedThetaPrimeHecke.even_apply p N h hp2 r z τ
    simp only [Bool.false_eq_true, if_false]
    rw [h1]
    simp only [FullProjectedThetaPrimeHecke.evenTarget, tauHecke, sum_coset, Coset.coeff,
      Coset.perm, Coset.permEquiv, Equiv.trans_apply, Coset.point, evenTwist_eq p N hp2, Bool.false_eq_true, if_false, one_mul, mul_add, mul_assoc, ← Finset.mul_sum]
  · have h1 := FullProjectedThetaPrimeHecke.odd_apply p N h hp2 r z τ
    simp only [if_true]
    rw [h1]
    simp only [FullProjectedThetaPrimeHecke.oddTarget, tauHecke, sum_coset, Coset.coeff,
      Coset.perm, Coset.permEquiv, Equiv.trans_apply, Coset.point, oddTwist_eq p N hp2, if_true, mul_add, mul_assoc, ← Finset.mul_sum]
    ring

end DirichletWeylBound.POS.Equiv
