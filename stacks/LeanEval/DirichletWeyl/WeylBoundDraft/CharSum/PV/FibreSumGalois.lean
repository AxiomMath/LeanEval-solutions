module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.TPoints
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibrePointSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Galois invariance of the fibre sum over the points of `T'` above a closed point

If `r, r' ∈ 𝔽_{p^N} ∖ {0,1}` lie over the same closed point `w` of `T'`, they are Galois conjugate, so
any Galois-invariant function of the point (such as `ψ_N(r) χ_N(1-r) I_{χ_N}(r)`) takes the same value
at all `n = deg w` points of `tFibre w`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Polynomial

namespace DirichletWeylBound.CharSum.Sheaf

variable {p : ℕ} [Fact p.Prime]

theorem tEval_algebraMap_apply {K : Type*} [Field K] [Algebra (ZMod p) K] (f : tRing p →ₐ[ZMod p] K)
    (q : (ZMod p)[X]) :
    f (algebraMap (ZMod p)[X] (tRing p) q) =
      aeval (f (algebraMap (ZMod p)[X] (tRing p) X)) q := by
  have := Polynomial.aeval_algHom_apply f (algebraMap (ZMod p)[X] (tRing p) X) q
  rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply] at this
  exact this.symm

/-- Two points of `𝔽_{p^N} ∖ {0,1}` over the same closed point of `T'` are Galois conjugate. -/
theorem exists_algEquiv_of_tPt_eq {N : ℕ} [NeZero N] (r r' : GaloisField p N)
    (hr : r * (r - 1) ≠ 0) (hr' : r' * (r' - 1) ≠ 0) (h : (tPt r hr).1 = (tPt r' hr').1) :
    ∃ σ : GaloisField p N ≃ₐ[ZMod p] GaloisField p N, σ r = r' := by
  set f := (tEvalEquiv (p := p) (GaloisField p N)).symm ⟨r, hr⟩ with hfdef
  set f' := (tEvalEquiv (p := p) (GaloisField p N)).symm ⟨r', hr'⟩ with hfdef'
  have hf : f (algebraMap (ZMod p)[X] (tRing p) X) = r :=
    congrArg Subtype.val ((tEvalEquiv (p := p) (GaloisField p N)).apply_symm_apply ⟨r, hr⟩)
  have hf' : f' (algebraMap (ZMod p)[X] (tRing p) X) = r' :=
    congrArg Subtype.val ((tEvalEquiv (p := p) (GaloisField p N)).apply_symm_apply ⟨r', hr'⟩)
  have hk : RingHom.ker (f : tRing p →+* GaloisField p N) = RingHom.ker (f' : tRing p →+* GaloisField p N) :=
    congrArg PrimeSpectrum.asIdeal h
  have hmem : ∀ q : (ZMod p)[X], aeval r q = 0 ↔ aeval r' q = 0 := by
    intro q
    have e1 := tEval_algebraMap_apply f q
    have e2 := tEval_algebraMap_apply f' q
    rw [hf] at e1
    rw [hf'] at e2
    rw [← e1, ← e2]
    have : ∀ a, f a = 0 ↔ f' a = 0 := fun a => by
      have := Set.ext_iff.1 (SetLike.ext'_iff.1 hk) a
      simpa [RingHom.mem_ker] using this
    exact this _
  have hd1 : minpoly (ZMod p) r ∣ minpoly (ZMod p) r' :=
    minpoly.dvd _ _ ((hmem _).2 (minpoly.aeval _ _))
  have hd2 : minpoly (ZMod p) r' ∣ minpoly (ZMod p) r :=
    minpoly.dvd _ _ ((hmem _).1 (minpoly.aeval _ _))
  have heq : minpoly (ZMod p) r = minpoly (ZMod p) r' :=
    eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral r))
      (minpoly.monic (Algebra.IsIntegral.isIntegral r')) (associated_of_dvd_dvd hd1 hd2)
  exact minpoly.exists_algEquiv_of_root' (K := ZMod p) (L := GaloisField p N)
    (Algebra.IsIntegral.isIntegral r).isAlgebraic (by rw [heq]; exact minpoly.aeval _ _)

open Assembly in
theorem liftChar_algEquiv {N : ℕ} (hN : 1 ≤ N) (ρ : MulChar (ZMod p) ℂ)
    (σ : GaloisField p N ≃ₐ[ZMod p] GaloisField p N) (x : GaloisField p N) :
    Assembly.liftChar ρ N (σ x) = Assembly.liftChar ρ N x := by
  rw [Sheaf.liftChar_apply_eq_norm ρ hN, Sheaf.liftChar_apply_eq_norm ρ hN]
  exact congrArg ρ (Algebra.norm_eq_of_algEquiv σ x)

open Assembly in
/-- `Σ_t Π_i (cs i)_N(u_i(r,t)) = ψ_N(r) χ_N(1-r) I_{χ_N}(r)` for the Petrow–Young tuple. -/
theorem sum_prod_liftChar_pyTuple (χ ψ : MulChar (ZMod p) ℂ) {N : ℕ} (r : GaloisField p N) :
    ∑ t : GaloisField p N, ∏ i, Assembly.liftChar (pyTuple χ ψ i) N (unitFactor (r, t) i) =
      Assembly.liftChar ψ N r * Assembly.liftChar χ N (1 - r) * fibreSum (Assembly.liftChar χ N) r := by
  have hc : ∀ (ρ : MulChar (ZMod p) ℂ) (y : GaloisField p N),
      (starRingEnd ℂ) (Assembly.liftChar ρ N y) = Assembly.liftChar ρ⁻¹ N y := fun ρ y => by
    classical
    rw [CharSum.conj_apply_inv, liftChar_inv, MulChar.inv_apply']
  unfold fibreSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Fin.prod_univ_five, unitFactor, pyTuple, hc]
  simp
  ring

open Assembly in
/-- The constant-twisted fibre sum is Galois invariant. -/
theorem twistedFibreSum_algEquiv (χ ψ : MulChar (ZMod p) ℂ) {N : ℕ} (hN : 1 ≤ N)
    (σ : GaloisField p N ≃ₐ[ZMod p] GaloisField p N) (r : GaloisField p N) :
    Assembly.liftChar ψ N (σ r) * Assembly.liftChar χ N (1 - σ r) * fibreSum (Assembly.liftChar χ N) (σ r) =
      Assembly.liftChar ψ N r * Assembly.liftChar χ N (1 - r) * fibreSum (Assembly.liftChar χ N) r := by
  have h1 : 1 - σ r = σ (1 - r) := by simp
  rw [h1, liftChar_algEquiv hN, liftChar_algEquiv hN]
  have := fibreSum_ringHom χ hN rfl (σ : GaloisField p N →+* GaloisField p N) r
  rw [show (σ : GaloisField p N →+* GaloisField p N) r = σ r from rfl] at this
  rw [this]

/-- The sum of a Galois invariant function over the points above `w` is `deg w` times its value at
any one of them. -/
theorem sum_tFibre_of_invariant {N : ℕ} [NeZero N] (w : closedPoints (tScheme p))
    (r : GaloisField p N) (hr : r * (r - 1) ≠ 0) (hw : (tPt r hr).1 = w.1)
    (F : GaloisField p N → ℂ) (hF : ∀ (σ : GaloisField p N ≃ₐ[ZMod p] GaloisField p N) x, F (σ x) = F x) :
    ∑ r' ∈ tFibre (n := N) w, F r' = ((tFibre (n := N) w).card : ℂ) * F r := by
  classical
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun r' hr' => ?_
  obtain ⟨hr'', hpt⟩ := (by simpa [tFibre] using hr' : ∃ h : r' * (r' - 1) ≠ 0, tPt r' h = w)
  obtain ⟨σ, hσ⟩ := exists_algEquiv_of_tPt_eq r r' hr hr'' (by rw [hw, hpt])
  rw [← hσ, hF]

end DirichletWeylBound.CharSum.Sheaf
