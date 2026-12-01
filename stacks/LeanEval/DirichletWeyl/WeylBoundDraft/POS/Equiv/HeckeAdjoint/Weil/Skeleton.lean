module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Words

set_option maxSynthPendingDepth 3

/-!
# EQ-T3 Weil law, part 2: the `S`-step `g'` of the cosets (D) and the per-coset `S`-law (E)

See `BLUEPRINT-POS-WEIL.md` and `BLUEPRINT-POS-PHASE.md` (route for `coset_phase_general`, `Weil/CosetPhase.lean`).  Part 1 (words, C1) is `Weil/Words.lean`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane RapidPeterssonPairing
open scoped MatrixGroups
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
  TernaryThetaRectangularVectorPhase

namespace Weil

variable {N : ℕ} [NeZero N]

/-! ### (D) Per-coset intertwining -/

variable (p : ℕ) [Fact p.Prime] (h : p.Coprime (2 * N))

/-- Matrix form of `point c ∘ S = g' ∘ point c'`: `g'' M_{c'} = M_c S` with `g'' = ± g'`. -/
lemma exists_sl_of_point_S (c c' : Coset p) (g' : SL(2, ℤ))
    (hg' : ∀ τ : ℍ, Coset.point p N c (ModularGroup.S • τ) = g' • Coset.point p N c' τ) :
    ∃ g'' : SL(2, ℤ), (g'' 1 0).natAbs = (g' 1 0).natAbs ∧ (g''.1 = g'.1 ∨ g''.1 = -g'.1) ∧
      g''.1 * Coset.mat p N c' = Coset.mat p N c * (ModularGroup.S : SL(2, ℤ)).1 := by
  set A := Coset.gl p N c * Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S with hA
  set G := Matrix.SpecialLinearGroup.mapGL ℝ g' * Coset.gl p N c' with hG
  have h1 : ∀ τ : ℍ, (A⁻¹ * G) • τ = τ := by
    intro τ
    have hGτ : G • τ = A • τ := by
      rw [hG, hA, mul_smul, mul_smul, ← Coset.sl_smul_eq, ← Coset.sl_smul_eq, ← Coset.point_eq,
        ← Coset.point_eq, hg']
    rw [mul_smul, hGτ, inv_smul_smul]
  have h2 := forall_smul_eq_self_iff_mem_center.mp h1
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h2
  obtain ⟨u, hu⟩ := h2
  have h3 : G = A * Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
    rw [hu]; simp
  have hmapmul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ, (X * Y).map (Int.cast : ℤ → ℝ) =
      X.map (Int.cast : ℤ → ℝ) * Y.map (Int.cast : ℤ → ℝ) :=
    fun X Y => Matrix.map_mul (f := Int.castRingHom ℝ)
  have hGv : (G : Matrix (Fin 2) (Fin 2) ℝ) = (g'.1 * Coset.mat p N c').map (Int.cast : ℤ → ℝ) := by
    rw [hG]
    simp only [Units.val_mul, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Coset.gl_val]
    exact (hmapmul _ _).symm
  have hAv : (A : Matrix (Fin 2) (Fin 2) ℝ) =
      (Coset.mat p N c * (ModularGroup.S : SL(2, ℤ)).1).map (Int.cast : ℤ → ℝ) := by
    rw [hA]
    simp only [Units.val_mul, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Coset.gl_val]
    rw [hmapmul]; rfl
  have hent : ∀ i j, (((g'.1 * Coset.mat p N c') i j : ℤ) : ℝ) =
      ((Coset.mat p N c * (ModularGroup.S : SL(2, ℤ)).1) i j : ℝ) * (u : ℝ) := by
    intro i j
    have := congrArg (fun X : GL (Fin 2) ℝ => (X : Matrix (Fin 2) (Fin 2) ℝ) i j) h3
    simp only [hGv, Units.val_mul, hAv, Matrix.map_apply] at this
    rw [this]
    simp [Matrix.mul_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hp := (Fact.out : p.Prime).pos
  have a1 : (((g'.1 * Coset.mat p N c').det : ℤ) : ℝ) = (p : ℝ) ^ 2 := by
    rw [Matrix.det_mul, g'.2, one_mul, Coset.det_mat]; push_cast; ring
  have a2 : (((Coset.mat p N c * (ModularGroup.S : SL(2, ℤ)).1).det : ℤ) : ℝ) = (p : ℝ) ^ 2 := by
    rw [Matrix.det_mul, (ModularGroup.S : SL(2, ℤ)).2, mul_one, Coset.det_mat]; push_cast; ring
  rw [Matrix.det_fin_two] at a1 a2
  push_cast at a1 a2
  rw [hent, hent, hent, hent] at a1
  have hp' : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hu2 : ((u : ℝ) - 1) * ((u : ℝ) + 1) = 0 := by
    have : ((u : ℝ) ^ 2 - 1) * (p : ℝ) ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h0 | h0
    · nlinarith
    · exact absurd h0 hp'.ne'
  rcases mul_eq_zero.mp hu2 with h0 | h0
  · have hu1 : (u : ℝ) = 1 := by linarith
    refine ⟨g', rfl, Or.inl rfl, ?_⟩
    ext i j
    have := hent i j
    rw [hu1, mul_one] at this
    exact_mod_cast this
  · have hu1 : (u : ℝ) = -1 := by linarith
    refine ⟨⟨-g'.1, by simp [Matrix.det_neg]⟩, by simp, Or.inr rfl, ?_⟩
    ext i j
    have := hent i j
    rw [hu1, mul_neg_one] at this
    have h5 : (g'.1 * Coset.mat p N c') i j = - (Coset.mat p N c * (ModularGroup.S : SL(2, ℤ)).1) i j := by
      exact_mod_cast this
    simp only [Matrix.neg_mul, Matrix.neg_apply, h5, neg_neg]

/-- **(D0)** For the `g'` of the `S`-step of a non-trivial coset, the lower-left entry has absolute value `p²`
(shift unit) or `p` (shift `pβ₁` ↔ twist), hence is prime to `2N`. -/
theorem coset_lowerLeft (c c' : Coset p) (hc1 : c ≠ .dil) (hc2 : c ≠ .shift 0) (hc3 : c ≠ .twist 0)
    (hc' : c' = Coset.act p N h ModularGroup.S c) (g' : SL(2, ℤ))
    (hg' : ∀ τ : ℍ, Coset.point p N c (ModularGroup.S • τ) = g' • Coset.point p N c' τ) :
    (g' 1 0).natAbs = p ^ 2 ∨ (g' 1 0).natAbs = p := by
  obtain ⟨g'', hn, -, e⟩ := exists_sl_of_point_S (p := p) (N := N) c c' g' hg'
  rw [← hn]
  have e00 := congrFun (congrFun e 0) 0
  have e10 := congrFun (congrFun e 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Coset.mat_one_zero, mul_zero, add_zero] at e00 e10
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hc1' : (p ^ 2).Coprime (2 * N) := Nat.Coprime.pow_left 2 h
  set x := g'' 1 0
  set z := g'' 0 0
  have hS : (ModularGroup.S : SL(2, ℤ)).1 = !![0, -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hS] at e00 e10
  rcases c with _ | b | k
  · exact absurd rfl hc1
  · have hb : b ≠ 0 := fun hb => hc2 (by rw [hb])
    rcases c' with _ | b' | k'
    · exfalso
      simp [Coset.mat] at e00 e10
      apply hb
      refine eq_of_dvd_fourN_sq (p ^ 2) hc1' b 0 ⟨z, ?_⟩
      push_cast
      simp
      linarith
    · simp [Coset.mat] at e00 e10
      left
      have : x = (p : ℤ) ^ 2 := by linarith
      rw [this]; simp
    · simp [Coset.mat] at e00 e10
      right
      have : x = (p : ℤ) := by
        have hp0 : (p : ℤ) ≠ 0 := by omega
        apply mul_left_cancel₀ hp0
        nlinarith
      rw [this]; simp
  · have hk : k ≠ 0 := fun hk => hc3 (by rw [hk])
    rcases c' with _ | b' | k'
    · exfalso
      simp [Coset.mat] at e00 e10
      have hp0 : (p : ℤ) ≠ 0 := by omega
      have h1 : x * p = 1 := by
        apply mul_left_cancel₀ hp0
        nlinarith
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · simp [Coset.mat] at e00 e10
      right
      rw [e10]; simp
    · exfalso
      simp [Coset.mat] at e00 e10
      apply hk
      refine eq_of_dvd_fourN_sq p h k 0 ⟨z, ?_⟩
      simp
      linarith

/- (D3) `coset_pairing_nondegenerate` (uniqueness of `lam`) was removed (lead, session 4): it was unused, and its
proof broke when the statement was restricted to parity eigenspaces; for `ε = 1` the witness
`Pi.single residueIndex 1` is not even.  Numerics (`t3.py`) show the compressed pairing is nonzero for every `c'`. -/

/-- **(D1)** Per-coset intertwining: `P_c ρ(w) = lam · S* P_{c'}` on each parity eigenspace of the fixed space, in
the form `⟨P_c ρ(w) U, S V⟩ = lam ⟨P_{c'} U, V⟩`.  *Numerically verified* (`t3.py`, `N = 1`, `p = 3, 5` all
non-trivial cosets, Euclid words and `w·S⁴`; relative fit error `< 4·10⁻¹⁴`).  `|lam| = n^{(#S(w)+1)/2}` and
`lam / n^{#S(w)/2}` is an 8th root of unity times `√n` (the phase depends on the coset, on `ε`, and **for some cosets
`lam_{+} = -lam_{-}`**, e.g. `shift 3 → twist 2` (`p = 3`); so the parity restriction is necessary: a single `lam` on
all of `fixed N` does not exist).  Mixed-parity pairs vanish on both sides (`π_c`, `S`, `ρ(w)` commute with `ι`).
Proof from (C1) for `w` (lower-left `±p²`/`±p`, `cInv` from `ZMod`), the monomial form of `P_c`, and quadratic
Gauss sums over `ZMod p` / `ZMod (p²)` (`gaussSum`). -/
theorem coset_intertwine (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (c c' : Coset p) (hc1 : c ≠ .dil) (hc2 : c ≠ .shift 0) (hc3 : c ≠ .twist 0)
    (hc' : c' = Coset.act p N h ModularGroup.S c) (g' : SL(2, ℤ))
    (hg' : ∀ τ : ℍ, Coset.point p N c (ModularGroup.S • τ) = g' • Coset.point p N c' τ)
    (w : List Letter) (hw : wordMat w = g') :
    ∃ lam : ℂ, lam = kapEps N w ε * (Fintype.card (Residues (width N) (period N)) : ℂ) *
        (if 0 < g' 1 0 then 1 else ε) ∧ lam ≠ 0 ∧ ∀ U ∈ fixed N, HasParity ε U → ∀ V ∈ fixed N, HasParity ε V →
      ∑ r, wordRho N w U (Coset.perm p N h c r) * star (S N V r) =
        lam * ∑ u, U (Coset.perm p N h c' u) * star (V u) := by
  classical
  obtain ⟨g'', -, hsgn, e⟩ := exists_sl_of_point_S (p := p) (N := N) c c' g' hg'
  obtain ⟨hshape, hx, hw'⟩ := coset_shape p h c c' hc1 hc2 hc3 g'' e
  obtain ⟨σ, hσ, hσg⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ i j, g' i j = σ * g'' i j := by
    rcases hsgn with h1 | h1
    · refine ⟨1, Or.inl rfl, fun i j => ?_⟩
      have := congrFun (congrFun h1 i) j
      change g'.1 i j = 1 * g''.1 i j
      rw [one_mul, this]
    · refine ⟨-1, Or.inr rfl, fun i j => ?_⟩
      have := congrFun (congrFun h1 i) j
      change g'.1 i j = -1 * g''.1 i j
      rw [neg_one_mul, this, Matrix.neg_apply, neg_neg]
  -- diagonal data
  obtain ⟨j, hj1, hj2, hzj⟩ : ∃ j : ℕ, 0 < j ∧ j ≤ 2 ∧ g'' 1 0 = (p : ℤ) ^ j := by
    rcases hshape with ⟨b, b', -, -, h1⟩ | ⟨b, k', -, -, h1⟩ | ⟨k, b', -, -, h1⟩
    · exact ⟨2, by norm_num, le_rfl, h1⟩
    · exact ⟨1, by norm_num, by norm_num, by simpa using h1⟩
    · exact ⟨1, by norm_num, by norm_num, by simpa using h1⟩
  obtain ⟨α0, α0', α1, α2, α1', α2', hπ, hπ', hz0, hz1, hz2⟩ :
      ∃ (α0 α0' : ZMod (2 * (width N) ^ 2)) (α1 α2 α1' α2' : ZMod (period N)),
        (∀ r, Coset.perm p N h c r = (α0 * r.1, α1 * r.2.1, α2 * r.2.2)) ∧
        (∀ r, Coset.perm p N h c' r = (α0' * r.1, α1' * r.2.1, α2' * r.2.2)) ∧
        α0 * α0' = ((g'' 1 0 : ℤ) : ZMod (2 * (width N) ^ 2)) ∧
        α2 * α1' = ((g'' 1 0 : ℤ) : ZMod (period N)) ∧ α1 * α2' = ((g'' 1 0 : ℤ) : ZMod (period N)) := by
    rcases hshape with ⟨b, b', rfl, rfl, h1⟩ | ⟨b, k', rfl, rfl, h1⟩ | ⟨k, b', rfl, rfl, h1⟩
    · refine ⟨p, p, 1, p ^ 2, 1, p ^ 2, fun r => ?_, fun r => ?_, ?_, ?_, ?_⟩
      · rw [perm_shift p h, one_mul]
      · rw [perm_shift p h, one_mul]
      · rw [h1]; push_cast; ring
      · rw [h1]; push_cast; ring
      · rw [h1]; push_cast; ring
    · obtain ⟨v, hv, hperm⟩ := perm_twist p h (N := N) k'
      refine ⟨p, 1, 1, p ^ 2, v, p, fun r => ?_, fun r => ?_, ?_, ?_, ?_⟩
      · rw [perm_shift p h, one_mul]
      · rw [hperm, one_mul]
      · rw [h1]; push_cast; ring
      · rw [h1]; push_cast; linear_combination (p : ZMod (period N)) * hv
      · rw [h1]; push_cast; ring
    · obtain ⟨v, hv, hperm⟩ := perm_twist p h (N := N) k
      refine ⟨1, p, v, p, 1, p ^ 2, fun r => ?_, fun r => ?_, ?_, ?_, ?_⟩
      · rw [hperm, one_mul]
      · rw [perm_shift p h, one_mul]
      · rw [h1]; push_cast; ring
      · rw [h1]; push_cast; ring
      · rw [h1]; push_cast; linear_combination (p : ZMod (period N)) * hv
  -- inverse of the lower-left entry
  obtain ⟨k0, hk0⟩ := exists_cInv p h (N := N) j
  rw [← hzj] at hk0
  have hnat := coset_lowerLeft p h c c' hc1 hc2 hc3 hc' g' hg'
  have hcop : ((wordMat w) 1 0).natAbs.Coprime (2 * N) := by
    rw [hw]
    rcases hnat with h1 | h1 <;> rw [h1]
    · exact h.pow_left 2
    · exact h
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcInv : (kernelLevel N : ℤ) ∣ (wordMat w) 1 0 * (σ * k0) - 1 := by
    rw [hw, hσg 1 0]
    have e2 : σ * g'' 1 0 * (σ * k0) - 1 = g'' 1 0 * k0 - 1 := by
      linear_combination (g'' 1 0 * k0) * hσσ
    rw [e2]
    exact hk0
  obtain ⟨hκ, hker⟩ := wordRho_kernel w hcop (σ * k0) hcInv ε hε
  simp only [hw] at hker
  have hgk : ∀ r s, gaussKernel (g' 0 0) (g' 1 1) (σ * k0) r s =
      sPhase (width N) (period N) r s ^ (σ * k0) := by
    intro r s
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hw'
    unfold gaussKernel
    rw [show g' 0 0 * (σ * k0) = 16 * (N : ℤ) ^ 2 * (σ * m * (σ * k0)) by
          rw [hσg 0 0, hm]; ring,
      show g' 1 1 * (σ * k0) = 16 * (N : ℤ) ^ 2 * (σ * m' * (σ * k0)) by
          rw [hσg 1 1, hm']; ring,
      tPhase_zpow_sixteen, tPhase_zpow_sixteen]
    simp
  set ε' : ℂ := if σ = 1 then 1 else ε with hε'
  have hε'star : star ε' = ε' := by
    rcases hσ with rfl | rfl
    · simp [hε']
    · rcases hε with rfl | rfl <;> simp [hε']
  have hε'ne : ε' ≠ 0 := by
    rcases hσ with rfl | rfl
    · simp [hε']
    · rcases hε with rfl | rfl <;> simp [hε']
  have hcard : (Fintype.card (Residues (width N) (period N)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hεpos : (if 0 < g' 1 0 then (1 : ℂ) else ε) = ε' := by
    have hg10 : g' 1 0 = σ * (p : ℤ) ^ j := by rw [hσg 1 0, hzj]
    have hp0 : (0 : ℤ) < (p : ℤ) ^ j := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) j
    rcases hσ with rfl | rfl
    · have : 0 < g' 1 0 := by rw [hg10]; simpa using hp0
      simp [hε', this]
    · have : ¬ 0 < g' 1 0 := by rw [hg10]; simp
      simp [hε', this]
  refine ⟨kapEps N w ε * (Fintype.card (Residues (width N) (period N)) : ℂ) * ε', by rw [hεpos],
    mul_ne_zero (mul_ne_zero hκ hcard) hε'ne, fun U hU hUp V hV hVp => ?_⟩
  have h1 : ∀ r, wordRho N w U (Coset.perm p N h c r) =
      kapEps N w ε * ∑ s, sPhase (width N) (period N) (Coset.perm p N h c r) s ^ (σ * k0) * U s := by
    intro r
    rw [hker U hU hUp]
    simp_rw [hgk]
  have hSV : ∀ r, S N V r = ∑ t, sPhase (width N) (period N) r t * V t := fun r => rfl
  have hM0 : 2 * (width N) ^ 2 ∣ 2 * (4 * N) ^ 2 := ⟨4, by simp only [width]; ring⟩
  have hM1 : period N ∣ 2 * (4 * N) ^ 2 := ⟨2 * 4 * N, by simp only [period]; ring⟩
  have hz0' := cast_mul_eq_one hM0 (g'' 1 0) k0 hk0
  have hz1' := cast_mul_eq_one hM1 (g'' 1 0) k0 hk0
  have hV' : ∀ u, V (σ • u) = ε' * V u := by
    intro u
    rcases hσ with rfl | rfl
    · simp [hε']
    · have : ((-1 : ℤ) • u) = -u := by simp
      rw [this, hVp u]; simp [hε']
  have hA : ((σ * k0 : ℤ) : ZMod (2 * (width N) ^ 2)) * (α0 * α0') =
      (σ : ZMod (2 * (width N) ^ 2)) := by
    rw [hz0]; push_cast; linear_combination (σ : ZMod (2 * (width N) ^ 2)) * hz0'
  have hB : ((σ * k0 : ℤ) : ZMod (period N)) * (α2 * α1') = (σ : ZMod (period N)) := by
    rw [hz1]; push_cast; linear_combination (σ : ZMod (period N)) * hz1'
  have hC : ((σ * k0 : ℤ) : ZMod (period N)) * (α1 * α2') = (σ : ZMod (period N)) := by
    rw [hz2]; push_cast; linear_combination (σ : ZMod (period N)) * hz1'
  have hmain := core_sum α0 α0' α1 α2 α1' α2' (Coset.perm p N h c) hπ (Coset.permEquiv p N h c')
    (fun r => hπ' r) (σ * k0) σ hA hB hC U V
  simp_rw [hSV, h1, mul_assoc]
  rw [← Finset.mul_sum, hmain]
  have hp : ∀ u, Coset.permEquiv p N h c' u = Coset.perm p N h c' u := fun _ => rfl
  simp_rw [hp, hV', star_mul', hε'star]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

end Weil
end DirichletWeylBound.POS.Equiv
