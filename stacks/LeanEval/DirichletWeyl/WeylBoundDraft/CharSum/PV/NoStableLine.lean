module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.SplitLine
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Weights
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.CrossTerm
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.PointCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Analytic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# V3: purity + second moment ⟹ no geometric stable line (BLUEPRINT-CS.md, node V3)

`noStableLine_of_pure_secondMoment`: let `σ : π₁(U,x) → GL₂(ℚ_ℓ)` be a continuous representation of a
smooth geometrically connected curve over `𝔽_p` which is pure of weight one at all closed points
(`PureHalf`) and has second moment `p^{2n} + O(p^{3n/2})` (`SecondMomentBound`).  Then no line of
`ℚ_ℓ²` is stable under the geometric fundamental group.

Proof (assembling the leaves `exists_splitting_of_stableLine` (V3a), `weight_of_pure` (V3b),
`crossTerm_asymptotic`, `pointCount_asymptotic`, `false_of_decay` (V3c)): a stable line gives
characters `κ_K, κ_Q` of `H` with `Tr = κ_K + κ_Q`; by purity `|κ_K| = |κ_Q| = p^{n/2}` so
`|Tr|² = 2p^n + 2p^n Re(κ_K/κ_Q)`; summing over `U(𝔽_{p^n})` gives
`2p^n (p^n + O(p^{n/2})) + 2p^n (ε Re(u^{n/m}) p^n + O(p^{n/2}))`, which contradicts the second moment
`p^{2n} + O(p^{3n/2})` (`1 + 2 ε Re u^k → 0` is impossible).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.NoStableLine

theorem norm_add_sq_of_norm_eq {a b : ℂ} {s : ℝ} (ha : ‖a‖ = s) (hb : ‖b‖ = s) (hs : 0 < s) :
    ‖a + b‖ ^ 2 = 2 * s ^ 2 + 2 * s ^ 2 * (a / b).re := by
  have hna : Complex.normSq a = s ^ 2 := by rw [← Complex.sq_norm, ha]
  have hnb : Complex.normSq b = s ^ 2 := by rw [← Complex.sq_norm, hb]
  have hs2 : s ^ 2 ≠ 0 := by positivity
  rw [Complex.sq_norm, Complex.normSq_add, hna, hnb, Complex.div_re, hnb]
  field_simp
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem sqrt_pow_eq (p : ℕ) (N : ℕ) : Real.sqrt ((p : ℝ) ^ N) = Real.sqrt p ^ N := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← pow_add, ← two_mul, pow_mul,
    Real.sq_sqrt (by positivity)]

variable {p : ℕ} [Fact p.Prime] {U : Scheme.{0}} [ConnectedSpace U]
  (f : U ⟶ Spec (.of (ZMod p))) [LocallyOfFiniteType f] (x : GeometricPoint U)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- **V3 (abstract)**: purity of weight one and the second-moment bound `p^{2n} + O(p^{3n/2})` force
the absence of a line stable under the geometric fundamental group. -/
theorem noStableLine_of_pure_secondMoment [QuasiCompact f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))]
    (e : U ⟶ Spec (.of (Polynomial (ZMod p)))) [IsOpenImmersion e]
    (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (Polynomial (ZMod p)))) = f)
    (hℓ : ℓ ≠ p) (ι : ℚ_[ℓ] →+* ℂ) (σ : EtaleFundamentalGroup U x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : Continuous (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ))
    (hpure : PureHalf f x ℓ ι σ) (hmom : SecondMomentBound f x ℓ ι σ) :
    ∀ L : Submodule ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]), Module.finrank ℚ_[ℓ] L = 1 →
      ∃ h ∈ (etaleFundamentalGroupMap f x).toMonoidHom.ker,
        ∃ w ∈ L, matrixRepresentation σ h w ∉ L := by
  intro L hL
  haveI : IsSeparated f := by rw [← he]; infer_instance
  by_contra hne
  push Not at hne
  obtain ⟨m, E, iE, iA, iF, ι', hι', H, κK, κQ, hm, hHN, hHidx, cK, cQ, hH, hchar, hswap⟩ :=
    exists_splitting_of_stableLine f x ℓ ι σ hσ L hL hne
  set r : ℝ := Real.sqrt p with hr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr1 : 1 < r := by rw [hr]; exact Real.lt_sqrt_of_sq_lt (by simpa using hp1)
  have hr0 : 0 < r := by linarith
  have hpr : (p : ℝ) = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hm0 : 0 < m := by rcases hm with rfl | rfl <;> norm_num
  -- the quotient character
  let θ : H →* Eˣ := κK * κQ⁻¹
  have hθc : Continuous θ := cK.mul cQ.inv
  have hw := fun (y : closedPoints U) (k : ℕ) (hk : 0 < k) (h : geometricFrobeniusFamily f x y ^ k ∈ H) =>
    weight_of_pure f x ℓ ι σ hpure E ι' hι' H κK κQ hchar y k hk h
  have hunit : ∀ (y : closedPoints U) (k : ℕ), 0 < k → ∀ h : geometricFrobeniusFamily f x y ^ k ∈ H,
      m ∣ residueDegree f y.1 * k → IsUnitAtConj ℓ ι' ((θ ⟨_, h⟩ : Eˣ) : E) := by
    -- the charpoly argument at every conjugate embedding `ι''` extending `ι'|ℚ_ℓ`
    intro y k hk h _ ι'' hι''
    have hι''' : ∀ q, ι'' (algebraMap ℚ_[ℓ] E q) = ι q := fun q => (hι'' q).trans (hι' q)
    obtain ⟨h1, h2⟩ := weight_of_pure f x ℓ ι σ hpure E ι'' hι''' H κK κQ hchar y k hk h
    have hpos : 0 < Real.sqrt ((p : ℝ) ^ (residueDegree f y.1 * k)) := by
      rw [sqrt_pow_eq]; positivity
    have : ((θ ⟨_, h⟩ : Eˣ) : E) = ((κK ⟨_, h⟩ : Eˣ) : E) * ((κQ ⟨_, h⟩ : Eˣ) : E)⁻¹ := by simp [θ]
    rw [this, map_mul, map_inv₀, norm_mul, norm_inv, h1, h2]
    exact mul_inv_cancel₀ hpos.ne'
  have hsymm : SwapInv H θ := by
    intro g h hg hh hh'
    obtain ⟨e1, e2⟩ := hswap g h hg hh hh'
    ext
    simp [θ, e1, e2, div_eq_mul_inv]
  obtain ⟨ε, u, C₁, hε, hu, hcross⟩ :=
    crossTerm_asymptotic f x ℓ hℓ m hm E ι' H hHN hHidx hH θ hθc hsymm hunit
  obtain ⟨C₂, hD⟩ := pointCount_asymptotic f x e he
  obtain ⟨C₃, hM⟩ := hmom
  -- trace splitting
  have htr : ∀ g : H, ι (Matrix.trace ((σ (g : EtaleFundamentalGroup U x) : GL (Fin 2) ℚ_[ℓ]) :
      Matrix (Fin 2) (Fin 2) ℚ_[ℓ])) = ι' (((κK g : Eˣ) : E) + ((κQ g : Eˣ) : E)) := by
    intro g
    have h1 := congrArg (fun q => Polynomial.coeff q 1) (hchar g)
    simp only [Matrix.charpoly_fin_two, Polynomial.coeff_map] at h1
    simp at h1
    have h3 : ((Polynomial.X - Polynomial.C ((κK g : Eˣ) : E)) *
        (Polynomial.X - Polynomial.C ((κQ g : Eˣ) : E))).coeff 1 =
        -(((κK g : Eˣ) : E) + ((κQ g : Eˣ) : E)) := by
      have : (Polynomial.X - Polynomial.C ((κK g : Eˣ) : E)) *
          (Polynomial.X - Polynomial.C ((κQ g : Eˣ) : E)) =
          Polynomial.X ^ 2 - Polynomial.C (((κK g : Eˣ) : E) + ((κQ g : Eˣ) : E)) * Polynomial.X +
            Polynomial.C (((κK g : Eˣ) : E) * ((κQ g : Eˣ) : E)) := by
        rw [map_add, map_mul]; ring
      rw [this]
      simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    have h2 : algebraMap ℚ_[ℓ] E (Matrix.trace ((σ (g : EtaleFundamentalGroup U x) :
        GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ])) =
        ((κK g : Eˣ) : E) + ((κQ g : Eˣ) : E) := by
      linear_combination (-1) * h1 - h3
    rw [← hι', h2]
  -- the moment identity for `m ∣ n`
  set Φ : EtaleFundamentalGroup U x → ℂ := extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) with hΦ
  have hmoment : ∀ n : ℕ, 1 ≤ n → m ∣ n →
      frobSum f x (fun g => ‖ι (Matrix.trace ((σ g : GL (Fin 2) ℚ_[ℓ]) :
        Matrix (Fin 2) (Fin 2) ℚ_[ℓ]))‖ ^ 2) n =
      2 * (p : ℝ) ^ n * frobSum f x (fun _ => (1 : ℝ)) n +
        2 * (p : ℝ) ^ n * (frobSum f x Φ n).re := by
    intro n hn hmn
    have hcongr : frobSum f x (fun g => ‖ι (Matrix.trace ((σ g : GL (Fin 2) ℚ_[ℓ]) :
        Matrix (Fin 2) (Fin 2) ℚ_[ℓ]))‖ ^ 2) n =
        frobSum f x (fun g => 2 * (p : ℝ) ^ n + 2 * (p : ℝ) ^ n * (Φ g).re) n := by
      unfold frobSum
      refine finsum_congr fun y => finsum_congr fun hd => ?_
      congr 1
      have hdpos : 0 < residueDegree f y.1 := Nat.pos_of_dvd_of_pos hd hn
      have hk : residueDegree f y.1 * (n / residueDegree f y.1) = n := Nat.mul_div_cancel' hd
      have hkpos : 0 < n / residueDegree f y.1 := by
        rcases Nat.eq_zero_or_pos (n / residueDegree f y.1) with h0 | h0
        · rw [h0] at hk; omega
        · exact h0
      have hmem : geometricFrobeniusFamily f x y ^ (n / residueDegree f y.1) ∈ H :=
        hH y _ (by rw [hk]; exact hmn)
      obtain ⟨h1, h2⟩ := hw y _ hkpos hmem
      rw [hk, sqrt_pow_eq] at h1 h2
      have hΦy : Φ (geometricFrobeniusFamily f x y ^ (n / residueDegree f y.1)) =
          ι' ((κK ⟨_, hmem⟩ : Eˣ) : E) / ι' ((κQ ⟨_, hmem⟩ : Eˣ) : E) := by
        simp [hΦ, extendByZero, hmem, θ, div_eq_mul_inv]
      have htr' := htr ⟨_, hmem⟩
      beta_reduce
      rw [hΦy]
      change ‖ι (Matrix.trace ((σ _ : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]))‖ ^ 2 = _
      rw [htr', map_add]
      have key := norm_add_sq_of_norm_eq h1 h2 (s := r ^ n) (by positivity)
      have hpn : (p : ℝ) ^ n = (r ^ n) ^ 2 := by rw [hpr]; ring
      rw [key, hpn]
    refine hcongr.trans ((frobSum_const_add_mul f x _ _ (fun g => (Φ g).re) hn).trans ?_)
    rw [frobSum_re f x Φ hn]
  have hdecay : ∀ k : ℕ, 1 ≤ k → |1 + 2 * (ε * u ^ k).re| ≤ |C₃ + 2 * C₂ + 2 * C₁| * (1 / r) ^ k := by
    intro k hk
    have hn : 1 ≤ m * k := Nat.mul_pos hm0 hk
    have hmn : m ∣ m * k := dvd_mul_right m k
    have hdiv : m * k / m = k := Nat.mul_div_cancel_left k hm0
    set n := m * k with hn_def
    have hS := hM n hn
    have hD' := hD n hn
    have hZ := hcross n hn hmn
    rw [hdiv] at hZ
    have hmo := hmoment n hn hmn
    set S := frobSum f x (fun g => ‖ι (Matrix.trace ((σ g : GL (Fin 2) ℚ_[ℓ]) :
        Matrix (Fin 2) (Fin 2) ℚ_[ℓ]))‖ ^ 2) n
    set D := frobSum f x (fun _ => (1 : ℝ)) n
    set Z := frobSum f x Φ n
    set A : ℝ := r ^ n with hA
    have hA0 : 0 < A := by positivity
    have hP : (p : ℝ) ^ n = A ^ 2 := by rw [hpr, hA]; ring
    have hP2 : (p : ℝ) ^ (2 * n) = A ^ 4 := by rw [hpr, hA]; ring
    have hr3 : r ^ (3 * n) = A ^ 3 := by rw [hA]; ring
    rw [hP2, hr3] at hS
    rw [hP] at hD'
    have hZre : |Z.re - (ε * u ^ k).re * (p : ℝ) ^ n| ≤ C₁ * A := hZ
    rw [hP] at hZre hmo
    set a := (ε * u ^ k).re
    have hid : A ^ 4 * (1 + 2 * a) = (S - A ^ 4) - 2 * A ^ 2 * (D - A ^ 2)
        - 2 * A ^ 2 * (Z.re - a * A ^ 2) := by rw [hmo]; ring
    have hb : |A ^ 4 * (1 + 2 * a)| ≤ |C₃ + 2 * C₂ + 2 * C₁| * A ^ 3 := by
      rw [hid]
      have h1 := abs_sub (S - A ^ 4 - 2 * A ^ 2 * (D - A ^ 2)) (2 * A ^ 2 * (Z.re - a * A ^ 2))
      have h2 := abs_sub (S - A ^ 4) (2 * A ^ 2 * (D - A ^ 2))
      have e1 : |2 * A ^ 2 * (D - A ^ 2)| = 2 * A ^ 2 * |D - A ^ 2| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * A ^ 2)]
      have e2 : |2 * A ^ 2 * (Z.re - a * A ^ 2)| = 2 * A ^ 2 * |Z.re - a * A ^ 2| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * A ^ 2)]
      have i1 : 2 * A ^ 2 * |D - A ^ 2| ≤ 2 * A ^ 2 * (C₂ * A) :=
        mul_le_mul_of_nonneg_left hD' (by positivity)
      have i2 : 2 * A ^ 2 * |Z.re - a * A ^ 2| ≤ 2 * A ^ 2 * (C₁ * A) :=
        mul_le_mul_of_nonneg_left hZre (by positivity)
      have hc : (C₃ + 2 * C₂ + 2 * C₁) * A ^ 3 ≤ |C₃ + 2 * C₂ + 2 * C₁| * A ^ 3 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      nlinarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < A ^ 4)] at hb
    have hb2 : |1 + 2 * a| * A ≤ |C₃ + 2 * C₂ + 2 * C₁| := by
      have : (|1 + 2 * a| * A) * A ^ 3 ≤ |C₃ + 2 * C₂ + 2 * C₁| * A ^ 3 := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hb3 : |1 + 2 * a| ≤ |C₃ + 2 * C₂ + 2 * C₁| * (1 / r) ^ n := by
      rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity : 0 < r ^ n)]
      exact hb2
    refine hb3.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hr0]; exact hr1.le)
      (Nat.le_mul_of_pos_left k hm0)
  exact false_of_decay ε u hε hu _ (1 / r) (by positivity)
    (by rw [div_lt_one hr0]; exact hr1) hdecay

end DirichletWeylBound.CharSum.NoStableLine
