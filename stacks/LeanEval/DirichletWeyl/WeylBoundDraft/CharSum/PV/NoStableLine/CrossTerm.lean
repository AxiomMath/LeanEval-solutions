module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.CrossTermData
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.CrossTermSheaf
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Conjugates
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.BaseChangeSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.InvariantLine
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import LeanEval.DirichletWeyl.Weil.LinearAlgebra.Charpoly.PointCountPositivity

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# NS-c (V3b, cross term): trace formula for a unit-weight rank-one character on `U`

For a continuous character `θ` of the index-`m` subgroup `H ⊆ π₁(U)` (`m ∈ {1,2}`; i.e. a rank-one
lisse sheaf on `U_{𝔽_{p^m}}`) with `|θ(F)| = 1` at all Frobenius, the point sum over `U(𝔽_{p^n})`
is `ε · u^{n/m} · p^n + O(p^{n/2})` with `ε ∈ {0,1}` and `|u| = 1`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.NoStableLine

variable {p : ℕ} [Fact p.Prime] {U : Scheme.{0}} [ConnectedSpace U]
  (f : U ⟶ Spec (.of (ZMod p))) [LocallyOfFiniteType f] (x : GeometricPoint U)
  (ℓ : ℕ) [Fact ℓ.Prime]

theorem frobSum_eq_frobSumK {R : Type*} [NonAssocSemiring R] (Φ : EtaleFundamentalGroup U x → R)
    (n : ℕ) : frobSum f x Φ n = frobSumK f x Φ n := rfl

/-- **(NS-c, sorried leaf c1, field-generic: `m = 1`, over a finite field `k` with `q = #k`)**
Here `H` contains every `F_y^k`; the rank-one sheaf `𝓛_θ` on `U`
(`restrictScalarsRepCoefficientSheaf`/
`representationSheaf`; this needs `θ` to extend to a continuous character of `π₁(U)`, which is
automatic when `H` is open, as in the output of `exists_splitting_of_stableLine`).  Trace formula on
`U` (generic analogue of `Sheaf.traceFormula_closed`), `weightBound` for `H^0_c`, `H^1_c`,
coinvariants for `H^2_c`, `H^i_c = 0` outside `[0,2]` (`dim U = 1`).  The `CrossTermData 1 q` is
used with `q = #k` (weights `≤ √q`, `H^2_c` of weight `q`). -/
theorem exists_crossTermData_one_field {k : Type} [Field k] [Finite k] {U : Scheme.{0}}
    [ConnectedSpace U] (f : U ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint U)
    (ℓ : ℕ) [Fact ℓ.Prime] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap k (AlgebraicClosure k)))))]
    (hℓ : ¬ ℓ ∣ Nat.card k)
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] (ι' : E →+* ℂ)
    (H : Subgroup (EtaleFundamentalGroup U x)) (hHtop : H = ⊤)
    (hH : ∀ (y : closedPoints U) (k : ℕ), geometricFrobeniusFamily f x y ^ k ∈ H)
    (θ : H →* Eˣ) (hθ : Continuous θ)
    (hunit : ∀ (y : closedPoints U) (k : ℕ), 0 < k → ∀ h : geometricFrobeniusFamily f x y ^ k ∈ H,
      IsUnitAtConj ℓ ι' ((θ ⟨_, h⟩ : Eˣ) : E)) :
    Nonempty (CrossTermData 1 (Nat.card k) E ι'
      (frobSumK f x (extendByZero H (fun g => ι' ((θ g : Eˣ) : E))))) := by
  subst hHtop
  classical
  letI : Fintype k := Fintype.ofFinite k
  haveI : IsNoetherian U := by
    have := LocallyOfFiniteType.isLocallyNoetherian f
    have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace f
    exact ⟨⟩
  obtain ⟨p, hpc⟩ := CharP.exists k
  haveI : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  obtain ⟨n, -, hcard⟩ := FiniteField.card k p
  have hcard' : Nat.card k = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have hℓp : ℓ ≠ p := by
    rintro rfl
    exact hℓ (hcard' ▸ dvd_pow_self ℓ n.pos.ne')
  let θ' : EtaleFundamentalGroup U x →* Eˣ := θ.comp Subgroup.topEquiv.symm.toMonoidHom
  have hθ' : Continuous θ' := hθ.comp (Continuous.subtype_mk continuous_id _)
  have key := crossTermData_one_field_aux f x ℓ p n hcard hℓp E ι' θ' hθ'
    (fun y k hk => hunit y k hk (Subgroup.mem_top _))
  have hext : extendByZero (⊤ : Subgroup (EtaleFundamentalGroup U x))
      (fun g => ι' ((θ g : Eˣ) : E)) = fun g => ι' ((θ' g : Eˣ) : E) := by
    funext g
    simp only [extendByZero, θ', dite_eq_left (Subgroup.mem_top g)]
    rfl
  rw [hext, hcard']
  exact key

/-- **(NS-c c1: `m = 1`, over `𝔽_p`)** Special case of `exists_crossTermData_one_field`. -/
theorem exists_crossTermData_one [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))]
    (hℓ : ℓ ≠ p) 
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] (ι' : E →+* ℂ)
    (H : Subgroup (EtaleFundamentalGroup U x))
    (_hHN : (etaleFundamentalGroupMap f x).toMonoidHom.ker ≤ H) (hHidx : H.index = 1)
    (hH : ∀ (y : closedPoints U) (k : ℕ), 1 ∣ residueDegree f y.1 * k →
        geometricFrobeniusFamily f x y ^ k ∈ H)
    (θ : H →* Eˣ) (hθ : Continuous θ)
    (hunit : ∀ (y : closedPoints U) (k : ℕ), 0 < k → ∀ h : geometricFrobeniusFamily f x y ^ k ∈ H,
      1 ∣ residueDegree f y.1 * k → IsUnitAtConj ℓ ι' ((θ ⟨_, h⟩ : Eˣ) : E)) :
    Nonempty (CrossTermData 1 p E ι'
      (frobSum f x (extendByZero H (fun g => ι' ((θ g : Eˣ) : E))))) := by
  have hc : Nat.card (ZMod p) = p := Nat.card_zmod p
  have hℓ' : ¬ ℓ ∣ Nat.card (ZMod p) := by
    rw [hc]
    intro h
    exact hℓ ((Nat.prime_dvd_prime_iff_eq (Fact.out) (Fact.out)).1 h)
  have := exists_crossTermData_one_field f x ℓ hℓ' E ι' H (Subgroup.index_eq_one.mp hHidx) (fun y k
      => hH y k (one_dvd _)) θ hθ
    (fun y k hk h => hunit y k hk h (one_dvd _))
  rw [hc] at this
  exact this

/-- **(NS-c c2 bridge, sorried; REDESIGNED in)** Index-2 base change to `𝔽_{p²}`.

`H ⊆ π₁(U)` is the index-two subgroup `π₁(U_{𝔽_{p²}})` (containing the geometric part and all
`F_y^k`
with `2 ∣ deg y · k`), `θ : H → Eˣ` a character which is *swap-inverted* (`θ(g h g⁻¹) = θ(h)⁻¹` for
`g ∉ H`, i.e. the second constituent of the induced representation is `θ^φ = θ⁻¹`; this is what
`exists_splitting_of_stableLine` provides).  Then there is a connected smooth curve
`U' = U_{𝔽_{p²}}`
(geometric fibre connected), a base point `x'`, `H' = ⊤` and `θ' = θ|_{π₁(U')}` with unit weight
along
all conjugates, such that the point sums over `U'(𝔽_{p^{2n}})` of `θ'` equal the point sums over
`U(𝔽_{p^{2n}})` of the *real part* `Re ι'θ` (extended by zero):
`Σ_{y', deg' ∣ n} deg' θ'(F_{y'}^{n/deg'}) = Σ_{y, deg y ∣ 2n} deg y · Re ι'θ(F_y^{2n/deg y})`.

Proof idea.  For `y` of even degree `d = 2e` there are two points `y', y''` of degree `e` of `U'`
with `F_{y'} = a F_y a⁻¹` (`a ∈ H`), `F_{y''} = b F_y b⁻¹` (`b ∉ H`)
(`exists_etaleFundamentalGroupMap_element_eq_conj_pow`), so their contribution is
`e (θ + θ^φ)(F_y^{2n/d}) = 2e Re θ(F_y^{2n/d})` (`θ^φ = θ⁻¹ = conj θ` at unit weight along `ι'`);
for `y` of odd degree `d` there is one point `y'` of degree `d` with `F_{y'} ~ F_y²`, the exponent
`2n/d` is even and `θ(F_y^{2n/d})` is unchanged by conjugation by `F_y`, so the contribution is
`d θ(F_y^{2n/d}) = d Re θ(F_y^{2n/d})` (for such elements `θ^φ = θ` and `θ^φ = θ⁻¹` force `θ = ±1`
real). Both sides equal `½ Σ_y deg y · Tr(Ind θ)(F_y^{2n/deg y})`. -/
theorem exists_baseChange_two [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] (ι' : E →+* ℂ)
    (H : Subgroup (EtaleFundamentalGroup U x))
    (hHN : (etaleFundamentalGroupMap f x).toMonoidHom.ker ≤ H) (hHidx : H.index = 2)
    (hH : ∀ (y : closedPoints U) (k : ℕ), 2 ∣ residueDegree f y.1 * k →
        geometricFrobeniusFamily f x y ^ k ∈ H)
    (θ : H →* Eˣ) (hθ : Continuous θ) (hsymm : SwapInv H θ)
    (hunit : ∀ (y : closedPoints U) (k : ℕ), 0 < k → ∀ h : geometricFrobeniusFamily f x y ^ k ∈ H,
      2 ∣ residueDegree f y.1 * k → IsUnitAtConj ℓ ι' ((θ ⟨_, h⟩ : Eˣ) : E)) :
    ∃ (U' : Scheme.{0}) (_ : ConnectedSpace U') (f' : U' ⟶ Spec (.of (GaloisField p 2)))
      (_ : LocallyOfFiniteType f') (_ : QuasiCompact f') (_ : IsSeparated f')
      (_ : SmoothOfRelativeDimension 1 f')
      (_ : ConnectedSpace ↥(Limits.pullback f' (Spec.map (CommRingCat.ofHom
        (algebraMap (GaloisField p 2) (AlgebraicClosure (GaloisField p 2))))))),
    ∃ (x' : GeometricPoint U') (H' : Subgroup (EtaleFundamentalGroup U' x')) (_ : H' = ⊤)
      (_ : ∀ (y : closedPoints U') (k : ℕ), geometricFrobeniusFamily f' x' y ^ k ∈ H')
      (θ' : H' →* Eˣ) (_ : Continuous θ')
      (_ : ∀ (y : closedPoints U') (k : ℕ), 0 < k →
        ∀ h : geometricFrobeniusFamily f' x' y ^ k ∈ H',
          IsUnitAtConj ℓ ι' ((θ' ⟨_, h⟩ : Eˣ) : E)),
      ∀ n : ℕ, 1 ≤ n →
        frobSumK f' x' (extendByZero H' (fun g => ι' ((θ' g : Eˣ) : E))) n =
          ((frobSum f x (fun g => (extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) g).re)
            (2 * n) : ℝ) : ℂ) := by
  obtain ⟨U', hU'c, f', hlft, hqc, hsep, hsm, hconn, g, x', hx, hg⟩ :=
    exists_baseChangeCurve f x
  subst hx
  obtain ⟨hrange, -⟩ := baseChange_range f g hg x' H hHN hHidx
  let πh := etaleFundamentalGroupMap g x'
  let θfull : EtaleFundamentalGroup U' x' →* Eˣ := θ.comp (πh.toMonoidHom.codRestrict H hrange)
  have hθfull : Continuous θfull := hθ.comp (πh.continuous.subtype_mk hrange)
  let θ' : (⊤ : Subgroup (EtaleFundamentalGroup U' x')) →* Eˣ := θfull.comp (Subgroup.subtype ⊤)
  refine ⟨U', hU'c, f', hlft, hqc, hsep, hsm, hconn, x', ⊤, rfl,
    fun _ _ => Subgroup.mem_top _, θ', hθfull.comp continuous_subtype_val, ?_, ?_⟩
  · intro y' k hk h
    obtain ⟨h0, hh⟩ := bc_pi_frob_pow f g hg x' y'
    have hdeg := baseChange_deg f g hg y'
    have he := bcDeg_ne_zero f g hg y'
    have hdvd : 2 ∣ residueDegree f (cpMap f g hg y').1 * (bcDeg f g hg y' * k) :=
      ⟨residueDegree f' y'.1 * k, by rw [← mul_assoc, ← hdeg]; ring⟩
    have hFm := hH (cpMap f g hg y') (bcDeg f g hg y' * k) hdvd
    have hu0 := hunit (cpMap f g hg y') (bcDeg f g hg y' * k)
      (Nat.pos_of_ne_zero (mul_ne_zero he hk.ne')) hFm hdvd
    have hc : h0 * geometricFrobeniusFamily f (x'.map g) (cpMap f g hg y') ^ (bcDeg f g hg y' * k)
        * h0⁻¹ ∈ H := by
      rw [← hh k]; exact hrange _
    have heq : (⟨πh (geometricFrobeniusFamily f' x' y' ^ k), hrange _⟩ : H) = ⟨_, hc⟩ :=
      Subtype.ext (hh k)
    show IsUnitAtConj ℓ ι' ((θ ⟨πh (geometricFrobeniusFamily f' x' y' ^ k), hrange _⟩ : Eˣ) : E)
    rw [heq]
    rcases swapInv_conj hsymm h0 _ hFm hc with h1 | h1
    · rw [h1]; exact hu0
    · rw [h1, Units.val_inv_eq_inv_val]; exact hu0.inv
  · intro n hn
    have hfun : extendByZero (⊤ : Subgroup (EtaleFundamentalGroup U' x'))
        (fun g : (⊤ : Subgroup (EtaleFundamentalGroup U' x')) => ι' ((θ' g : Eˣ) : E)) =
        fun γ => extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) (πh γ) := by
      funext γ
      simp only [extendByZero]
      rw [dite_eq_left (Subgroup.mem_top γ), dite_eq_left (hrange γ)]
      rfl
    rw [hfun]
    exact baseChange_frobSum_eq f g hg x' ℓ E ι' H hHN hHidx hH θ hsymm hunit n hn

/-- **(NS-c, leaf c2: `m = 2`)** Reduce to `m = 1` over `𝔽_{p²}` via `exists_baseChange_two` and
`exists_crossTermData_one_field`.  The point sums are those of the real part `Re ι'θ`. -/
theorem exists_crossTermData_two [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))]
    (hℓ : ℓ ≠ p)
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] (ι' : E →+* ℂ)
    (H : Subgroup (EtaleFundamentalGroup U x))
    (hHN : (etaleFundamentalGroupMap f x).toMonoidHom.ker ≤ H) (hHidx : H.index = 2)
    (hH : ∀ (y : closedPoints U) (k : ℕ), 2 ∣ residueDegree f y.1 * k →
        geometricFrobeniusFamily f x y ^ k ∈ H)
    (θ : H →* Eˣ) (hθ : Continuous θ) (hsymm : SwapInv H θ)
    (hunit : ∀ (y : closedPoints U) (k : ℕ), 0 < k → ∀ h : geometricFrobeniusFamily f x y ^ k ∈ H,
      2 ∣ residueDegree f y.1 * k → IsUnitAtConj ℓ ι' ((θ ⟨_, h⟩ : Eˣ) : E)) :
    Nonempty (CrossTermData 2 p E ι'
      (fun N => ((frobSum f x (fun g => (extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) g).re)
        N : ℝ) : ℂ))) := by
  obtain ⟨U', _, f', _, _, _, _, _, x', H', hH'top, hH', θ', hθ', hu', hsum⟩ :=
    exists_baseChange_two f x ℓ E ι' H hHN hHidx hH θ hθ hsymm hunit
  have hcard : Nat.card (GaloisField p 2) = p ^ 2 := by
    exact GaloisField.card p 2 (by norm_num)
  have hℓ' : ¬ ℓ ∣ Nat.card (GaloisField p 2) := by
    rw [hcard]
    intro h
    exact hℓ ((Nat.prime_dvd_prime_iff_eq (Fact.out) (Fact.out)).1
      ((Nat.Prime.dvd_of_dvd_pow (Fact.out) h)))
  obtain ⟨D⟩ : Nonempty (CrossTermData 1 (p ^ 2) E ι'
      (frobSumK f' x' (extendByZero H' (fun g => ι' ((θ' g : Eˣ) : E))))) := by
    have := exists_crossTermData_one_field f' x' ℓ hℓ' E ι' H' hH'top hH' θ' hθ' hu'
    rwa [hcard] at this
  refine ⟨@CrossTermData.mk 2 p E _ ι' _ D.V0 D.V1 D.V2 D.a0 D.a1 D.a2 D.m0 D.m1 D.m2 D.f0 D.f1 D.f2
    D.φ0 D.φ1 D.φ2 (fun k hk => ?_) D.root0 (fun z hz => ?_) D.finrank2 (fun z hz => ?_)⟩
  · rw [← hsum k hk]
    simpa using D.trace_formula k hk
  · refine (D.root1 z hz).trans (le_of_eq ?_)
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [pow_one, Nat.cast_pow, Real.sqrt_sq hp, Real.sq_sqrt hp]
  · simpa using D.root2 z hz

/-- A line (or zero) with all Frobenius eigenvalues of absolute value `R`: traces of powers are
`ε u^k R^k`. -/
theorem exists_trace_pow_of_finrank_le_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ι : K →+* ℂ) (φ : Module.End K V) (R : ℝ) (hR : 0 < R)
    (h1 : Module.finrank K V ≤ 1)
    (hroot : ∀ z, (φ.charpoly.map ι).IsRoot z → ‖z‖ = R) :
    ∃ ε u : ℂ, (ε = 0 ∨ ε = 1) ∧ ‖u‖ = 1 ∧
      ∀ k : ℕ, ι (LinearMap.trace K V (φ ^ k)) = ε * u ^ k * (R : ℂ) ^ k := by
  have hne : φ.charpoly.map ι ≠ 0 := (φ.charpoly_monic.map ι).ne_zero
  have hcard : (φ.charpoly.map ι).roots.card = Module.finrank K V := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_map, LinearMap.charpoly_natDegree]
  simp_rw [LinearMap.map_trace_pow_eq_sum_roots_charpoly_map_pow]
  obtain h | h : Module.finrank K V = 0 ∨ Module.finrank K V = 1 := by omega
  · rw [h, Multiset.card_eq_zero] at hcard
    exact ⟨0, 1, Or.inl rfl, by simp, fun k => by simp [hcard]⟩
  · rw [h, Multiset.card_eq_one] at hcard
    obtain ⟨z, hz⟩ := hcard
    have hzr : (φ.charpoly.map ι).IsRoot z :=
      (Polynomial.mem_roots hne).1 (by rw [hz]; simp)
    have hzn := hroot z hzr
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    refine ⟨1, z / R, Or.inr rfl, ?_, fun k => ?_⟩
    · rw [norm_div, hzn, Complex.norm_real, Real.norm_of_nonneg hR.le, div_self hR.ne']
    · rw [hz]; simp [div_pow]; field_simp

/-- A `CrossTermData m p E ι' S` gives `S (m k) = ε u^k p^{mk} + O(√p^{mk})`. -/
theorem CrossTermData.exists_bound {m : ℕ} {E : Type} [Field E] {ι' : E →+* ℂ} {S : ℕ → ℂ}
    (D : CrossTermData m p E ι' S) (_hm0 : 0 < m) :
    ∃ (ε u : ℂ) (C : ℝ), (ε = 0 ∨ ε = 1) ∧ ‖u‖ = 1 ∧ ∀ k : ℕ, 1 ≤ k →
      ‖S (m * k) - ε * u ^ k * (p : ℂ) ^ (m * k)‖ ≤ C * Real.sqrt p ^ (m * k) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ε, u, hε, hu, h2⟩ := exists_trace_pow_of_finrank_le_one ι' D.φ2 ((p : ℝ) ^ m)
    (pow_pos hp m) D.finrank2 D.root2
  have hs1 : (1 : ℝ) ≤ Real.sqrt p ^ m := by
    have : (1 : ℝ) ≤ Real.sqrt p := by
      rw [Real.one_le_sqrt]; exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact one_le_pow₀ this
  refine ⟨ε, u, (Module.finrank E D.V0 + Module.finrank E D.V1 : ℕ), hε, hu, ?_⟩
  intro k hk
  rw [D.trace_formula k hk, h2 k]
  have e : ε * u ^ k * (p : ℂ) ^ (m * k) = ε * u ^ k * (((p : ℝ) ^ m : ℝ) : ℂ) ^ k := by
    push_cast; rw [pow_mul]
  rw [e]
  have b0 := LinearMap.norm_map_trace_pow_le ι' D.φ0 D.root0 k
  have b1 := LinearMap.norm_map_trace_pow_le ι' D.φ1 D.root1 k
  have hpow : Real.sqrt p ^ (m * k) = (Real.sqrt p ^ m) ^ k := pow_mul _ _ _
  rw [hpow]
  have hk1 : (1 : ℝ) ≤ (Real.sqrt p ^ m) ^ k := one_le_pow₀ hs1
  calc _ = ‖ι' (LinearMap.trace E D.V0 (D.φ0 ^ k)) - ι' (LinearMap.trace E D.V1 (D.φ1 ^ k))‖ := by
        congr 1; ring
    _ ≤ ‖ι' (LinearMap.trace E D.V0 (D.φ0 ^ k))‖ + ‖ι' (LinearMap.trace E D.V1 (D.φ1 ^ k))‖ :=
        norm_sub_le _ _
    _ ≤ Module.finrank E D.V0 * 1 ^ k + Module.finrank E D.V1 * (Real.sqrt p ^ m) ^ k :=
        add_le_add b0 b1
    _ ≤ _ := by
        rw [one_pow, mul_one, Nat.cast_add, add_mul]
        have : (0:ℝ) ≤ Module.finrank E D.V0 := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hk1 this]

/-- **(NS-c)** Cross-term estimate: for a unit-weight (along all conjugates) rank-one character `θ`
of the index-`m` subgroup `H` (swap-inverted if `m = 2`), the real part of the point sum over
`U(𝔽_{p^n})`, `m ∣ n`, is `Re(ε u^{n/m}) p^n + O(p^{n/2})`.  Assembled from the cohomological input
`exists_crossTermData_one` (`m = 1`) and `exists_crossTermData_two` (`m = 2`). -/
theorem crossTerm_asymptotic [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))]
    (hℓ : ℓ ≠ p) (m : ℕ) (hm : m = 1 ∨ m = 2)
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] (ι' : E →+* ℂ)
    (H : Subgroup (EtaleFundamentalGroup U x))
    (hHN : (etaleFundamentalGroupMap f x).toMonoidHom.ker ≤ H) (hHidx : H.index = m)
    (hH : ∀ (y : closedPoints U) (k : ℕ), m ∣ residueDegree f y.1 * k →
        geometricFrobeniusFamily f x y ^ k ∈ H)
    (θ : H →* Eˣ) (hθ : Continuous θ) (hsymm : SwapInv H θ)
    (hunit : ∀ (y : closedPoints U) (k : ℕ), 0 < k → ∀ h : geometricFrobeniusFamily f x y ^ k ∈ H,
      m ∣ residueDegree f y.1 * k → IsUnitAtConj ℓ ι' ((θ ⟨_, h⟩ : Eˣ) : E)) :
    ∃ (ε u : ℂ) (C : ℝ), (ε = 0 ∨ ε = 1) ∧ ‖u‖ = 1 ∧ ∀ n : ℕ, 1 ≤ n → m ∣ n →
      |(frobSum f x (extendByZero H (fun g => ι' ((θ g : Eˣ) : E))) n).re -
          (ε * u ^ (n / m)).re * (p : ℝ) ^ n| ≤ C * Real.sqrt p ^ n := by
  have hm0 : 0 < m := by omega
  have hre : ∀ (z w : ℂ), |z.re - w.re| ≤ ‖z - w‖ := fun z w => by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  rcases hm with rfl | rfl
  · obtain ⟨D⟩ := exists_crossTermData_one f x ℓ hℓ E ι' H hHN hHidx hH θ hθ hunit
    obtain ⟨ε, u, C, hε, hu, hb⟩ := D.exists_bound (m := 1) one_pos
    refine ⟨ε, u, C, hε, hu, fun n hn _ => ?_⟩
    have := hb n hn
    rw [one_mul] at this
    rw [Nat.div_one]
    refine le_trans ?_ this
    have hc : (ε * u ^ n).re * (p : ℝ) ^ n = ((ε * u ^ n) * (p : ℂ) ^ n).re := by
      rw [← Complex.re_mul_ofReal]; push_cast; rfl
    rw [hc]; exact hre _ _
  · obtain ⟨D⟩ := exists_crossTermData_two f x ℓ hℓ E ι' H hHN hHidx hH θ hθ hsymm hunit
    obtain ⟨ε, u, C, hε, hu, hb⟩ := D.exists_bound (m := 2) two_pos
    refine ⟨ε, u, C, hε, hu, fun n hn hmn => ?_⟩
    obtain ⟨k, rfl⟩ := hmn
    have hk : 1 ≤ k := by omega
    have := hb k hk
    rw [Nat.mul_div_cancel_left _ two_pos]
    rw [← frobSum_re f x _ hn]
    refine le_trans ?_ this
    have hc : (ε * u ^ k).re * (p : ℝ) ^ (2 * k) = ((ε * u ^ k) * (p : ℂ) ^ (2 * k)).re := by
      rw [← Complex.re_mul_ofReal]; push_cast; rfl
    rw [hc]
    have := hre ((fun N => ((frobSum f x (fun g => (extendByZero H (fun g => ι' ((θ g : Eˣ) : E))
        g).re)
        N : ℝ) : ℂ)) (2 * k)) ((ε * u ^ k) * (p : ℂ) ^ (2 * k))
    simpa using this

end DirichletWeylBound.CharSum.NoStableLine
