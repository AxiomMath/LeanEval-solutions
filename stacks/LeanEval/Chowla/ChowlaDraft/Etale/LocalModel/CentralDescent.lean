import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.CentralGm

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The central fibre: homogeneous scaling, projectivisation, Frobenius datum

Second part of `LocalModel.Central`: odd case via the scaling action, the Vandermonde
projectivisation, descent to `V`, and the Frobenius datum / dimension bound.
-/

section

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial TensorProduct

universe u

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- Evaluating a homogeneous polynomial of degree `d` at `c • y` gives `c ^ d` times the value at `y`. -/
theorem aeval_smul_homog {T σ : Type*} [CommRing T] [Algebra k T] [Fintype σ]
    (G : MvPolynomial σ k) {d : ℕ} (hG : G.IsHomogeneous d) (c : T) (y : σ → T) :
    aeval (fun j => c * y j) G = c ^ d * aeval y G := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := hG (mem_support_iff.mp hm)
  have h2 : ∑ i, m i = d := by
    rw [← h]; simp [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h2]
  ring

/-- The `k`-algebra map `k[x_0,…,x_n] → T`, `x_0 ↦ a`, `x_{j+1} ↦ c · x_{j+1}`. -/
noncomputable def scaleHom {n : ℕ} {T : Type*} [CommRing T] [Algebra k T]
    [Algebra (MvPolynomial (Fin (n + 1)) k) T] (a c : T) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] T :=
  aeval (Fin.cons (α := fun _ => T) a fun j : Fin n =>
    c * algebraMap (MvPolynomial (Fin (n + 1)) k) T (X j.succ : MvPolynomial (Fin (n + 1)) k))

section
variable {n : ℕ} {T : Type*} [CommRing T] [Algebra k T]
    [Algebra (MvPolynomial (Fin (n + 1)) k) T]
    [IsScalarTower k (MvPolynomial (Fin (n + 1)) k) T]

/-- `scaleHom a c` sends the variable `X 0` to `a`. -/
@[simp] theorem scaleHom_X_zero (a c : T) : scaleHom (n := n) a c (X 0 : MvPolynomial (Fin (n + 1)) k) = a := by
  simp [scaleHom]

/-- `scaleHom a c` sends the variable `X (j+1)` to `c` times that variable (scaling the last `n` coordinates). -/
@[simp] theorem scaleHom_X_succ (a c : T) (j : Fin n) :
    scaleHom (n := n) a c (X j.succ : MvPolynomial (Fin (n + 1)) k) =
      c * algebraMap (MvPolynomial (Fin (n + 1)) k) T (X j.succ : MvPolynomial (Fin (n + 1)) k) := by
  simp [scaleHom]

/-- `scaleHom` multiplies a lifted homogeneous polynomial of degree `d` by `c ^ d`. -/
theorem scaleHom_liftSucc (a c : T) (G : MvPolynomial (Fin n) k) {d : ℕ}
    (hG : G.IsHomogeneous d) :
    scaleHom a c (liftSucc G) =
      c ^ d * algebraMap (MvPolynomial (Fin (n + 1)) k) T (liftSucc G) := by
  have h1 : IsScalarTower.toAlgHom k (MvPolynomial (Fin (n + 1)) k) T =
      aeval (fun i => algebraMap (MvPolynomial (Fin (n + 1)) k) T (X i)) :=
    MvPolynomial.algHom_ext fun i => by simp
  have h2 : algebraMap (MvPolynomial (Fin (n + 1)) k) T (liftSucc G) =
      aeval (fun j : Fin n => algebraMap (MvPolynomial (Fin (n + 1)) k) T (X j.succ : MvPolynomial (Fin (n + 1)) k)) G := by
    have := congrArg (fun f => f (liftSucc G)) h1
    simp only [IsScalarTower.coe_toAlgHom'] at this
    rw [this, liftSucc, aeval_rename]; rfl
  rw [h2, liftSucc, scaleHom, aeval_rename]
  simpa using aeval_smul_homog G hG c
    (fun j : Fin n => algebraMap (MvPolynomial (Fin (n + 1)) k) T (X j.succ : MvPolynomial (Fin (n + 1)) k))

end

/-- `AlgHom` version of `IsLocalization.Away.lift`. -/
noncomputable def awayLift {R T : Type*} [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
    (g : R) (f : R →ₐ[k] T) (hf : IsUnit (f g)) : Localization.Away g →ₐ[k] T :=
  { IsLocalization.Away.lift g hf with
    commutes' := fun r => by
      simp [IsScalarTower.algebraMap_apply k R (Localization.Away g), IsLocalization.Away.lift_eq] }

/-- Computation rule for `awayLift`. -/
theorem awayLift_algebraMap {R T : Type*} [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
    (g : R) (f : R →ₐ[k] T) (hf : IsUnit (f g)) (r : R) :
    awayLift g f hf (algebraMap R (Localization.Away g) r) = f r :=
  IsLocalization.Away.lift_eq g hf r

/-- The rescaling `x_j ↦ x_j / x_0` (the `𝔾_m`-action isomorphism
`𝔾_m × U_G ≅ 𝔾_m × U_G`) identifies `U_{x_0² G}` with `U_{x_0 G}`, carrying `x_0² G` to
`x_0 G` times a square of a unit, for `G` homogeneous of odd degree. -/
theorem exists_algEquiv_scale {n d : ℕ} (G : MvPolynomial (Fin n) k) (hG : G.IsHomogeneous d)
    (hd : Odd d) :
    ∃ (e : PrincipalOpenRing k (n + 1) (X 0 ^ 2 * liftSucc G) ≃ₐ[k]
        PrincipalOpenRing k (n + 1) (X 0 * liftSucc G))
      (u : (PrincipalOpenRing k (n + 1) (X 0 * liftSucc G))ˣ),
      e (algebraMap _ _ (X 0 ^ 2 * liftSucc G)) =
        algebraMap _ _ (X 0 * liftSucc G) * (u : PrincipalOpenRing k (n + 1) (X 0 * liftSucc G)) ^ 2 := by
  classical
  obtain ⟨m, rfl⟩ := hd
  have hAu : IsUnit (algebraMap (MvPolynomial (Fin (n + 1)) k)
      (PrincipalOpenRing k (n + 1) (X 0 * liftSucc G)) (X 0 * liftSucc G)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hBu : IsUnit (algebraMap (MvPolynomial (Fin (n + 1)) k)
      (PrincipalOpenRing k (n + 1) (X 0 ^ 2 * liftSucc G)) (X 0 ^ 2 * liftSucc G)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, IsUnit.mul_iff] at hAu hBu
  have hA0 := hAu.1
  have hB0 : IsUnit (algebraMap (MvPolynomial (Fin (n + 1)) k)
      (PrincipalOpenRing k (n + 1) (X 0 ^ 2 * liftSucc G)) (X 0)) := by
    rw [map_pow] at hBu; exact (isUnit_pow_iff two_ne_zero).mp hBu.1
  obtain ⟨t, ht⟩ := hA0.exists_right_inv
  have hAg := hAu.2
  have hBg := hBu.2
  have htu : IsUnit t := ⟨⟨t, _, (mul_comm _ _).trans ht, ht⟩, rfl⟩
  set fe := scaleHom (k := k) (n := n) (T := PrincipalOpenRing k (n + 1) (X 0 * liftSucc G))
    (algebraMap (MvPolynomial (Fin (n + 1)) k) _ (X 0 : MvPolynomial (Fin (n + 1)) k)) t with hfe
  have hfe_val : fe (X 0 ^ 2 * liftSucc G : MvPolynomial (Fin (n + 1)) k) =
      algebraMap (MvPolynomial (Fin (n + 1)) k) _ (X 0 : MvPolynomial (Fin (n + 1)) k) ^ 2 * (t ^ (2 * m + 1) *
        algebraMap (MvPolynomial (Fin (n + 1)) k)
          (PrincipalOpenRing k (n + 1) (X 0 * liftSucc G)) (liftSucc G)) := by
    rw [map_mul, map_pow, hfe, scaleHom_X_zero, scaleHom_liftSucc _ _ G hG]
  have hfeU : IsUnit (fe (X 0 ^ 2 * liftSucc G : MvPolynomial (Fin (n + 1)) k)) := by
    rw [hfe_val]; exact (hA0.pow 2).mul ((htu.pow _).mul hAg)
  set fb := scaleHom (k := k) (n := n) (T := PrincipalOpenRing k (n + 1) (X 0 ^ 2 * liftSucc G))
    (algebraMap (MvPolynomial (Fin (n + 1)) k) _ (X 0 : MvPolynomial (Fin (n + 1)) k)) (algebraMap (MvPolynomial (Fin (n + 1)) k) _ (X 0 : MvPolynomial (Fin (n + 1)) k)) with hfb
  have hfbU : IsUnit (fb (X 0 * liftSucc G : MvPolynomial (Fin (n + 1)) k)) := by
    rw [map_mul, hfb, scaleHom_X_zero, scaleHom_liftSucc _ _ G hG]
    exact hB0.mul ((hB0.pow _).mul hBg)
  set e1 := awayLift _ fe hfeU with he1
  set e2 := awayLift _ fb hfbU with he2
  have e1a : ∀ x : MvPolynomial (Fin (n + 1)) k, e1 (algebraMap _ _ x) = fe x := fun x => awayLift_algebraMap _ _ _ x
  have e2a : ∀ x : MvPolynomial (Fin (n + 1)) k, e2 (algebraMap _ _ x) = fb x := fun x => awayLift_algebraMap _ _ _ x
  have e1X0 : e1 (algebraMap _ _ (X 0 : MvPolynomial (Fin (n + 1)) k)) =
      algebraMap _ _ (X 0 : MvPolynomial (Fin (n + 1)) k) := by
    rw [e1a, hfe, scaleHom_X_zero]
  have e1Xs : ∀ j : Fin n, e1 (algebraMap _ _ (X j.succ : MvPolynomial (Fin (n + 1)) k)) =
      t * algebraMap (MvPolynomial (Fin (n + 1)) k) _ (X j.succ : MvPolynomial (Fin (n + 1)) k) := by
    intro j; rw [e1a, hfe, scaleHom_X_succ]
  have e2X0 : e2 (algebraMap _ _ (X 0 : MvPolynomial (Fin (n + 1)) k)) =
      algebraMap _ _ (X 0 : MvPolynomial (Fin (n + 1)) k) := by
    rw [e2a, hfb, scaleHom_X_zero]
  have e2Xs : ∀ j : Fin n, e2 (algebraMap _ _ (X j.succ : MvPolynomial (Fin (n + 1)) k)) =
      algebraMap (MvPolynomial (Fin (n + 1)) k) _ (X 0 : MvPolynomial (Fin (n + 1)) k) *
      algebraMap (MvPolynomial (Fin (n + 1)) k) _ (X j.succ : MvPolynomial (Fin (n + 1)) k) := by
    intro j; rw [e2a, hfb, scaleHom_X_succ]
  have het : e2 t * algebraMap (MvPolynomial (Fin (n + 1)) k)
      (PrincipalOpenRing k (n + 1) (X 0 ^ 2 * liftSucc G)) (X 0 : MvPolynomial (Fin (n + 1)) k) = 1 := by
    have := congrArg e2 ht
    rw [map_mul, e2X0, map_one] at this
    linear_combination this
  have h12 : e2.comp e1 = AlgHom.id k _ := by
    have hk : (e2.comp e1).comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin (n + 1)) k)
        (PrincipalOpenRing k (n + 1) (X 0 ^ 2 * liftSucc G))) =
        (AlgHom.id k _).comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin (n + 1)) k)
        (PrincipalOpenRing k (n + 1) (X 0 ^ 2 * liftSucc G))) :=
      MvPolynomial.algHom_ext fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · show e2 (e1 (algebraMap _ _ _)) = algebraMap _ _ _
          rw [e1X0, e2X0]
        · show e2 (e1 (algebraMap _ _ _)) = algebraMap _ _ _
          rw [e1Xs, map_mul, e2Xs]
          linear_combination (algebraMap (MvPolynomial (Fin (n + 1)) k) _
            (X j.succ : MvPolynomial (Fin (n + 1)) k)) * het
    have := IsLocalization.ringHom_ext (Submonoid.powers (X 0 ^ 2 * liftSucc G : MvPolynomial (Fin (n + 1)) k))
      (j := ((e2.comp e1 : _ →ₐ[k] _) : _ →+* _)) (k := RingHom.id _)
      (RingHom.ext fun x => by exact DFunLike.congr_fun hk x)
    exact AlgHom.ext fun x => DFunLike.congr_fun this x
  have h21 : e1.comp e2 = AlgHom.id k _ := by
    have hk : (e1.comp e2).comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin (n + 1)) k)
        (PrincipalOpenRing k (n + 1) (X 0 * liftSucc G))) =
        (AlgHom.id k _).comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin (n + 1)) k)
        (PrincipalOpenRing k (n + 1) (X 0 * liftSucc G))) :=
      MvPolynomial.algHom_ext fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · show e1 (e2 (algebraMap _ _ _)) = algebraMap _ _ _
          rw [e2X0, e1X0]
        · show e1 (e2 (algebraMap _ _ _)) = algebraMap _ _ _
          rw [e2Xs, map_mul, e1X0, e1Xs]
          linear_combination (algebraMap (MvPolynomial (Fin (n + 1)) k) _
            (X j.succ : MvPolynomial (Fin (n + 1)) k)) * ht
    have := IsLocalization.ringHom_ext (Submonoid.powers (X 0 * liftSucc G : MvPolynomial (Fin (n + 1)) k))
      (j := ((e1.comp e2 : _ →ₐ[k] _) : _ →+* _)) (k := RingHom.id _)
      (RingHom.ext fun x => by exact DFunLike.congr_fun hk x)
    exact AlgHom.ext fun x => DFunLike.congr_fun this x
  refine ⟨AlgEquiv.ofAlgHom e1 e2 h21 h12, htu.unit ^ m, ?_⟩
  show e1 _ = _
  rw [e1a, hfe_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_mul]
  linear_combination (algebraMap (MvPolynomial (Fin (n + 1)) k) _
    (X 0 : MvPolynomial (Fin (n + 1)) k) * t ^ (2 * m) *
    algebraMap (MvPolynomial (Fin (n + 1)) k) _ (liftSucc G)) * ht

/-- **Core of the odd case** (general form): for `G` homogeneous of odd degree over an
algebraically closed field of characteristic `≠ 2`, `H^i_c(U_G, L_G) = 0`.  Proof: `𝔾_m` acts
freely on `U_G` by scaling, `L_G(λh) = L_G(λ^d) ⊗ L_G(h)` with `λ ↦ λ^d` non-trivial, Leray for
`U_G → U_G/𝔾_m` with fibres `𝔾_m` carrying the non-trivial Kummer sheaf, `H_c(𝔾_m, L_χ) = 0`.

Implemented via Künneth on `𝔾_m × U_G = U_{x_0² G}` and the rescaling isomorphism
`U_{x_0² G} ≅ U_{x_0 G}`. -/
theorem subsingleton_Hc_of_isHomogeneous_odd [IsAlgClosed k] [NeZero (ℓ : k)] (hℓ2 : ℓ ≠ 2)
    (hk : ringChar k ≠ 2) {n d : ℕ} (G : MvPolynomial (Fin n) k) (hG : G.IsHomogeneous d)
    (hd : Odd d) (i : ℤ) : Subsingleton (Kummer.Hc k ℓ G hk i) := by
  obtain ⟨e, u, he⟩ := exists_algEquiv_scale G hG hd
  obtain ⟨iso⟩ := Kummer.Hc_nonempty_iso_of_algEquiv ℓ (X 0 ^ 2 * liftSucc G)
    (X 0 * liftSucc G) hk e u he (i + 1)
  haveI : Subsingleton (Kummer.Hc k ℓ (X 0 * liftSucc G) hk (i + 1)) :=
    subsingleton_Hc_X_mul hℓ2 hk G (i + 1)
  haveI : Subsingleton (Kummer.Hc k ℓ (X 0 ^ 2 * liftSucc G) hk (i + 1)) :=
    iso.toLinearEquiv.toEquiv.subsingleton
  obtain ⟨f⟩ := nonempty_Hc_X_sq_mul_equiv (ℓ := ℓ) hk G (i + 1)
  have h : i + 1 - 1 = i := by omega
  rw [h] at f
  haveI : Subsingleton (Kummer.Hc k ℓ G hk i × Kummer.Hc k ℓ G hk (i + 1 - 2)) :=
    f.toEquiv.symm.subsingleton
  exact (Prod.fst_surjective (β := Kummer.Hc k ℓ G hk (i + 1 - 2))).subsingleton

/-- **Odd degree**: `H^i_c(U'_0, L) = 0` for all `i`. -/
theorem hc_central_of_odd [IsAlgClosed k] [NeZero (ℓ : k)] (hℓ2 : ℓ ≠ 2)
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ}
    (hodd : Odd (Multiset.card αs)) (i : ℤ) :
    Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk i) :=
  subsingleton_Hc_of_isHomogeneous_odd hℓ2 hk _ (isHomogeneous_fibrePoly_rootsNorm αs t) hodd i

/-- The Vandermonde vectors `(a_i^j)_{j<t}` of at most `t` distinct elements are linearly
independent. -/
theorem linearIndependent_vandermonde_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → k)
    (ha : Function.Injective a) (t : ℕ) (hcard : Fintype.card ι ≤ t) :
    LinearIndependent k (fun i : ι => fun j : Fin t => a i ^ (j : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i0
  set P : Polynomial k := ∏ i ∈ Finset.univ.erase i0, (Polynomial.X - Polynomial.C (a i)) with hP
  have hmonic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hdeg : P.natDegree < t := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i0⟩
    simp only [Finset.card_univ]
    omega
  have key : ∑ i, c i * P.eval (a i) = 0 := by
    have h1 : ∀ i, P.eval (a i) = ∑ j ∈ Finset.range t, P.coeff j * a i ^ j := fun i =>
      Polynomial.eval_eq_sum_range' hdeg _
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := congrFun hc ⟨j, Finset.mem_range.1 hj⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    calc ∑ i, c i * (P.coeff j * a i ^ j) = P.coeff j * ∑ i, c i * a i ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_eq_single i0] at key
  · have hne : P.eval (a i0) ≠ 0 := by
      rw [hP, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.2 fun h => (Finset.mem_erase.1 hi).1 (ha h).symm
    exact (mul_eq_zero.1 key).resolve_right hne
  · intro i _ hi
    have : P.eval (a i) = 0 := by
      rw [hP, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩) (by simp)
    rw [this, mul_zero]
  · simp

/-- The `n`-th element of `αs` (in the order of `Multiset.toList`), `0` if out of range. -/
noncomputable def vdPt (αs : Multiset k) (n : ℕ) : k :=
  if h : n < αs.toList.length then αs.toList.get ⟨n, h⟩ else 0

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- The Vandermonde arrangement in `ℙ^{t-1}` of the `d` distinct points `αs` (all exponents `1`;
general position by `linearIndependent_vandermonde_rows`; `d` even gives even exponent sum). -/
noncomputable def vandermondeArrangement {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (htd : t ≤ Multiset.card αs) (heven : Even (Multiset.card αs)) :
    GenPosArrangement k (t - 1) (Multiset.card αs - 1) where
  form i j := vdPt αs (i : ℕ) ^ (j : ℕ)
  genPos s hs := by
    classical
    have hnd' : αs.toList.Nodup := Multiset.coe_nodup.1 (by simpa using hnd)
    have hinj : Function.Injective fun i : s => vdPt αs ((i : Fin (Multiset.card αs - 1 + 1)) : ℕ) := by
      intro x y hxy
      have h1 := x.1.2
      have h2 := y.1.2
      have hlen : αs.toList.length = Multiset.card αs := Multiset.length_toList αs
      simp only [vdPt, dif_pos (show (x.1 : ℕ) < αs.toList.length by omega),
        dif_pos (show (y.1 : ℕ) < αs.toList.length by omega)] at hxy
      have := (List.Nodup.get_inj_iff hnd').1 hxy
      exact Subtype.ext (Fin.ext (by simpa using this))
    exact linearIndependent_vandermonde_rows _ hinj _ (by simpa using hs)
  le_r := by omega
  exponent _ := 1
  odd_exponent _ := odd_one
  even_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : Multiset.card αs - 1 + 1 = Multiset.card αs := by omega
    rw [this]; exact_mod_cast heven

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- The Vandermonde arrangement built from distinct nodes `αs` has, as multiset of linear forms, the Vandermonde-type rows `(1, α, α², ...)`. -/
theorem vandermondeArrangement_form {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (htd : t ≤ Multiset.card αs) (heven : Even (Multiset.card αs)) :
    Finset.univ.val.map (vandermondeArrangement hnd ht htd heven).form =
      vandermondeRows αs (t - 1 + 1) := by
  have hlen : αs.toList.length = Multiset.card αs := Multiset.length_toList αs
  have h1 : (Finset.univ : Finset (Fin (Multiset.card αs - 1 + 1))).val.map
      (fun i => vdPt αs i.val) = αs := by
    rw [Fin.univ_val_map]
    have : List.ofFn (fun i : Fin (Multiset.card αs - 1 + 1) => vdPt αs i.val) = αs.toList := by
      refine List.ext_get (by simp; omega) fun n h1 h2 => ?_
      simp only [List.get_eq_getElem, List.getElem_ofFn, vdPt]
      rw [dif_pos (by omega)]
    rw [this]; simp
  have h2 : (Finset.univ.val.map (vandermondeArrangement hnd ht htd heven).form) =
      (Finset.univ.val.map (fun i : Fin (Multiset.card αs - 1 + 1) => vdPt αs i.val)).map
        (fun α (j : Fin (t - 1 + 1)) => α ^ (j : ℕ)) := by
    rw [Multiset.map_map]; rfl
  rw [h2, h1]; rfl

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- The root norm of the fibre polynomial of the Vandermonde arrangement equals the product of its linear forms (`prodForm`). -/
theorem fibrePoly_rootsNorm_eq_prodForm {αs : Multiset k} (hnd : αs.Nodup) {t' : ℕ}
    (ht : 1 ≤ t' + 1)
    (htd : t' + 1 ≤ Multiset.card αs) (heven : Even (Multiset.card αs)) :
    fibrePoly (rootsNorm αs (t' + 1)) 0 = (vandermondeArrangement hnd ht htd heven).prodForm := by
  have hlen : αs.toList.length = Multiset.card αs := Multiset.length_toList αs
  have h1 : (Finset.univ : Finset (Fin (Multiset.card αs - 1 + 1))).val.map
      (fun i => vdPt αs i.val) = αs := by
    rw [Fin.univ_val_map]
    have : List.ofFn (fun i : Fin (Multiset.card αs - 1 + 1) => vdPt αs i.val) = αs.toList := by
      refine List.ext_get (by simp; omega) fun n h1 h2 => ?_
      simp only [List.get_eq_getElem, List.getElem_ofFn, vdPt]
      rw [dif_pos (by omega)]
    rw [this]; simp
  unfold fibrePoly rootsNorm GenPosArrangement.prodForm
  conv_lhs => rw [← h1]
  rw [Multiset.map_map, map_multiset_prod, Multiset.map_map]
  simp only [Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  simp [linForm, GenPosArrangement.formPoly, vandermondeArrangement, Fin.sum_univ_castSucc]

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- **(Sub-lemma (A) of `exists_projectivisation`)** Construction of the
projectivisation `p : U_G = U'_0 ⊂ 𝔸^t∖0 ⟶ ℙ^{t-1}` (landing in `V = B.U` because `ℓ_i(x) ≠ 0`
on `U_G`), compatible with the structure maps, a `𝔾_m`-torsor (trivial on the charts `D_+(x_j)`),
together with a unit `g = ∏ ℓ_i/ℓ_0^d` of `Γ(V)` (`2` invertible, odd along every `H_i`) whose
pullback is `G` up to a square of a unit: `p^#(g) · u² = G` (as `ℓ_0(x)^d` is a square, `d` even). -/
theorem exists_projectivisation_map [IsAlgClosed k]
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (ht2 : 2 ≤ t)
    (htd : t ≤ Multiset.card αs) (heven : Even (Multiset.card αs)) :
    ∃ (p : Kummer.U k (fibrePoly (rootsNorm αs t) 0) ⟶
        (vandermondeArrangement hnd ht htd heven).U)
      (g : Γ((vandermondeArrangement hnd ht htd heven).U, ⊤)ˣ)
      (u : (PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 0))ˣ),
      p ≫ (vandermondeArrangement hnd ht htd heven).toSpec =
        Kummer.toSpec (fibrePoly (rootsNorm αs t) 0) ∧
      IsTrivialGmTorsor (k := k) (vandermondeArrangement hnd ht htd heven).toSpec p ∧
      IsUnit (2 : Γ((vandermondeArrangement hnd ht htd heven).U, ⊤)) ∧
      (∀ i, (vandermondeArrangement hnd ht htd heven).OddAlong g i) ∧
      (Scheme.ΓSpecIso (.of (PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 0)))).hom
          (p.appTop (g : Γ((vandermondeArrangement hnd ht htd heven).U, ⊤))) *
        (u : PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 0)) ^ 2 =
      algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 0))
        (fibrePoly (rootsNorm αs t) 0) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hF := fibrePoly_rootsNorm_eq_prodForm hnd ht htd heven
  obtain ⟨m, hm⟩ := id heven
  have hcard : Multiset.card αs ≠ 0 := by omega
  obtain ⟨p, g, u, h1, h2, h3, h4, h5⟩ :=
    (vandermondeArrangement hnd ht htd heven).exists_projectivisation_general
      (by omega) hk (m := m) (by omega)
  rw [hF]
  exact ⟨p, g, u, h1, h2, h3, h4, h5⟩

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- **(Sub-lemma (B) of `exists_projectivisation`)** Kummer sheaf on `V` of the
cover `y² = g`, and `L_G ≅ p^* L` when `p^# g · u² = G` (pull back the cover `y² = g` along `p`,
and rescale `y ↦ u y` to get `y² = G`; uses `Kummer.nonempty_...` transport and that `(-1)`-parts
commute with base change along `p`). -/
theorem exists_kummerSheaf_pullback [IsAlgClosed k]
    (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (htd : t ≤ Multiset.card αs) (heven : Even (Multiset.card αs))
    (p : Kummer.U k (fibrePoly (rootsNorm αs t) 0) ⟶
        (vandermondeArrangement hnd ht htd heven).U)
    (g : Γ((vandermondeArrangement hnd ht htd heven).U, ⊤)ˣ)
    (u : (PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 0))ˣ)
    (h2 : IsUnit (2 : Γ((vandermondeArrangement hnd ht htd heven).U, ⊤)))
    (hpg : (Scheme.ΓSpecIso (.of (PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 0)))).hom
          (p.appTop (g : Γ((vandermondeArrangement hnd ht htd heven).U, ⊤))) *
        (u : PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 0)) ^ 2 =
      algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t (fibrePoly (rootsNorm αs t) 0))
        (fibrePoly (rootsNorm αs t) 0)) :
    ∃ L : EtaleModules.{u, 0} (ZMod ℓ) (vandermondeArrangement hnd ht htd heven).U,
      Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ)
          ((vandermondeArrangement hnd ht htd heven).kummerCoverHom g)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
          (g : Γ((vandermondeArrangement hnd ht htd heven).U, ⊤))))) ℓ) ≅
        ExtensionTorsor.unitSheaf (X := (vandermondeArrangement hnd ht htd heven).U) ℓ ⊞ L) ∧
      Nonempty (Kummer.kummerSheaf k ℓ (fibrePoly (rootsNorm αs t) 0) hk ≅
        (etaleModuleInverseImage.{u, 0} (ZMod ℓ) p).obj L) := by
  exact exists_kummerSheaf_pullback_aux (ℓ := ℓ) _ hℓ2 hk _ p g u h2 hpg

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- The projectivisation `p : U'_0 ⟶ V` is a `𝔾_m`-torsor over `V`, and there is a
Kummer sheaf `L_V` on `V` (for `y² = ∏ℓ_i/ℓ_0^d`; `d` even) with `p^*L_V ≅ L_G`.
Assembled from `exists_projectivisation_map`, `exists_kummerSheaf_pullback` and
`GenPosArrangement.isKummerSheaf_of_oddAlong`. -/
theorem exists_projectivisation [IsAlgClosed k]
    (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (ht2 : 2 ≤ t)
    (htd : t ≤ Multiset.card αs) (heven : Even (Multiset.card αs)) :
    ∃ (p : Kummer.U k (fibrePoly (rootsNorm αs t) 0) ⟶
        (vandermondeArrangement hnd ht htd heven).U)
      (L : EtaleModules.{u, 0} (ZMod ℓ) (vandermondeArrangement hnd ht htd heven).U),
      p ≫ (vandermondeArrangement hnd ht htd heven).toSpec =
        Kummer.toSpec (fibrePoly (rootsNorm αs t) 0) ∧
      IsTrivialGmTorsor (k := k) (vandermondeArrangement hnd ht htd heven).toSpec p ∧
      (vandermondeArrangement hnd ht htd heven).IsKummerSheaf ℓ L ∧
      Nonempty (Kummer.kummerSheaf k ℓ (fibrePoly (rootsNorm αs t) 0) hk ≅
        (etaleModuleInverseImage.{u, 0} (ZMod ℓ) p).obj L) := by
  obtain ⟨p, g, u, hpc, hp, h2, hg, hpg⟩ := exists_projectivisation_map hk hnd ht ht2 htd heven
  obtain ⟨L, hcov, hiso⟩ := exists_kummerSheaf_pullback (ℓ := ℓ) hℓ2 hk hnd ht htd heven p g u h2 hpg
  exact ⟨p, L, hpc, hp, (vandermondeArrangement hnd ht htd heven).isKummerSheaf_of_oddAlong ℓ g h2
    hg L hcov, hiso⟩

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
/-- `𝔾_m = Spec k[T,T⁻¹] ≅ U_{x₀}` over `Spec k`. -/
theorem exists_laurent_iso_U (k : Type u) [Field k] :
    ∃ e : Spec (.of (LaurentPolynomial k)) ≅ Kummer.U k (X 0 : MvPolynomial (Fin 1) k),
      e.hom ≫ Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k) =
        Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))) := by
  let ψ : MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k :=
    (MvPolynomial.renameEquiv k (Equiv.ofUnique (Fin 1) PUnit.{1})).trans
      (MvPolynomial.pUnitAlgEquiv k)
  have hψ : ψ (X 0) = Polynomial.X := by simp [ψ]
  have H : (Submonoid.powers (X 0 : MvPolynomial (Fin 1) k)).map ψ.toRingEquiv.toMonoidHom =
      Submonoid.powers (Polynomial.X : Polynomial k) := by
    rw [Submonoid.map_powers]
    simp [hψ]
  let φ : Localization.Away (X 0 : MvPolynomial (Fin 1) k) ≃+* LaurentPolynomial k :=
    IsLocalization.ringEquivOfRingEquiv (Localization.Away (X 0 : MvPolynomial (Fin 1) k))
      (LaurentPolynomial k) ψ.toRingEquiv H
  have hφ : ∀ a : k, φ (algebraMap k _ a) = algebraMap k (LaurentPolynomial k) a := by
    intro a
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 1) k)
      (Localization.Away (X 0 : MvPolynomial (Fin 1) k))]
    erw [IsLocalization.ringEquivOfRingEquiv_eq]
    have hC : ψ (MvPolynomial.C a) = Polynomial.C a := by
      simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using ψ.commutes a
    simp [IsScalarTower.algebraMap_apply k (Polynomial k) (LaurentPolynomial k), hC]
  refine ⟨⟨Spec.map (CommRingCat.ofHom φ.toRingHom), Spec.map (CommRingCat.ofHom φ.symm.toRingHom),
    ?_, ?_⟩, ?_⟩
  · rw [← Spec.map_comp,
      show CommRingCat.ofHom φ.symm.toRingHom ≫ CommRingCat.ofHom φ.toRingHom = 𝟙 _ from
        CommRingCat.hom_ext (RingHom.ext fun x => by simp), Spec.map_id]
  · rw [← Spec.map_comp,
      show CommRingCat.ofHom φ.toRingHom ≫ CommRingCat.ofHom φ.symm.toRingHom = 𝟙 _ from
        CommRingCat.hom_ext (RingHom.ext fun x => by simp), Spec.map_id]
  · simp only [Kummer.toSpec, specStructureMap, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => hφ a))

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- **(a.)** Künneth core for `pr₁ : V ×_k 𝔾_m → V`, general `V`: given
`RΓ_c(𝔾_m, Λ) ≅ Λ[-1] ⊕ Λ[-2]`, `Rpr₁_! pr₁⁻¹F ≅ F[-1] ⊕ F[-2]` in `D⁺(V)`.  Proof: projection
formula (`derivedLowerShriekUnboundedTensorMap`), base change `Rpr₁_!Λ = fV⁻¹ RΓ_c(𝔾_m, Λ)`
(`derivedLowerShriekBaseChange`, with `𝔾_m = Spec k[T,T⁻¹] ≅ U_{x₀}`), additivity and shift
commutation of `fV⁻¹`. -/
theorem nonempty_derivedLowerShriek_pr1_iso_of_split [IsAlgClosed k]
    (hGm : GmCohomologySplit k ℓ) {V : Scheme.{u}} (fV : V ⟶ Spec (.of k))
    [LocallyOfFiniteType fV] [QuasiCompact fV] [IsSeparated fV]
    (jf : CompactificationOf (Over.mk (pullback.fst fV
      (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))))
    (F : EtaleModules.{u, 0} (ZMod ℓ) V) :
    Nonempty ((derivedLowerShriek (pullback.fst fV
      (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))) jf (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.fst fV
            (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))).obj F)) ≅
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(-1 : ℤ)⟧ ⊞
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(-2 : ℤ)⟧) := by
  obtain ⟨h⟩ := hGm
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace fV
  haveI : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated fV
  let g' := Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))
  obtain ⟨e, he⟩ := exists_laurent_iso_U k
  have sq : IsPullback (pullback.snd fV g' ≫ e.hom) (pullback.fst fV g')
      (Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) fV := by
    have := (IsPullback.of_hasPullback fV g').flip.paste_horiz
      (IsPullback.of_horiz_isIso (fst := e.hom) (snd := g')
        (f := Kummer.toSpec (X 0 : MvPolynomial (Fin 1) k)) (g := 𝟙 _) ⟨by simpa using he⟩)
    simpa using this
  exact ChowlaDraft.PR2.nonempty_derivedLowerShriek_iso_of_isPullback _ _ _ _ sq
    (Kummer.compactification k (X 0 : MvPolynomial (Fin 1) k)) jf ⟨h⟩ F

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- Cohomological form of `nonempty_derivedLowerShriek_pr1_iso_of_split`. -/
theorem nonempty_Hc_derivedLowerShriek_pr1_equiv [IsAlgClosed k] [NeZero (ℓ : k)] {V : Scheme.{u}}
    (fV : V ⟶ Spec (.of k))
    [LocallyOfFiniteType fV] [QuasiCompact fV] [IsSeparated fV]
    (jV : CompactificationOf (Over.mk fV))
    (jf : CompactificationOf (Over.mk (pullback.fst fV
      (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))))
    (F : EtaleModules.{u, 0} (ZMod ℓ) V) (i : ℤ) :
    Nonempty ((compactlySupportedCohomologyGroup k fV jV (ZMod ℓ) i).obj
        ((derivedLowerShriek (pullback.fst fV
          (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))) jf (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.fst fV
            (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))).obj F))) ≃ₗ[ZMod ℓ]
      (((compactlySupportedCohomologyGroup k fV jV (ZMod ℓ) (i - 1)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ×
        ((compactlySupportedCohomologyGroup k fV jV (ZMod ℓ) (i - 2)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F)))) := by
  obtain ⟨e⟩ := nonempty_derivedLowerShriek_pr1_iso_of_split (ℓ := ℓ) gmCohomologySplit fV jf F
  exact nonempty_Hc_linearEquiv_of_iso_biprod_shift k fV jV (ZMod ℓ) i _ _ e

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- **(b.)** Künneth for `V ×_k 𝔾_m` for a general `k`-scheme `V`
(compactifiable): with `F` an étale `ZMod ℓ`-module on `V`,
`H^i_c(V ×_k 𝔾_m, pr₁⁻¹ F) ≅ H^{i-1}_c(V, F) × H^{i-2}_c(V, F)`.
Generalises `nonempty_Hc_GmProd_equiv` (where `V = U_G`).  Proof: projection formula
`Rpr₁_! pr₁⁻¹F ≅ F ⊗ˡ Rpr₁_!Λ`, base change `Rpr₁_!Λ = fV⁻¹ RΓ_c(𝔾_m, Λ)` and
`RΓ_c(𝔾_m, Λ) ≅ Λ[-1] ⊕ Λ[-2]` (`𝔾_m = ℙ¹ ∖ {0,∞}`), then Leray
(`derivedLowerShriekUnboundedCompIso`). -/
theorem nonempty_Hc_pullback_Gm_equiv [IsAlgClosed k] [NeZero (ℓ : k)] {V : Scheme.{u}} (fV : V ⟶ Spec (.of k))
    [LocallyOfFiniteType fV] [QuasiCompact fV] [IsSeparated fV]
    (jV : CompactificationOf (Over.mk fV))
    (jX : CompactificationOf (Over.mk (pullback.fst fV
      (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))  ≫ fV)))
    (F : EtaleModules.{u, 0} (ZMod ℓ) V) (i : ℤ) :
    Nonempty ((compactlySupportedCohomologyGroup k (pullback.fst fV
        (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))) ≫ fV) jX (ZMod ℓ) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.fst fV
            (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))).obj F)) ≃ₗ[ZMod ℓ]
      (((compactlySupportedCohomologyGroup k fV jV (ZMod ℓ) (i - 1)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ×
        ((compactlySupportedCohomologyGroup k fV jV (ZMod ℓ) (i - 2)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F)))) := by
  have hK : isTorsionPlus.{u, 0} (ZMod ℓ) (pullback fV (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.fst fV
          (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))).obj F)) :=
    fun _ => isTorsionEtaleModule_of_natCast_eq_zero (ZMod ℓ) ℓ (Fact.out : ℓ.Prime).pos
      (ZMod.natCast_self ℓ) _
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace fV
  haveI : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated fV
  haveI : CompactSpace (pullback fV (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))).toPresheafedSpace :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst fV (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))) ≫ fV)
  haveI : QuasiSeparatedSpace (pullback fV (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))).toPresheafedSpace :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst fV (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))) ≫ fV)
  obtain ⟨jf⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace
    (pullback.fst fV (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))
  obtain ⟨e⟩ := nonempty_Hc_derivedLowerShriek_pr1_equiv (ℓ := ℓ) fV jV jf F i
  let L := (compactlySupportedCohomologyGroupLerayIso k
    (pullback.fst fV (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))
    fV jf jV jX (ZMod ℓ) i).app ⟨_, hK⟩
  exact ⟨L.toLinearEquiv.trans e⟩

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
/-- **(Task.)** Künneth for the trivial `𝔾_m`-torsor `X ≅ V ×_k 𝔾_m`:
`Rpr₁_! pr₁^*L ≅ L ⊗ (Λ[-1] ⊕ Λ[-2])`, so `H^i_c(X, p^*L) ≅ H^{i-1}_c(V, L) × H^{i-2}_c(V, L)`
(compare `nonempty_Hc_GmProd_equiv`, generalised from `Kummer.U k G` to any `V`). -/
theorem exists_Hc_iso_of_trivialisation [IsAlgClosed k] [NeZero (ℓ : k)]
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (htd : t ≤ Multiset.card αs) (heven : Even (Multiset.card αs))
    (p : Kummer.U k (fibrePoly (rootsNorm αs t) 0) ⟶
        (vandermondeArrangement hnd ht htd heven).U)
    (L : EtaleModules.{u, 0} (ZMod ℓ) (vandermondeArrangement hnd ht htd heven).U)
    (hpc : p ≫ (vandermondeArrangement hnd ht htd heven).toSpec =
        Kummer.toSpec (fibrePoly (rootsNorm αs t) 0))
    (hL : (vandermondeArrangement hnd ht htd heven).IsKummerSheaf ℓ L)
    (e : Kummer.kummerSheaf k ℓ (fibrePoly (rootsNorm αs t) 0) hk ≅
        (etaleModuleInverseImage.{u, 0} (ZMod ℓ) p).obj L)
    (τ : Kummer.U k (fibrePoly (rootsNorm αs t) 0) ≅
        pullback (vandermondeArrangement hnd ht htd heven).toSpec
          (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))
    (hτ : τ.hom ≫ pullback.fst _ _ = p) :
    ∃ jc : CompactificationOf (Over.mk (vandermondeArrangement hnd ht htd heven).toSpec),
      ∀ i : ℤ, Nonempty (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk i ≃ₗ[ZMod ℓ]
        ((vandermondeArrangement hnd ht htd heven).compactCohomology ℓ L jc (i - 1) ×
          (vandermondeArrangement hnd ht htd heven).compactCohomology ℓ L jc (i - 2))) := by
  obtain ⟨jc⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace
    (vandermondeArrangement hnd ht htd heven).toSpec
  refine ⟨jc, fun i => ?_⟩
  have hf : τ.hom ≫ (pullback.fst (vandermondeArrangement hnd ht htd heven).toSpec (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))) ≫ (vandermondeArrangement hnd ht htd heven).toSpec) =
      Kummer.toSpec (fibrePoly (rootsNorm αs t) 0) := by
    rw [← hpc, ← hτ]; simp
  obtain ⟨jX⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace
    (pullback.fst (vandermondeArrangement hnd ht htd heven).toSpec (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))) ≫ (vandermondeArrangement hnd ht htd heven).toSpec)
  have hF : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) τ.hom).obj
      ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.fst (vandermondeArrangement hnd ht htd heven).toSpec (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))).obj L) ≅
      Kummer.kummerSheaf k ℓ (fibrePoly (rootsNorm αs t) 0) hk := by
    refine ((etaleModuleInverseImageCompIso.{u, 0} (ZMod ℓ) τ.hom (pullback.fst (vandermondeArrangement hnd ht htd heven).toSpec (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))).app L).symm ≪≫ ?_
    rw [hτ]
    exact e.symm
  obtain ⟨e1⟩ := Kummer.nonempty_compactlySupportedCohomologyGroup_iso_of_iso ℓ
    (Fact.out : ℓ.Prime).pos τ.hom (pullback.fst (vandermondeArrangement hnd ht htd heven).toSpec (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))) ≫ (vandermondeArrangement hnd ht htd heven).toSpec)
    (Kummer.toSpec (fibrePoly (rootsNorm αs t) 0)) hf jX
    (Kummer.compactification k _) _ _ hF i
  obtain ⟨e2⟩ := nonempty_Hc_pullback_Gm_equiv (ℓ := ℓ) (vandermondeArrangement hnd ht htd heven).toSpec jc jX L i
  exact ⟨((Kummer.HcIsoOfCompactification (ℓ := ℓ) _ hk i (Kummer.compactification k _)).symm.trans
    e1.symm).toLinearEquiv.trans e2⟩

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- Geometric core of the even descent, for the Vandermonde arrangement `B`: there are the Kummer
sheaf `L_V` and a compactification with `H^i_c(U'_0, L) ≅ H^{i-1}_c(V, L_V) ⊕ H^{i-2}_c(V, L_V)`.
Assembled from `exists_projectivisation` and `exists_Hc_iso_of_trivialisation`. -/
theorem exists_descent_even_geometric [IsAlgClosed k] [NeZero (ℓ : k)]
    (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (ht2 : 2 ≤ t)
    (htd : t ≤ Multiset.card αs) (heven : Even (Multiset.card αs)) :
    ∃ (L : EtaleModules.{u, 0} (ZMod ℓ) (vandermondeArrangement hnd ht htd heven).U)
      (jc : CompactificationOf (Over.mk (vandermondeArrangement hnd ht htd heven).toSpec)),
      (vandermondeArrangement hnd ht htd heven).IsKummerSheaf ℓ L ∧
      ∀ i : ℤ, Nonempty (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk i ≃ₗ[ZMod ℓ]
        ((vandermondeArrangement hnd ht htd heven).compactCohomology ℓ L jc (i - 1) ×
          (vandermondeArrangement hnd ht htd heven).compactCohomology ℓ L jc (i - 2))) := by
  obtain ⟨p, L, hpc, hp, hL, ⟨e⟩⟩ := exists_projectivisation (ℓ := ℓ) hℓ2 hk hnd ht ht2 htd heven
  obtain ⟨τ, hτ⟩ := hp
  obtain ⟨jc, h⟩ := exists_Hc_iso_of_trivialisation hk hnd ht htd heven p L hpc hL e τ hτ
  exact ⟨L, jc, hL, h⟩

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- Descent of the even central fibre: the arrangement `B` in `ℙ^{t-1}` given by
the `d` Vandermonde forms (exponents `1`, a general-position arrangement since the `α` are distinct
and `t ≤ d`), its Kummer sheaf `L_V`, and a compactification, with
`H^i_c(U'_0, L) ≅ H^{i-1}_c(V, L_V) ⊕ H^{i-2}_c(V, L_V)`. -/
theorem exists_descent_even [IsAlgClosed k] [NeZero (ℓ : k)]
    (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (ht2 : 2 ≤ t)
    (htd : t ≤ Multiset.card αs) (heven : Even (Multiset.card αs)) :
    ∃ (B : GenPosArrangement k (t - 1) (Multiset.card αs - 1))
      (L : EtaleModules.{u, 0} (ZMod ℓ) B.U) (jc : CompactificationOf (Over.mk B.toSpec)),
      B.IsKummerSheaf ℓ L ∧ Finset.univ.val.map B.form = vandermondeRows αs (t - 1 + 1) ∧
      ∀ i : ℤ, Nonempty (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk i ≃ₗ[ZMod ℓ]
        (B.compactCohomology ℓ L jc (i - 1) × B.compactCohomology ℓ L jc (i - 2))) := by
  obtain ⟨L, jc, hL, hiso⟩ := exists_descent_even_geometric (ℓ := ℓ) hℓ2 hk hnd ht ht2 htd heven
  exact ⟨_, L, jc, hL, vandermondeArrangement_form hnd ht htd heven, hiso⟩

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- **(Sorried, task FROB-a)** Frobenius datum for the Vandermonde arrangement over an algebraically
closed field `k` algebraic over a finite field `F₀` (so `k` is an algebraic closure of `F₀`; the `α`'s lie in
a finite subfield `𝔽_q ⊆ k`): the group `H^{t-1}_c(V, L_V)` has `ℤ/ℓ`-dimension at most that of a
finite-dimensional vector space `W` over a field `K ⊆ ℂ` (the `ℚ_ℓ`-cohomology of an `𝔽_q`-model of `V`:
by concentration (`isZero_Hc_of_ne`) the `ℤ_ℓ`-cohomology is torsion-free and concentrated in degree `t-1`,
so mod-`ℓ` and `ℚ_ℓ` dimensions agree) carrying an invertible endomorphism `F` (Frobenius; `F ^ n` for
`𝔽_{q^n}`) with `tr(F^n | W) = e_{t-1}(β^n)` for a multiset `β` of `d - 2` non-zero complex numbers, where
`e_{t-1}(β^n)` is the signed point count `(-1)^{t-1} #V(𝔽_{q^n}, L)` (Lefschetz trace formula,
`PowerSumMultiset`, `L1(2)`).
(LEAD 21:50: the base field is restricted to algebraic extensions of finite fields — all the uses in N1 are
over `k̄ = F̄_q` — which removes the specialization step from arbitrary `k`.) -/
theorem exists_frobenius_datum_vandermonde [IsAlgClosed k] (F₀ : Type*) [Field F₀] [Finite F₀] [Algebra F₀ k] [Algebra.IsAlgebraic F₀ k] (hℓ2 : ℓ ≠ 2)
    (hℓK : IsUnit (ℓ : k)) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (htd : t ≤ Multiset.card αs) (heven : Even (Multiset.card αs))
    (B : GenPosArrangement k (t - 1) (Multiset.card αs - 1))
    (hB : Finset.univ.val.map B.form = vandermondeRows αs (t - 1 + 1))
    (L : EtaleModules.{u, 0} (ZMod ℓ) B.U) (hL : B.IsKummerSheaf ℓ L)
    (jc : CompactificationOf (Over.mk B.toSpec)) :
    ∃ (K : Type) (_ : Field K) (ι : K →+* ℂ) (W : Type) (_ : AddCommGroup W) (_ : Module K W)
      (_ : FiniteDimensional K W) (F : Module.End K W) (β : Multiset ℂ),
      Module.finrank (ZMod ℓ) (B.compactCohomology ℓ L jc ((t - 1 : ℕ) : ℤ)) ≤
        Module.finrank K W ∧ IsUnit F ∧ (0 : ℂ) ∉ β ∧ Multiset.card β = Multiset.card αs - 2 ∧
      ∀ n ≥ 1, ι (LinearMap.trace K W (F ^ n)) = ((esymmMultiset β (t - 1)).map (· ^ n)).sum := by
  classical
  have hk : ringChar k ≠ 2 := ringChar_ne_two_of_isKummerSheaf B hL
  -- (1) a finite subfield `Fq ⊇ F₀` containing the `α`'s
  let Fq : IntermediateField F₀ k := IntermediateField.adjoin F₀ (αs.toFinset : Set k)
  haveI : FiniteDimensional F₀ Fq :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  haveI : Finite Fq := Module.finite_of_finite F₀
  haveI : Algebra.IsAlgebraic Fq k := Algebra.IsAlgebraic.tower_top (K := F₀) Fq
  have hmem : ∀ a ∈ αs, a ∈ Fq := fun a ha =>
    IntermediateField.subset_adjoin F₀ _ (by simpa using ha)
  let αs₀ : Multiset Fq := αs.attach.map fun a => ⟨a.1, hmem a.1 a.2⟩
  have hαs₀ : αs₀.map (algebraMap Fq k) = αs := by
    simp [αs₀, Multiset.map_map, Function.comp_def]
  have hinj : Function.Injective (algebraMap Fq k) := (algebraMap Fq k).injective
  have hnd₀ : αs₀.Nodup := by
    have : (αs₀.map (algebraMap Fq k)).Nodup := hαs₀ ▸ hnd
    exact Multiset.Nodup.of_map _ this
  have hcard : Multiset.card αs₀ = Multiset.card αs := by rw [← hαs₀]; simp
  -- the `𝔽_q`-model of the forms
  have hform : ∀ i, ∃ a : Fq, a ∈ αs₀ ∧ B.form i = fun j : Fin (t - 1 + 1) => algebraMap Fq k a ^ (j : ℕ) := by
    intro i
    have h1 : B.form i ∈ vandermondeRows αs (t - 1 + 1) := by
      rw [← hB]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    obtain ⟨α, hα, hαe⟩ := Multiset.mem_map.1 h1
    rw [← hαs₀] at hα
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hα
    exact ⟨a, ha, hαe.symm⟩
  choose a ha hae using hform
  let f : Fin (Multiset.card αs - 1 + 1) → Fin (t - 1 + 1) → Fq := fun i j => a i ^ (j : ℕ)
  have hf : ∀ i j, B.form i j = algebraMap Fq k (f i j) := fun i j => by
    simp [f, hae i]
  have hrows : Finset.univ.val.map f = vandermondeRows αs₀ (t - 1 + 1) := by
    apply mapRows_injective Fq k
    have h1 : mapRows (E := k) (Finset.univ.val.map f) = Finset.univ.val.map B.form := by
      unfold mapRows
      rw [Multiset.map_map]; refine Multiset.map_congr rfl fun i _ => ?_
      funext j; simp [hf]
    have h2 : mapRows (E := k) (vandermondeRows αs₀ (t - 1 + 1)) =
        vandermondeRows αs (t - 1 + 1) := by
      rw [← hαs₀]; simp [mapRows, vandermondeRows, Multiset.map_map, Function.comp_def]
    rw [h1, h2, hB]
  -- (2)-(4) the `𝔽_q`-model and the trace formula
  obtain ⟨K, _, ι, W, _, _, _, F, hle, hF, htr⟩ :=
    exists_frobenius_datum_of_model hℓ2 hℓK Fq B f hf L hL jc
  -- (4b) point count
  haveI hcp : CharP Fq (ringChar k) := RingHom.charP (algebraMap Fq k) hinj (ringChar k)
  have hFq : ringChar Fq ≠ 2 := by
    rwa [ringChar.eq Fq (ringChar k)]
  obtain ⟨β, hβ0, hβc, hβ⟩ := exists_inverseRoots_vandermonde Fq hFq hnd₀
    (s := t - 1) (by rw [hcard]; omega) (hcard ▸ heven)
  refine ⟨K, inferInstance, ι, W, inferInstance, inferInstance, inferInstance, F, β, hle, hF, hβ0,
    by rw [hβc, hcard], fun n hn => ?_⟩
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime Fq _⟩
  letI : Fintype (FiniteField.Extension Fq (ringChar k) n) := Fintype.ofFinite _
  have h := htr (FiniteField.Extension Fq (ringChar k) n) n hn
    (FiniteField.finrank_extension _ _ _)
  rw [h, hrows, hβ, FiniteField.finrank_extension, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

open ChowlaDraft CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- Dimension bound for `V` (DPC): for the Vandermonde arrangement of `d` distinct points in
`ℙ^{t-1}` with its Kummer sheaf, `dim H^{t-1}_c(V, L_V) ≤ binom(d-2, t-1)`.
From the Frobenius datum and `finrank_le_card_of_trace_pow_eq`. -/
theorem finrank_compactCohomology_vandermonde_le [IsAlgClosed k] (F₀ : Type*) [Field F₀] [Finite F₀] [Algebra F₀ k] [Algebra.IsAlgebraic F₀ k] (hℓ2 : ℓ ≠ 2)
    (hℓK : IsUnit (ℓ : k)) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (htd : t ≤ Multiset.card αs) (heven : Even (Multiset.card αs))
    (B : GenPosArrangement k (t - 1) (Multiset.card αs - 1))
    (hB : Finset.univ.val.map B.form = vandermondeRows αs (t - 1 + 1))
    (L : EtaleModules.{u, 0} (ZMod ℓ) B.U) (hL : B.IsKummerSheaf ℓ L)
    (jc : CompactificationOf (Over.mk B.toSpec)) :
    Module.finrank (ZMod ℓ) (B.compactCohomology ℓ L jc ((t - 1 : ℕ) : ℤ)) ≤
      (Multiset.card αs - 2).choose (t - 1) := by
  obtain ⟨K, _, ι, W, _, _, _, F, β, hle, hF, -, hcard, htr⟩ :=
    exists_frobenius_datum_vandermonde F₀ hℓ2 hℓK hnd ht htd heven B hB L hL jc
  refine hle.trans ((finrank_le_card_of_trace_pow_eq ι hF _ htr).trans ?_)
  rw [esymmMultiset_card, hcard]
end LocalModel
end ChowlaDraft
