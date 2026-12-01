module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2c.Transport
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2c.QuadCore
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.FormsWitt

/-!
# O2c, characteristic 2: quadratic forms on `K^m ⊗ K^k`

BLUEPRINT-MSForms.md §3, node O2c, quadratic version (`comm2c_orbits_quad`;
`noFixedFunctional_of_hyp`, `quad_forms_class_bound2c_of_std`
`std_quad_class_bound_char_two`).  In characteristic 2 the polar form of a quadratic form does not
determine it (the forms with a given polar form form a torsor under `v ↦ ℓ(v)²`), and without a
hypothesis the number of `N(Z₀)`-classes is unbounded.  The extra hypothesis is that `Q'` is
invariant under a semisimple group `H` with commutant `Z₀`; the only consequence of it that is used
is `NoFixedFunctional`: no nonzero linear functional is invariant under all isometries of `Q'`
commuting with `Z₀` (for `k ≥ 2`).

Plan for `k ≥ 2`, `char K = 2`, on the standard model `Fin m × Fin k` (`stdAlg m k = {A ⊗ 1}`):
`Q'` has polar Gram `P ⊗ Q` (`stdForm_gram_kron`), `P, Q` symmetric (`2 = 0`), each in one of
`≤ 2` congruence classes (`exists_reps_sym`), so after an `N(stdAlg)`-move the polar Gram is one of
`≤ 4` fixed matrices `P'' ⊗ Q''`.  For fixed polar Gram, the forms `q_a(w) = Q'(e_a ⊗ w)` on `K^k`
have polar `P_{aa} Q`; two quadratic forms with the same polar differ by `ℓ²` (`ℓ` linear), and
if both are invariant under the isometries commuting with `stdAlg` then `ℓ` is an invariant
functional, hence `0` by `NoFixedFunctional`.  So the admissible `Q'` with polar Gram `P ⊗ Q` are
determined by `q_{a₀}` (`P_{a₀a₀} ≠ 0`; if `P` has zero diagonal they are all equal), and
`q_{a₀}` lies in `≤ 2` classes (`quadratic_two_classes`).  Total `≤ 4 · 2 = 8`.

## Main results
* `noFixedFunctional_of_hyp`: `NoFixedFunctional Q' Z₀` from invariance under a semisimple `H` with
  `commutant H = Z₀ ≅ M_m(K)`, `k ≥ 2`.
* `std_quad_class_bound_char_two`: the `≤ 8` class bound on the standard model.
* `quad_forms_class_bound2c_of_std`: transport of that bound to an arbitrary `Z₀ ≅ M_m(K)`.
* `quad_forms_class_bound_top`: the case `k = 1` (`Z₀ = ⊤`): `≤ 2` classes under `GL`.

Literature: Aschbacher, Invent. Math. 76 (1984); Kleidman–Liebeck, Ch. 4 (tensor-product family
`𝒞₄`; the quadratic / characteristic 2 case is treated in the classification of orthogonal
groups); Nikolov–Segal, Ann. of Math. 165 (2007); Witt's theorem.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- **`NoFixedFunctional` from the group hypothesis.**  If `Z₀ ≅ M_m(K)`, `m k = |ι|`, `k ≥ 2`,
and `Q'` is invariant under a semisimple `H` with commutant `Z₀`, then no nonzero functional is
invariant under the isometries commuting with `Z₀`.  Sketch: such `f ≠ 0` is `H`-invariant (as
`H ≤ isomQ Q'` commutes with `Z₀ = commutant H`); `ker f` is `H`-invariant so has an invariant
complement, a line `K v` with `f v = 1`, fixed by `H`; then `X = v f ∈ commutant H = Z₀` is a rank
one idempotent; transporting to `stdAlg m k` (`X = A ⊗ 1`, entries `A_{aa'} δ_{bb'} = v(a,b) f(a',b')`)
forces `k = 1`. -/
theorem noFixedFunctional_of_hyp {Z₀ : Subalgebra K (Matrix ι ι K)} {m k : ℕ}
    (hmk : m * k = Fintype.card ι) (e : Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K) (hk : 2 ≤ k)
    {Q' : QuadraticForm K (ι → K)} {H : Subgroup (GL ι K)} (hH : H ≤ isomQ Q')
    (hss : IsSemisimpleRep H) (hc : commutant H = Z₀) : NoFixedFunctional Q' Z₀ := by
  classical
  intro f hf
  by_contra hf0
  -- `f` is `H`-invariant
  have hfH : ∀ h ∈ H, ∀ v, f ((h : Matrix ι ι K) *ᵥ v) = f v := fun h hh v =>
    hf h (hH hh) (fun z hz => by
      rw [← hc] at hz
      exact hz h hh) v
  have hinv : IsInvSub H (LinearMap.ker f) := fun h hh v hv => by
    simp only [LinearMap.mem_ker] at hv ⊢
    rw [hfH h hh, hv]
  obtain ⟨W', hW'inv, hcompl⟩ := hss _ hinv
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf0 (LinearMap.ext hcon)
  obtain ⟨w, hw, w', hw', hww⟩ := Submodule.mem_sup.1
    (hcompl.sup_eq_top ▸ Submodule.mem_top : u ∈ LinearMap.ker f ⊔ W')
  have hfw' : f w' = f u := by
    rw [← hww, map_add, LinearMap.mem_ker.1 hw, zero_add]
  have hne : f w' ≠ 0 := by rw [hfw']; exact hu
  set v : ι → K := (f w')⁻¹ • w' with hv
  have hvW' : v ∈ W' := W'.smul_mem _ hw'
  have hfv : f v = 1 := by rw [hv, map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  have hfix : ∀ h ∈ H, (h : Matrix ι ι K) *ᵥ v = v := by
    intro h hh
    have h1 : (h : Matrix ι ι K) *ᵥ v - v ∈ W' := W'.sub_mem (hW'inv h hh v hvW') hvW'
    have h2 : (h : Matrix ι ι K) *ᵥ v - v ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, hfH h hh, sub_self]
    have := hcompl.disjoint.le_bot ⟨h2, h1⟩
    exact sub_eq_zero.1 (by simpa using this)
  -- the rank one matrix `v f`
  set fv : ι → K := fun j => f (fun i => if j = i then 1 else 0) with hfvdef
  have hfdot : ∀ x, f x = fv ⬝ᵥ x := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp [fv, dotProduct, mul_comm]
  set X : Matrix ι ι K := Matrix.vecMulVec v fv with hX
  have hXmul : ∀ x, X *ᵥ x = f x • v := fun x => by
    rw [hX, Matrix.vecMulVec_mulVec, hfdot x]
    ext i; simp [mul_comm]
  have hXH : X ∈ commutant H := by
    intro h hh
    have hext : ∀ M N : Matrix ι ι K, (∀ x, M *ᵥ x = N *ᵥ x) → M = N := fun M N hMN => by
      ext i j
      have := congrFun (hMN (Pi.single j 1)) i
      simpa [Matrix.mulVec_single_one] using this
    apply hext
    intro x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hXmul, hXmul, hfH h hh,
      Matrix.mulVec_smul, hfix h hh]
  rw [hc] at hXH
  have hXv : X *ᵥ v = v := by rw [hXmul, hfv, one_smul]
  have hvne : v ≠ 0 := fun h0 => by rw [h0, map_zero] at hfv; exact zero_ne_one hfv
  -- transport to the standard algebra
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact hvne (Subsingleton.elim _ _)
  obtain ⟨P, P', h1, h2, hW⟩ := exists_stdAlg_transport (Z₀ := Z₀) hmk e
  obtain ⟨A, hA⟩ := (hW _).2 ⟨X, hXH, rfl⟩
  have hXP : P * X * P' = Matrix.vecMulVec (P *ᵥ v) (fv ᵥ* P') := by
    rw [hX, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  have hent : ∀ s t, (P *ᵥ v) s * (fv ᵥ* P') t =
      (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) K)) s t := fun s t => by
    rw [← hA, hXP, Matrix.vecMulVec_apply]
  -- a nonzero entry
  have hnz : ∃ s t, (P *ᵥ v) s * (fv ᵥ* P') t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : P * X * P' = 0 := by
      rw [hXP]; ext s t; simp [Matrix.vecMulVec_apply, hcon]
    have hX0 : X = 0 := by
      calc X = (P' * P) * X * (P' * P) := by rw [h2]; simp
        _ = P' * (P * X * P') * P := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0]; simp
    apply hvne
    rw [← hXv, hX0, Matrix.zero_mulVec]
  obtain ⟨⟨s1, s2⟩, ⟨t1, t2⟩, hst⟩ := hnz
  have hst2 : (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) K)) (s1, s2) (t1, t2) ≠ 0 := hent _ _ ▸ hst
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply] at hst2
  have hs : s2 = t2 := by
    by_contra hne; simp [hne] at hst2
  subst hs
  have hA0 : A s1 t1 ≠ 0 := by simpa using hst2
  obtain ⟨b, hb⟩ : ∃ b : Fin k, b ≠ s2 := by
    by_cases h0 : s2.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 (by rw [← h])⟩
  have e1 := hent (s1, s2) (t1, b)
  have e2 := hent (s1, b) (t1, b)
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply, if_neg (Ne.symm hb), mul_zero] at e1
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply, if_pos rfl, mul_one] at e2
  have ha0 := left_ne_zero_of_mul hst
  have hc0 := (mul_eq_zero.1 e1).resolve_left ha0
  rw [hc0, mul_zero] at e2
  exact hA0 e2.symm

/-- **Standard model, characteristic 2, `k ≥ 2`.**  Admissible quadratic forms on `K^m ⊗ K^k`
lie in `≤ 8` classes under `N(stdAlg m k)`; see the module docstring for the proof plan. -/
theorem std_quad_class_bound_char_two (h2 : (2 : K) = 0) (m k : ℕ) (hk : 2 ≤ k) :
    ∃ R : Set (QuadraticForm K (Fin m × Fin k → K)), Nat.card R ≤ 8 ∧
      ∀ Q' : QuadraticForm K (Fin m × Fin k → K), (QuadraticMap.polarBilin Q').Nondegenerate →
        IsStarStable (QuadraticMap.polarBilin Q') (stdAlg m k) →
        NoFixedFunctional Q' (stdAlg m k) →
        ∃ Q'' ∈ R, ∃ n ∈ normSet ((stdAlg m k : Subalgebra K _) :
          Set (Matrix (Fin m × Fin k) (Fin m × Fin k) K)), ∀ v,
          Q' v = Q'' ((n : Matrix (Fin m × Fin k) (Fin m × Fin k) K) *ᵥ v) := by
  exact std_quad_class_bound_char_two_core h2 m k hk

/-- **Transport of quadratic form classes to the standard model** (quadratic analogue of
`forms_class_bound2c_of_std_gen`).  Along `P : Matrix S ι`, `Q' ↦ Q' ∘ P'`; `NoFixedFunctional`,
star-stability and nondegeneracy transport as in `transport_core`. -/
theorem quad_forms_class_bound2c_of_std {Z₀ : Subalgebra K (Matrix ι ι K)} {m k : ℕ}
    (hstd : ∃ R : Set (QuadraticForm K (Fin m × Fin k → K)), Nat.card R ≤ 8 ∧
      ∀ Q' : QuadraticForm K (Fin m × Fin k → K), (QuadraticMap.polarBilin Q').Nondegenerate →
        IsStarStable (QuadraticMap.polarBilin Q') (stdAlg m k) →
        NoFixedFunctional Q' (stdAlg m k) →
        ∃ Q'' ∈ R, ∃ n ∈ normSet ((stdAlg m k : Subalgebra K _) :
          Set (Matrix (Fin m × Fin k) (Fin m × Fin k) K)), ∀ v,
          Q' v = Q'' ((n : Matrix (Fin m × Fin k) (Fin m × Fin k) K) *ᵥ v))
    (hmk : m * k = Fintype.card ι) (e : Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K) :
    ∃ R : Set (QuadraticForm K (ι → K)), Nat.card R ≤ 8 ∧
      ∀ Q' : QuadraticForm K (ι → K), (QuadraticMap.polarBilin Q').Nondegenerate →
        IsStarStable (QuadraticMap.polarBilin Q') Z₀ → NoFixedFunctional Q' Z₀ →
        ∃ Q'' ∈ R, ∃ n ∈ normSet (Z₀ : Set (Matrix ι ι K)), ∀ v,
          Q' v = Q'' ((n : Matrix ι ι K) *ᵥ v) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨{0}, by simp, fun Q' _ _ _ => ⟨0, rfl, 1, (normSet _).one_mem, fun v => ?_⟩⟩
    have : v = 0 := Subsingleton.elim _ _
    subst this
    simp
  obtain ⟨P, P', h1, h2, hW⟩ := exists_stdAlg_transport (Z₀ := Z₀) hmk e
  obtain ⟨R₀, hR₀, hcl⟩ := hstd
  have hPP : ∀ u : Fin m × Fin k → K, P *ᵥ (P' *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have hP'P : ∀ u : ι → K, P' *ᵥ (P *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have hfin : R₀.Finite := by
    haveI : Finite (QuadraticForm K (Fin m × Fin k → K)) :=
      Finite.of_injective (fun Q : QuadraticForm K (Fin m × Fin k → K) => (fun v => Q v))
        fun Q Q' h => QuadraticMap.ext fun v => congrFun h v
    exact Set.toFinite R₀
  refine ⟨(fun Q : QuadraticForm K (Fin m × Fin k → K) => Q.comp (Matrix.toLin' P)) '' R₀, ?_, ?_⟩
  · rw [Nat.card_coe_set_eq]
    refine (Set.ncard_image_le hfin).trans ?_
    rwa [← Nat.card_coe_set_eq]
  intro Q' hnd hst hnf
  set Q₁ : QuadraticForm K (Fin m × Fin k → K) := Q'.comp (Matrix.toLin' P') with hQ₁
  have hQ₁v : ∀ v, Q₁ v = Q' (P' *ᵥ v) := fun v => by simp [hQ₁]
  have hpol : ∀ a b, QuadraticMap.polarBilin Q₁ a b =
      QuadraticMap.polarBilin Q' (P' *ᵥ a) (P' *ᵥ b) := by
    intro a b
    rw [hQ₁, QuadraticMap.polarBilin_comp]
    simp
  have hnd₁ : (QuadraticMap.polarBilin Q₁).Nondegenerate := by
    constructor
    · intro u hu
      have : P' *ᵥ u = 0 := hnd.1 _ fun w => by
        have := hu (P *ᵥ w)
        rw [hpol, hP'P] at this
        exact this
      rw [← hPP u, this, Matrix.mulVec_zero]
    · intro u hu
      have : P' *ᵥ u = 0 := hnd.2 _ fun w => by
        have := hu (P *ᵥ w)
        rw [hpol, hP'P] at this
        exact this
      rw [← hPP u, this, Matrix.mulVec_zero]
  have hst₁ : IsStarStable (QuadraticMap.polarBilin Q₁) (stdAlg m k) := by
    intro X' hX'
    obtain ⟨X, hX, rfl⟩ := (hW X').1 hX'
    obtain ⟨Y, hY, hXY⟩ := hst X hX
    refine ⟨P * Y * P', (hW _).2 ⟨Y, hY, rfl⟩, fun a b => ?_⟩
    rw [hpol, hpol, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have e1 : P' *ᵥ (P *ᵥ (X *ᵥ (P' *ᵥ a))) = X *ᵥ (P' *ᵥ a) := hP'P _
    have e2 : P' *ᵥ (P *ᵥ (Y *ᵥ (P' *ᵥ b))) = Y *ᵥ (P' *ᵥ b) := hP'P _
    rw [e1, e2]
    exact hXY _ _
  have key : ∀ A B : Matrix ι ι K, A * B = 1 → P * A * P' * (P * B * P') = 1 := by
    intro A B h
    calc P * A * P' * (P * B * P') = P * A * (P' * P) * B * P' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, Matrix.mul_one, Matrix.mul_assoc P A B, h, Matrix.mul_one, h1]
  have hnf₁ : NoFixedFunctional Q₁ (stdAlg m k) := by
    intro f hf
    have hg : f.comp (Matrix.toLin' P) = 0 := by
      refine hnf _ fun x hx hcomm w => ?_
      let y : GL (Fin m × Fin k) K := ⟨P * (x : Matrix ι ι K) * P',
        P * ((x⁻¹ : GL ι K) : Matrix ι ι K) * P', key _ _ (Units.mul_inv x),
        key _ _ (Units.inv_mul x)⟩
      have hy : (y : Matrix _ _ K) = P * (x : Matrix ι ι K) * P' := rfl
      have hyiso : y ∈ isomQ Q₁ := by
        intro v
        rw [hy, hQ₁v, hQ₁v, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP'P]
        exact hx _
      have hycomm : ∀ z ∈ stdAlg (K := K) m k, z * (y : Matrix _ _ K) = (y : Matrix _ _ K) * z := by
        intro z hz
        obtain ⟨X, hX, rfl⟩ := (hW z).1 hz
        have hc := hcomm X hX
        rw [hy]
        calc P * X * P' * (P * (x : Matrix ι ι K) * P')
            = P * (X * (x : Matrix ι ι K)) * P' := by
              calc _ = P * X * (P' * P) * (x : Matrix ι ι K) * P' := by simp only [Matrix.mul_assoc]
                _ = _ := by rw [h2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = P * ((x : Matrix ι ι K) * X) * P' := by rw [hc]
          _ = _ := by
              calc _ = P * (x : Matrix ι ι K) * (P' * P) * X * P' := by
                      simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
                _ = _ := by simp only [Matrix.mul_assoc]
      have := hf y hyiso hycomm (P *ᵥ w)
      rw [hy, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP'P] at this
      simpa [Matrix.mulVec_mulVec] using this
    refine LinearMap.ext fun v => ?_
    have := LinearMap.congr_fun hg (P' *ᵥ v)
    simpa [hPP] using this
  obtain ⟨Q'', hQ'', n, hn, hQ⟩ := hcl Q₁ hnd₁ hst₁ hnf₁
  have key' : ∀ A B : Matrix (Fin m × Fin k) (Fin m × Fin k) K, A * B = 1 →
      P' * A * P * (P' * B * P) = 1 := by
    intro A B h
    calc P' * A * P * (P' * B * P) = P' * A * (P * P') * B * P := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, Matrix.mul_assoc P' A B, h, Matrix.mul_one, h2]
  let u : GL ι K := ⟨P' * (n : Matrix (Fin m × Fin k) (Fin m × Fin k) K) * P, P' * ((n⁻¹ : GL (Fin m × Fin k) K) : Matrix (Fin m × Fin k) (Fin m × Fin k) K) * P,
    key' _ _ (Units.mul_inv n), key' _ _ (Units.inv_mul n)⟩
  have hu : (u : Matrix ι ι K) = P' * (n : Matrix (Fin m × Fin k) (Fin m × Fin k) K) * P := rfl
  have hu' : ((u⁻¹ : GL ι K) : Matrix ι ι K) = P' * ((n⁻¹ : GL (Fin m × Fin k) K) : Matrix (Fin m × Fin k) (Fin m × Fin k) K) * P := rfl
  refine ⟨Q''.comp (Matrix.toLin' P), ⟨Q'', hQ'', rfl⟩, u,
    transport_mem_normSet P P' h1 h2 hW n hn u hu hu', fun x => ?_⟩
  have h3 := hQ (P *ᵥ x)
  rw [hQ₁v, hP'P] at h3
  rw [h3]
  simp only [QuadraticMap.comp_apply, Matrix.toLin'_apply, hu]
  congr 1
  simp only [← Matrix.mulVec_mulVec, hPP]

/-- **`k = 1`** (`Z₀ = ⊤`): all quadratic forms with nondegenerate polar form lie in `≤ 2`
classes under `GL`. -/
theorem quad_forms_class_bound_top :
    ∃ R : Set (QuadraticForm K (ι → K)), Nat.card R ≤ 2 ∧
      ∀ Q' : QuadraticForm K (ι → K), (QuadraticMap.polarBilin Q').Nondegenerate →
        ∃ Q'' ∈ R, ∃ n : GL ι K, ∀ v, Q' v = Q'' ((n : Matrix ι ι K) *ᵥ v) := by
  classical
  have key : ∀ {Q Q' : QuadraticForm K (ι → K)}, RandomGeneration.FormsWitt.QuadEquiv Q Q' →
      ∃ n : GL ι K, ∀ v, Q v = Q' ((n : Matrix ι ι K) *ᵥ v) := by
    rintro Q Q' ⟨g, hg⟩
    obtain ⟨n, hn⟩ := exists_GL_of_linearEquiv g.symm
    refine ⟨n, fun v => ?_⟩
    rw [hn]
    have := hg (g.symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  have hsymm : ∀ {Q Q' : QuadraticForm K (ι → K)},
      (∃ n : GL ι K, ∀ v, Q v = Q' ((n : Matrix ι ι K) *ᵥ v)) →
      ∃ n : GL ι K, ∀ v, Q' v = Q ((n : Matrix ι ι K) *ᵥ v) := by
    rintro Q Q' ⟨n, hn⟩
    refine ⟨n⁻¹, fun v => ?_⟩
    rw [hn ((n⁻¹ : GL ι K) *ᵥ v), gl_mulVec_inv_mulVec]
  obtain ⟨R, hf, hc, h⟩ := exists_two_reps
    {Q : QuadraticForm K (ι → K) | (QuadraticMap.polarBilin Q).Nondegenerate}
    (fun Q Q' => ∃ n : GL ι K, ∀ v, Q v = Q' ((n : Matrix ι ι K) *ᵥ v))
    (fun _ _ _ _ hr => hsymm hr)
    (by
      rintro a ha b hb c hc
      rcases RandomGeneration.FormsWitt.quadratic_two_classes ha hb hc with h | h | h
      · exact Or.inl (key h)
      · exact Or.inr (Or.inl (key h))
      · exact Or.inr (Or.inr (key h)))
  refine ⟨R, ?_, fun Q' hQ' => ?_⟩
  · rw [Nat.card_coe_set_eq]; exact hc
  · obtain ⟨y, hy, hr⟩ := h Q' hQ'
    exact ⟨y, hy, hr⟩

end NikolovSegal.MS.Forms
