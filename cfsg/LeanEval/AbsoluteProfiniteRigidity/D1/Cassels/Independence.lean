module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Algebraic.Cardinality
public import LeanEval.AbsoluteProfiniteRigidity.D1.Cassels.Hensel
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# D1 node CAS, helper: algebraically independent `p`-adic integers

`ℚ_[p]` is uncountable (`uncountable_padic`), hence contains finitely many algebraically independent elements; after scaling and affine reparametrisation (`algebraicIndependent_affine`) one gets algebraically independent `τ i ∈ ℤ_[p]` with prescribed residues mod `p` (`exists_tau`). Used in the Cassels embedding theorem (BMRS Lemma 4.2 replacement).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

/-- `ℚ_[p]` is uncountable. -/
theorem uncountable_padic (p : ℕ) [Fact p.Prime] : Uncountable ℚ_[p] := by
  have hperf : Perfect (Set.univ : Set ℚ_[p]) := by
    refine ⟨isClosed_univ, ?_⟩
    intro x _
    rw [AccPt, Filter.principal_univ, inf_top_eq]
    infer_instance
  obtain ⟨f, -, -, hf⟩ := hperf.exists_nat_bool_injection Set.univ_nonempty
  haveI : Uncountable (ℕ → Bool) := by
    refine ⟨fun hc => ?_⟩
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hg (fun m => !g m m)
    have := congrFun hn n
    cases h : g n n <;> simp_all
  exact hf.uncountable

/-- `ℚ_[p]` contains finitely many (any finite index type) algebraically independent elements over `ℚ`. -/
theorem exists_algebraicIndependent_padic (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] :
    ∃ u : ι → ℚ_[p], AlgebraicIndependent ℚ u := by
  haveI := uncountable_padic p
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℚ ℚ_[p]
  have hinf : Infinite B := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    haveI := hB.isAlgebraic
    have hc : Countable (Algebra.adjoin ℚ (Set.range ((↑) : B → ℚ_[p]))) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      haveI : Countable (MvPolynomial B ℚ) := by
        rw [← Cardinal.mk_le_aleph0_iff]
        refine (MvPolynomial.cardinalMk_le_max).trans (max_le (max_le ?_ ?_) le_rfl)
        · exact Cardinal.mk_le_aleph0
        · exact Cardinal.mk_le_aleph0
      exact (AlgHom.rangeRestrict_surjective _).countable
    have h1 := Algebra.IsAlgebraic.cardinalMk_le_max
      (Algebra.adjoin ℚ (Set.range ((↑) : B → ℚ_[p]))) ℚ_[p]
    have h2 : Cardinal.mk (Algebra.adjoin ℚ (Set.range ((↑) : B → ℚ_[p]))) ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0
    have h3 : Cardinal.mk ℚ_[p] ≤ Cardinal.aleph0 := h1.trans (max_le h2 le_rfl)
    exact not_countable (Cardinal.mk_le_aleph0_iff.1 h3)
  obtain ⟨e⟩ : Nonempty (ι ↪ B) := by
    rw [← Cardinal.le_def]
    exact Cardinal.mk_lt_aleph0.le.trans (Cardinal.infinite_iff.1 hinf)
  exact ⟨_, hB.1.comp e e.injective⟩

/-- Affine reparametrisation `a i + c i * u i` (with `c i ≠ 0`) preserves algebraic independence over a field. -/
theorem algebraicIndependent_affine {ι : Type} {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    {u : ι → L} (hu : AlgebraicIndependent K u) (a c : ι → K) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent K (fun i => algebraMap K L (a i) + algebraMap K L (c i) * u i) := by
  rw [algebraicIndependent_iff_injective_aeval] at hu ⊢
  let φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    MvPolynomial.aeval (fun i => MvPolynomial.C (a i) + MvPolynomial.C (c i) * MvPolynomial.X i)
  let φ' : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    MvPolynomial.aeval (fun i => MvPolynomial.C (-(a i) / c i) + MvPolynomial.C (1 / c i) * MvPolynomial.X i)
  have hφ : φ'.comp φ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    have := hc i
    simp only [φ, φ', AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
    have h1 : c i * (-(a i) / c i) = -(a i) := by field_simp
    have h2 : c i * (1 / c i) = 1 := by field_simp
    rw [mul_add, ← mul_assoc, ← MvPolynomial.C_mul, ← MvPolynomial.C_mul, h1, h2]
    simp
  have hinj : Function.Injective φ := Function.LeftInverse.injective (g := φ') (fun P => by
    simpa using congrArg (fun f => f P) hφ)
  have : (MvPolynomial.aeval (fun i => algebraMap K L (a i) + algebraMap K L (c i) * u i) :
      MvPolynomial ι K →ₐ[K] L) = (MvPolynomial.aeval u).comp φ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [φ]
  rw [this]
  exact hu.comp hinj

/-- For any finite index type there are algebraically independent `τ i ∈ ℤ_[p]` over `ℤ` reducing mod `p` to prescribed integers `t0 i`. -/
theorem exists_tau (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (t0 : ι → ℤ) :
    ∃ τ : ι → ℤ_[p], (∀ i, PadicInt.toZMod (τ i) = ((t0 i : ℤ) : ZMod p)) ∧
      Function.Injective (MvPolynomial.aeval τ : MvPolynomial ι ℤ →ₐ[ℤ] ℤ_[p]) := by
  obtain ⟨u, hu⟩ := exists_algebraicIndependent_padic p ι
  have hk : ∀ i, ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * u i‖ < 1 := by
    intro i
    have hp1 : ‖(p : ℚ_[p])‖ < 1 := by
      rw [Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖u i‖ + 1) by positivity) hp1
    refine ⟨k, ?_⟩
    rw [norm_mul, norm_pow]
    have h0 := norm_nonneg (u i)
    calc ‖(p : ℚ_[p])‖ ^ k * ‖u i‖ ≤ 1 / (‖u i‖ + 1) * ‖u i‖ := by gcongr
      _ < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
        linarith
  choose k hk using hk
  let z : ι → ℤ_[p] := fun i => ⟨(p : ℚ_[p]) ^ (k i) * u i, (hk i).le⟩
  have hz : ∀ i, ‖z i‖ < 1 := fun i => by
    rw [PadicInt.norm_def]; exact hk i
  let τ : ι → ℤ_[p] := fun i => (t0 i : ℤ_[p]) + z i
  have hcoe : ∀ i, ((τ i : ℤ_[p]) : ℚ_[p]) =
      algebraMap ℚ ℚ_[p] (t0 i : ℚ) + algebraMap ℚ ℚ_[p] ((p : ℚ) ^ (k i)) * u i := by
    intro i; simp only [τ, z, PadicInt.coe_add, PadicInt.coe_intCast, eq_intCast, map_pow, map_natCast, eq_ratCast]; push_cast; rfl
  refine ⟨τ, fun i => ?_, ?_⟩
  · simp only [τ, map_add, map_intCast]
    rw [(padicInt_toZMod_eq_zero_iff p _).2 (hz i), add_zero]
  · have hind := algebraicIndependent_affine hu (fun i => (t0 i : ℚ)) (fun i => (p : ℚ) ^ (k i))
      (fun i => pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    have hind' : AlgebraicIndependent ℚ (fun i => ((τ i : ℤ_[p]) : ℚ_[p])) := by
      simpa only [hcoe] using hind
    rw [algebraicIndependent_iff_injective_aeval] at hind'
    intro P Q hPQ
    have hE : (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).comp
        (MvPolynomial.aeval τ : MvPolynomial ι ℤ →ₐ[ℤ] ℤ_[p]).toRingHom =
        (MvPolynomial.aeval (fun i => ((τ i : ℤ_[p]) : ℚ_[p])) :
          MvPolynomial ι ℚ →ₐ[ℚ] ℚ_[p]).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp
      · intro i; simp
    have h1 := congrArg (fun f : MvPolynomial ι ℤ →+* ℚ_[p] => f P) hE
    have h2 := congrArg (fun f : MvPolynomial ι ℤ →+* ℚ_[p] => f Q) hE
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2
    have h3 : (MvPolynomial.aeval (fun i => ((τ i : ℤ_[p]) : ℚ_[p])) :
          MvPolynomial ι ℚ →ₐ[ℚ] ℚ_[p]) (MvPolynomial.map (Int.castRingHom ℚ) P) =
        (MvPolynomial.aeval (fun i => ((τ i : ℤ_[p]) : ℚ_[p])) :
          MvPolynomial ι ℚ →ₐ[ℚ] ℚ_[p]) (MvPolynomial.map (Int.castRingHom ℚ) Q) := by
      rw [← h1, ← h2, hPQ]
    exact MvPolynomial.map_injective _ Int.cast_injective (hind' h3)

end AbsoluteProfiniteRigidity.Submission.D1
