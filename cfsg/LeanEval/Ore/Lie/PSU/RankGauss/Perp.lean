module

public import LeanEval.Ore.Lie.PSU.RankGauss.Form

/-!
# SU_n rank induction: orthogonal complements

The Frobenius involution `sigmaEquiv`, the perpendicular space of a hyperbolic pair (`mem_perp2`, `decomp_mem`, `finrank_perp2`) and its non-degeneracy (`perp2_nondeg`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] (σ : K →+* K) {n : ℕ}

/-- `σ` as a ring equivalence -/
@[expose] def sigmaEquiv (hσσ : ∀ x, σ (σ x) = x) : K ≃+* K :=
  RingEquiv.ofRingHom σ σ (RingHom.ext hσσ) (RingHom.ext hσσ)

theorem sigmaEquiv_pow_two (hσσ : ∀ x, σ (σ x) = x) : sigmaEquiv σ hσσ ^ 2 = 1 := by
  ext x
  simp [pow_two, sigmaEquiv, hσσ]

theorem sigmaEquiv_ne_one (hσσ : ∀ x, σ (σ x) = x) (hne : ∃ c, σ c ≠ c) :
    sigmaEquiv σ hσσ ≠ 1 := by
  obtain ⟨c, hc⟩ := hne
  intro h
  apply hc
  have := congrArg (fun e : K ≃+* K => e c) h
  simpa [sigmaEquiv] using this

theorem hl_isSymm (hσσ : ∀ x, σ (σ x) = x) :
    ((hl σ : (Fin n → K) →ₛₗ[σ] (Fin n → K) →ₗ[K] K)).IsSymm := by
  refine ⟨fun x y => ?_⟩
  simp only [hl_apply]
  rw [hf_comm σ hσσ x y]

/-- the orthogonal complement of `⟨s, t⟩` -/
@[expose] def perp2 (s t : Fin n → K) : Submodule K (Fin n → K) :=
  LinearMap.ker (hl σ s) ⊓ LinearMap.ker (hl σ t)

theorem mem_perp2 {s t x : Fin n → K} : x ∈ perp2 σ s t ↔ hf σ s x = 0 ∧ hf σ t x = 0 := by
  simp [perp2, Submodule.mem_inf]

section
variable (hσσ : ∀ x, σ (σ x) = x) {s t : Fin n → K} (hss : hf σ s s = 0) (htt : hf σ t t = 0)
  (hst : hf σ s t = 1)

include hσσ hst in
theorem hf_ts_eq : hf σ t s = 1 := by
  rw [hf_comm σ hσσ s t, hst, map_one]

include hσσ hss htt hst in
theorem decomp_mem (y : Fin n → K) :
    y - hf σ t y • s - hf σ s y • t ∈ perp2 σ s t := by
  have hts := hf_ts_eq σ hσσ hst
  rw [mem_perp2]
  constructor
  · rw [sub_eq_add_neg, sub_eq_add_neg, hf_add_right, hf_add_right, ← neg_smul, ← neg_smul,
      hf_smul_right, hf_smul_right, hss, hst]
    ring
  · rw [sub_eq_add_neg, sub_eq_add_neg, hf_add_right, hf_add_right, ← neg_smul, ← neg_smul,
      hf_smul_right, hf_smul_right, htt, hts]
    ring

include hσσ hss htt hst in
theorem finrank_perp2 : Module.finrank K (perp2 σ s t) + 2 = n := by
  have hts := hf_ts_eq σ hσσ hst
  let Φ : (Fin n → K) →ₗ[K] K × K := (hl σ s).prod (hl σ t)
  have hker : LinearMap.ker Φ = perp2 σ s t := by
    simp [Φ, perp2, LinearMap.ker_prod]
  have hrange : LinearMap.range Φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, b⟩
    refine ⟨a • t + b • s, ?_⟩
    simp only [Φ, LinearMap.prod_apply, Function.prod, hl_apply]
    refine Prod.ext ?_ ?_ <;> simp only <;>
      rw [hf_add_right, hf_smul_right, hf_smul_right] <;> simp [hss, htt, hst, hts]
  have := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, hker, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun] at this
  omega

include hσσ hss htt hst in
theorem perp2_nondeg :
    (((hl σ : (Fin n → K) →ₛₗ[(sigmaEquiv σ hσσ).toRingHom] (Fin n → K) →ₗ[K] K)).domRestrict₁₂
      (perp2 σ s t) (perp2 σ s t)).Nondegenerate := by
  have hsym := hl_isSymm (n := n) σ hσσ
  have hleft : (((hl σ : (Fin n → K) →ₛₗ[(sigmaEquiv σ hσσ).toRingHom] (Fin n → K) →ₗ[K] K)).domRestrict₁₂
      (perp2 σ s t) (perp2 σ s t)).SeparatingLeft := by
    intro x hx
    apply Subtype.ext
    apply hf_nondeg σ
    intro y
    have hxs : hf σ (x : Fin n → K) s = 0 := by
      rw [hf_comm σ hσσ s x, ((mem_perp2 σ).1 x.2).1, map_zero]
    have hxt : hf σ (x : Fin n → K) t = 0 := by
      rw [hf_comm σ hσσ t x, ((mem_perp2 σ).1 x.2).2, map_zero]
    have hxu : hf σ (x : Fin n → K) (y - hf σ t y • s - hf σ s y • t) = 0 :=
      hx ⟨_, decomp_mem σ hσσ hss htt hst y⟩
    rw [sub_eq_add_neg, sub_eq_add_neg, hf_add_right, hf_add_right, ← neg_smul, ← neg_smul,
      hf_smul_right, hf_smul_right, hxs, hxt] at hxu
    simpa using hxu
  refine ⟨hleft, ?_⟩
  intro x hx
  apply hleft x
  intro y
  exact (hsym.domRestrict _).isRefl y x (hx y)

include hσσ hss htt hst in
theorem exists_perp_orthonormal [Finite K] (hne : ∃ c, σ c ≠ c) :
    ∃ u : Fin (n - 2) → (Fin n → K),
      (∀ k, hf σ s (u k) = 0 ∧ hf σ t (u k) = 0) ∧
      ∀ k l, hf σ (u k) (u l) = if k = l then 1 else 0 := by
  have hdim := finrank_perp2 σ hσσ hss htt hst
  obtain ⟨b, hb⟩ := CFSG.ComponentClassification.CatalogueBHermitian.exists_orthonormal_basis
    ((hl σ : (Fin n → K) →ₛₗ[(sigmaEquiv σ hσσ).toRingHom] (Fin n → K) →ₗ[K] K).domRestrict₁₂
      (perp2 σ s t) (perp2 σ s t))
    ((hl_isSymm (n := n) σ hσσ).domRestrict _)
    (perp2_nondeg σ hσσ hss htt hst) (sigmaEquiv_pow_two σ hσσ) (sigmaEquiv_ne_one σ hσσ hne)
  have hfin : Module.finrank K (perp2 σ s t) = n - 2 := by omega
  let e : Fin (Module.finrank K (perp2 σ s t)) ≃ Fin (n - 2) := finCongr hfin
  refine ⟨fun k => ((b (e.symm k) : perp2 σ s t) : Fin n → K), fun k => ?_, fun k l => ?_⟩
  · exact (mem_perp2 σ).1 (b (e.symm k)).2
  · have := hb (e.symm k) (e.symm l)
    simp only [e.symm.injective.eq_iff] at this
    exact this

end

end CFSG.LeanEval.Ore.SUn
