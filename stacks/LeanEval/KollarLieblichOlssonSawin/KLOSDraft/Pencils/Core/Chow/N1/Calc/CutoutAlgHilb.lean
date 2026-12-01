module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.CutoutAlgNN
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.CutoutAlgHilbNum

set_option maxSynthPendingDepth 3

/-!
# Hilbert-function comparison for a Noether normalisation

Let `D : NNData I` (so `K[x]/I` is finite over the polynomial ring `S = K[Y₀..Y_{n-1}]`, with
homogeneous generators) and `IsHilbDeg I d δ`.  Then `n = d + 1` (growth of the Hilbert function
is `≍ k^{n-1}` from both sides), and if `u` is a linear form whose powers `1, u, …, u^{s-1}` are
linearly independent over `S` in `K[x]/I`, then `s ≤ δ` (the free submodule `⊕ S·uⁱ` has Hilbert
function `~ s k^d / d!`, while that of `K[x]/I` is `~ δ k^d / d!`).
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {m : ℕ}

namespace Hilb

open Polynomial MvPolynomial

variable {I : Ideal (Poly m K)}

/-- The lift `K[Y] → K[x]`, `Yᵢ ↦ yᵢ`. -/
def Phi (D : NNData I) : MvPolynomial (Fin D.n) K →ₐ[K] Poly m K := MvPolynomial.aeval D.y

theorem mk_Phi (D : NNData I) (c : MvPolynomial (Fin D.n) K) :
    Ideal.Quotient.mk I (Phi D c) = nnPhi I D.y c := by
  have h := MvPolynomial.comp_aeval (R := K) (f := D.y) (φ := Ideal.Quotient.mkₐ K I)
  have := congrArg (fun F => F c) h
  simpa [Phi, nnPhi] using this

theorem Phi_homog (D : NNData I) {j : ℕ} {c : MvPolynomial (Fin D.n) K}
    (hc : c.IsHomogeneous j) : (Phi D c).IsHomogeneous j := by
  have := hc.eval₂ (algebraMap K (Poly m K)) D.y (fun r => isHomogeneous_C _ r) D.y_hom
  have e : Phi D c = MvPolynomial.eval₂ (algebraMap K (Poly m K)) D.y c := rfl
  rw [e]
  simpa using this

theorem Phi_mem (D : NNData I) {j : ℕ} {c : MvPolynomial (Fin D.n) K}
    (hc : c ∈ homogeneousSubmodule (Fin D.n) K j) :
    Phi D c ∈ homogeneousSubmodule (Fin (m + 1)) K j :=
  (mem_homogeneousSubmodule _ _).2 (Phi_homog D ((mem_homogeneousSubmodule _ _).1 hc))

theorem comp_Phi (D : NNData I) (k : ℕ) (c : MvPolynomial (Fin D.n) K) :
    homogeneousComponent k (Phi D c) = Phi D (homogeneousComponent k c) := by
  induction c using MvPolynomial.induction_on' with
  | monomial s a =>
    have h1 : (monomial s a : MvPolynomial (Fin D.n) K) ∈
        homogeneousSubmodule (Fin D.n) K (s.degree) :=
      (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ rfl)
    rw [homogeneousComponent_of_mem h1, homogeneousComponent_of_mem (Phi_mem D h1)]
    split_ifs <;> simp
  | add p q hp hq => simp [map_add, hp, hq]

theorem comp_mul_of_mem (k e : ℕ) (P G : Poly m K) (hG : G ∈ homogeneousSubmodule (Fin (m + 1)) K e)
    (hek : e ≤ k) : homogeneousComponent k (P * G) = homogeneousComponent (k - e) P * G := by
  classical
  have h := DirectSum.coe_decompose_mul_of_right_mem
    (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) k (a := P) (b := G) hG
  rw [if_pos hek] at h
  have e1 : ∀ (a : Poly m K) (k : ℕ),
      ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) a k : _) :
        Poly m K) = homogeneousComponent k a :=
    fun a k => MvPolynomial.decomposition.decompose'_apply a k
  rw [e1, e1] at h
  exact h


/-- The `K`-linear map `⊕ᵢ S_{k - aᵢ} → K[x]/I`, `(fᵢ) ↦ Σ φ(fᵢ) · eᵢ`. -/
def Tmap (D : NNData I) (k : ℕ) {N' : ℕ} (a : Fin N' → ℕ) (e : Fin N' → Poly m K) :
    (∀ i, homogeneousSubmodule (Fin D.n) K (k - a i)) →ₗ[K] Poly m K ⧸ I :=
  ∑ i, ((LinearMap.mulRight K (Ideal.Quotient.mk I (e i))).comp (nnPhi I D.y).toLinearMap).comp
    ((Submodule.subtype _).comp
      (LinearMap.proj (R := K) (φ := fun i => homogeneousSubmodule (Fin D.n) K (k - a i)) i))

theorem Tmap_apply (D : NNData I) (k : ℕ) {N' : ℕ} (a : Fin N' → ℕ) (e : Fin N' → Poly m K)
    (f : ∀ i, homogeneousSubmodule (Fin D.n) K (k - a i)) :
    Tmap D k a e f = ∑ i, nnPhi I D.y (f i : MvPolynomial (Fin D.n) K) *
      Ideal.Quotient.mk I (e i) := by
  simp [Tmap]

theorem Tmap_range_le (D : NNData I) (k : ℕ) {N' : ℕ} (a : Fin N' → ℕ) (e : Fin N' → Poly m K)
    (he : ∀ i, (e i).IsHomogeneous (a i)) (hk : ∀ i, a i ≤ k) :
    LinearMap.range (Tmap D k a e) ≤ quotPiece I k := by
  rintro _ ⟨f, rfl⟩
  rw [Tmap_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine ⟨Phi D (f i : MvPolynomial (Fin D.n) K) * e i, ?_, ?_⟩
  · rw [SetLike.mem_coe]
    refine (mem_homogeneousSubmodule _ _).2 ?_
    have := (Phi_homog D ((mem_homogeneousSubmodule _ _).1 (f i).2)).mul (he i)
    rwa [Nat.sub_add_cancel (hk i)] at this
  · simp [mk_Phi]

instance (I : Ideal (Poly m K)) (k : ℕ) : FiniteDimensional K (quotPiece I k) := by
  unfold quotPiece
  infer_instance

theorem Tmap_injective (D : NNData I) (k : ℕ) {N' : ℕ} (a : Fin N' → ℕ) (e : Fin N' → Poly m K)
    (hind : ∀ c : Fin N' → MvPolynomial (Fin D.n) K,
      ∑ i, nnPhi I D.y (c i) * Ideal.Quotient.mk I (e i) = 0 → ∀ i, c i = 0) :
    Function.Injective (Tmap D k a e) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  rw [Tmap_apply] at hf
  funext i
  exact Subtype.ext (hind (fun i => (f i : MvPolynomial (Fin D.n) K)) hf i)

/-- Lower bound for the Hilbert function from a free family. -/
theorem sum_dim_le (D : NNData I) (k : ℕ) {N' : ℕ} (a : Fin N' → ℕ) (e : Fin N' → Poly m K)
    (he : ∀ i, (e i).IsHomogeneous (a i)) (hk : ∀ i, a i ≤ k)
    (hind : ∀ c : Fin N' → MvPolynomial (Fin D.n) K,
      ∑ i, nnPhi I D.y (c i) * Ideal.Quotient.mk I (e i) = 0 → ∀ i, c i = 0) :
    ∑ i, (D.n + (k - a i) - 1).choose (k - a i) ≤ Module.finrank K (quotPiece I k) := by
  have h1 := LinearMap.finrank_range_of_inj (Tmap_injective D k a e hind)
  have h2 := Submodule.finrank_mono (Tmap_range_le D k a e he hk)
  rw [h1, Module.finrank_pi_fintype] at h2
  simpa [finrank_homog] using h2

/-- Upper bound for the Hilbert function from the generators. -/
theorem dim_le_sum (hh : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (D : NNData I) (k : ℕ) (hk : ∀ j, D.deg j ≤ k) :
    Module.finrank K (quotPiece I k) ≤
      ∑ j, (D.n + (k - D.deg j) - 1).choose (k - D.deg j) := by
  classical
  have hle : quotPiece I k ≤ LinearMap.range (Tmap D k D.deg D.g) := by
    rintro _ ⟨F, hF, rfl⟩
    have hF' : F ∈ homogeneousSubmodule (Fin (m + 1)) K k := hF
    obtain ⟨c, hc⟩ := D.fin (Ideal.Quotient.mk I F)
    refine ⟨fun j => ⟨homogeneousComponent (k - D.deg j) (c j),
      (mem_homogeneousSubmodule _ _).2 (homogeneousComponent_isHomogeneous _ _)⟩, ?_⟩
    rw [Tmap_apply]
    simp only [← mk_Phi, ← map_mul, ← map_sum]
    have hE : F - ∑ j, Phi D (c j) * D.g j ∈ I := by
      rw [← Ideal.Quotient.eq]
      simp only [map_sum, map_mul, mk_Phi]
      exact hc
    have hE2 := hh k hE
    have e1 : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)
        (F - ∑ j, Phi D (c j) * D.g j) k : _) : Poly m K) =
        homogeneousComponent k (F - ∑ j, Phi D (c j) * D.g j) :=
      MvPolynomial.decomposition.decompose'_apply _ k
    rw [e1, map_sub, map_sum, homogeneousComponent_of_mem hF', if_pos rfl] at hE2
    have e2 : ∀ j, homogeneousComponent k (Phi D (c j) * D.g j) =
        Phi D (homogeneousComponent (k - D.deg j) (c j)) * D.g j := by
      intro j
      rw [comp_mul_of_mem k (D.deg j) _ _ ((mem_homogeneousSubmodule _ _).2 (D.g_hom j)) (hk j),
        comp_Phi]
    simp only [e2] at hE2
    exact (Ideal.Quotient.eq.2 hE2).symm
  have h2 := Submodule.finrank_mono hle
  refine h2.trans ((LinearMap.finrank_range_le _).trans ?_)
  rw [Module.finrank_pi_fintype]
  simp [finrank_homog]


theorem sum_cast (n' : ℕ) {N' : ℕ} (a : Fin N' → ℕ) (k : ℕ) (hk : ∀ i, a i ≤ k) :
    ((∑ i, (n' + 1 + (k - a i) - 1).choose (k - a i) : ℕ) : ℚ) =
      (shiftSum n' a).eval (k : ℚ) := by
  rw [shiftSum_eval n' a k hk, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show n' + 1 + (k - a i) - 1 = (k - a i) + n' by omega, Nat.choose_symm_add]

end Hilb

/-- `n = d + 1`. -/
theorem NNData.n_eq {I : Ideal (Poly m K)}
    (hh : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (D : NNData I) {d δ : ℕ} (h : IsHilbDeg I d δ) : D.n = d + 1 := by
  classical
  obtain ⟨p, hpd, hp0, hpδ, hev⟩ := h
  have hevk : ∀ᶠ k : ℕ in Filter.atTop,
      (∀ j, D.deg j < k) ∧ (Module.finrank K (quotPiece I k) : ℚ) = p.eval (k : ℚ) := by
    filter_upwards [Filter.eventually_ge_atTop (Finset.univ.sup D.deg + 1), hev] with k hk h2
    refine ⟨fun j => ?_, h2⟩
    have := Finset.le_sup (f := D.deg) (Finset.mem_univ j)
    omega
  -- upper bound: `d < n`
  have hup : d < D.n := by
    by_contra hnd
    push Not at hnd
    rcases hn : D.n with _ | n'
    · refine Hilb.false_of_ev_le p 0 d hpd.le (by simp) (by simpa using hp0) ?_
      filter_upwards [hevk] with k ⟨hk, hk2⟩
      have := Hilb.dim_le_sum hh D k (fun j => (hk j).le)
      rw [hn] at this
      have hz : ∑ j, (0 + (k - D.deg j) - 1).choose (k - D.deg j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => Nat.choose_eq_zero_of_lt ?_
        have := hk j
        omega
      rw [hz] at this
      rw [← hk2]
      simp only [Polynomial.eval_zero]
      exact_mod_cast this
    · rw [hn] at hnd
      refine Hilb.false_of_ev_le p (Hilb.shiftSum n' D.deg) d hpd.le
        ((Hilb.shiftSum_natDegree_le _ _).trans (by omega)) ?_ ?_
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((Hilb.shiftSum_natDegree_le _ _).trans_lt (by omega))]
        exact hp0
      · filter_upwards [hevk] with k ⟨hk, hk2⟩
        have := Hilb.dim_le_sum hh D k (fun j => (hk j).le)
        rw [hn] at this
        rw [← hk2, ← Hilb.sum_cast n' D.deg k (fun j => (hk j).le)]
        exact_mod_cast this
  -- lower bound: `n ≤ d + 1`
  obtain ⟨n', hn⟩ : ∃ n', D.n = n' + 1 := ⟨D.n - 1, by omega⟩
  have hlow : n' ≤ d := by
    by_contra hnd
    push Not at hnd
    have hind : ∀ c : Fin 1 → MvPolynomial (Fin D.n) K,
        ∑ i, nnPhi I D.y (c i) * Ideal.Quotient.mk I ((fun _ : Fin 1 => (1 : Poly m K)) i) = 0 →
          ∀ i, c i = 0 := by
      intro c hc i
      have i0 : i = 0 := Subsingleton.elim _ _
      subst i0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_one,
        mul_one] at hc
      exact D.inj (hc.trans (map_zero _).symm)
    refine Hilb.false_of_ev_le (Hilb.shiftSum n' (fun _ : Fin 1 => 0)) p n'
      (Hilb.shiftSum_natDegree_le _ _) (hpd.le.trans hnd.le) ?_ ?_
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Hilb.shiftSum_coeff]
      positivity
    · filter_upwards [hevk] with k ⟨hk, hk2⟩
      have := Hilb.sum_dim_le D k (fun _ : Fin 1 => 0) (fun _ => 1)
        (fun _ => MvPolynomial.isHomogeneous_one _ _) (fun _ => Nat.zero_le _) hind
      rw [hn] at this
      rw [← hk2, ← Hilb.sum_cast n' _ k (fun _ => Nat.zero_le _)]
      exact_mod_cast this
  omega

/-- If `1, u, …, u^{s-1}` are `S`-linearly independent in `K[x]/I`, `u` of degree one, then `s ≤ δ`. -/
theorem NNData.le_delta {I : Ideal (Poly m K)}
    (hh : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (D : NNData I) {d δ : ℕ} (h : IsHilbDeg I d δ) (u : Poly m K) (hu : u.IsHomogeneous 1)
    (s : ℕ)
    (hind : ∀ c : Fin s → MvPolynomial (Fin D.n) K,
      ∑ i, nnPhi I D.y (c i) * (Ideal.Quotient.mk I u) ^ (i : ℕ) = 0 → ∀ i, c i = 0) :
    s ≤ δ := by
  classical
  have hn := NNData.n_eq hh D h
  obtain ⟨p, hpd, hp0, hpδ, hev⟩ := h
  by_contra hlt
  push Not at hlt
  have hind' : ∀ c : Fin s → MvPolynomial (Fin D.n) K,
      ∑ i, nnPhi I D.y (c i) * Ideal.Quotient.mk I ((fun i : Fin s => u ^ (i : ℕ)) i) = 0 →
        ∀ i, c i = 0 := by
    intro c hc
    apply hind c
    simpa [map_pow] using hc
  have hfd : (d.factorial : ℚ) ≠ 0 := by positivity
  refine Hilb.false_of_ev_le (Hilb.shiftSum d (fun i : Fin s => (i : ℕ))) p d
    (Hilb.shiftSum_natDegree_le _ _) hpd.le ?_ ?_
  · rw [Hilb.shiftSum_coeff]
    have : p.coeff d = (δ : ℚ) / d.factorial := by
      rw [eq_div_iff hfd]; exact hpδ
    rw [this]
    apply div_lt_div_of_pos_right _ (by positivity)
    exact_mod_cast hlt
  · filter_upwards [Filter.eventually_ge_atTop s, hev] with k hk hk2
    have hk' : ∀ i : Fin s, (i : ℕ) ≤ k := fun i => (Nat.le_of_lt i.2).trans hk
    have := Hilb.sum_dim_le D k (fun i : Fin s => (i : ℕ)) (fun i => u ^ (i : ℕ))
      (fun i => by simpa using hu.pow (i : ℕ)) hk' hind'
    rw [hn] at this
    rw [← hk2, ← Hilb.sum_cast d _ k hk']
    exact_mod_cast this


end KLOS.Chow.N1.Calc.Emb

end
