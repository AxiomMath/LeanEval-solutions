import Mathlib
import LeanEval.Chowla.ChowlaDraft.ExponentialSaving
import LeanEval.Chowla.ChowlaDraft.FixedOffsetMonicRepair
import LeanEval.Chowla.ChowlaDraft.PrimeProgressionFourier
import LeanEval.Chowla.ChowlaDraft.ReciprocalMobiusBound
import LeanEval.Chowla.ChowlaDraft.UniformRationalAffineBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Möbius bound in arithmetic progressions of polynomials

Chooses cutoff parameters and combines the Fourier and hyperbola estimates to obtain a uniform power-saving bound `PrimeProgressionMobiusBound` for Möbius sums over progressions, reduced to the primitive quadratic character bound.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid Filter Asymptotics
open scoped Polynomial BigOperators Classical ChowlaAndTwinPrimeOverFqT

/-- Strict field-size slack allows a fixed cutoff within the corrected reciprocal range. -/
theorem exists_primeProgression_cutoff_parameters {ω c q : ℝ} (hω : 0<ω)
    (hω32 : ω<1/32) (hq : (c*(1+50/(1-32*ω)))^2< q) :
    ∃ θ ε : ℝ, 0<θ ∧ 0<ε ∧ ε<1/25 ∧ 25*ε=1-32*ω-64*θ ∧
      (c*(1+2/ε))^2< q := by
  have hr : 0<1-32*ω := by linarith
  have hc : ContinuousAt (fun θ : ℝ => (c*(1+50/(1-32*ω-64*θ)))^2) 0 := by
    exact (continuousAt_const.mul (continuousAt_const.add
      (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (by simpa using hr.ne')))).pow 2
  have he : ∀ᶠ θ : ℝ in nhds 0, (c*(1+50/(1-32*ω-64*θ)))^2< q := by
    apply hc.eventually_lt continuousAt_const
    simpa using hq
  obtain ⟨r,hr0,hrall⟩ := Metric.eventually_nhds_iff.mp he
  let θ : ℝ := min r ((1-32*ω)/64)/2
  have hmin : 0< min r ((1-32*ω)/64) := lt_min hr0 (by positivity)
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hθr : θ< r := by have hh:=min_le_left r ((1-32*ω)/64); dsimp [θ]; linarith
  have hθsmall : θ<(1-32*ω)/64 := by
    have hh:=min_le_right r ((1-32*ω)/64)
    dsimp [θ]
    linarith
  have hden : 0<1-32*ω-64*θ := by linarith
  let ε := (1-32*ω-64*θ)/25
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε25 : ε<1/25 := by dsimp [ε]; linarith
  have hid : 25*ε=1-32*ω-64*θ := by dsimp [ε]; ring
  refine ⟨θ,ε,hθ,hε,hε25,hid,?_⟩
  have hh : (c*(1+50/(1-32*ω-64*θ)))^2< q := hrall
    (by simpa only [Real.dist_eq,sub_zero,abs_of_pos hθ] using hθr)
  convert hh using 1
  dsimp [ε]
  congr 2
  field_simp
  ring

/-- Below the fixed cutoff the corrected reciprocal estimate applies and saves a
positive fixed proportion of the original progression degree. -/
theorem primeProgression_reciprocal_cutoff {ω θ ε m d k : ℝ}
    (hθ : 0<θ) (hε25 : ε<1/25)
    (hid : 25*ε=1-32*ω-64*θ) (hm : 0≤ m) (hmd : (1-ω)*m≤ d)
    (hdk : d< k) (hk : k<(1+ε)*m) :
    13*k≤14*m ∧ (3/16+θ)*m+25*k/32≤(1-θ/2)*d := by
  have hεm : ε*m≤ m/25 := by nlinarith [mul_le_mul_of_nonneg_right hε25.le hm]
  have hm2 : d≤2*m := by nlinarith
  have hidm : 25*ε*m=(1-32*ω-64*θ)*m := by rw [hid]
  have hraw : (3/16+2*θ)*m+25*k/32≤ d := by nlinarith
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hm2 hθ.le]

/-- Above the fixed cutoff the quotient length has a fixed proportion of both
modulus degree and progression degree, even when the progression degree is much larger. -/
theorem primeProgression_affine_cutoff {ε m d k : ℝ} (hε : 0<ε) (hε1 : ε≤1)
    (hm : 0≤ m) (hdk : d< k) (hk : (1+ε)*m≤ k) :
    ε/2*d≤ k-m ∧ m≤(1/ε)*(k-m) := by
  have hgap : ε*m≤ k-m := by nlinarith
  have hn : 0≤ k-m := (mul_nonneg hε.le hm).trans hgap
  have hεn := mul_le_mul_of_nonneg_right hε1 hn
  have hεd := mul_le_mul_of_nonneg_left hdk.le hε.le
  constructor
  · nlinarith
  · rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hε).mpr (by nlinarith)

variable (F : Type*) [Field F]

variable {F} [Fintype F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Uniform Möbius cancellation in reduced residue progressions whose quotient
length is a fixed proportion of the modulus degree. -/
theorem exists_uniform_primeProgression_mobius_bound_of_affine_bound {ε : ℝ}
    (haffine : ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ a M : Fin 1 → F[X],
      (∀ i, (a i).Monic) → (∀ i, (M i).Monic) →
      (∀ i, IsCoprime (M i) (a i)) →
      (∀ i, ((a i).natDegree : ℝ)≤(1+1/ε)*d) →
      (∀ i, ((M i).natDegree : ℝ)≤(1/ε)*d) →
      (∀ i, (a i).natDegree≠d+(M i).natDegree) →
      (∀ i j, i≠j → a i*M j-a j*M i≠0) →
      ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        ∏ i, moebius (a i+f.val*M i)‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ))) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀≤ n → ∀ M c : F[X], M.Monic → IsCoprime c M →
      c.degree< M.natDegree → (M.natDegree : ℝ)≤(1/ε)*(n : ℝ) →
      ‖∑' g : MonicDegree F n, (moebius (c+g.val*M) : ℝ)‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(n : ℝ)) := by
  obtain ⟨δ,hδ,C,hC,n₁,huniform⟩ := haffine
  refine ⟨δ,hδ,C,hC,max n₁ 2,fun n hn M c hM hcop hc hMdeg => ?_⟩
  have hn2 : 2≤ n := (le_max_right _ _).trans hn
  have hc' : c.degree<(M.natDegree+1 : ℕ) := hc.trans_le (by exact_mod_cast Nat.le_add_right M.natDegree 1)
  have hmon := monicDegree_affine hM hc' (⟨X,monic_X,natDegree_X⟩ : MonicDegree F 1)
  have hnc : (1 : ℝ)≤ n := by exact_mod_cast (show 1≤ n by omega)
  have hnewdeg : ((c+X*M).natDegree : ℝ)≤(1+1/ε)*n := by
    rw [hmon.2,Nat.cast_add,Nat.cast_one]
    nlinarith
  have hgap : (c+X*M).natDegree≠n+M.natDegree := by rw [hmon.2]; omega
  have hb := huniform n ((le_max_left _ _).trans hn)
    (fun _ : Fin 1 => c+X*M) (fun _ : Fin 1 => M)
    (fun _ => hmon.1) (fun _ => hM)
    (fun _ => hcop.symm.add_mul_right_right X)
    (fun _ => hnewdeg) (fun _ => hMdeg) (fun _ => hgap)
    (fun i j hij => (hij (Subsingleton.elim _ _)).elim)
  have hb' : ‖∑' g : MonicDegree F n, moebius ((c+X*M)+g.val*M)‖ ≤
      C*(Nat.card F : ℝ)^((1-δ)*(n : ℝ)) := by simpa only [Fin.prod_univ_one] using hb
  have he := tsum_affine_family_fixedOffsetRepair (fun _ : Fin 1 => c)
    (fun _ : Fin 1 => M) (fun a => moebius (a 0)) (N := 1) (d := n) (by omega)
  have he' : (∑' g : MonicDegree F n, moebius (c+g.val*M)) =
      ∑' g : MonicDegree F n, moebius ((c+X*M)+g.val*M) := by
    simpa only [pow_one] using he
  rw [←he'] at hb'
  let := Fintype.ofFinite (MonicDegree F n)
  simpa only [tsum_fintype,←Int.cast_sum,Int.norm_cast_real] using hb'

/-- Original short-character API. -/
theorem exists_uniform_primeProgression_mobius_bound
    (hbound : QuadraticShortCharacterBound F) (hp : Odd p) {ε : ℝ} (hε : 0<ε)
    (hq : ((p : ℝ)*Real.exp 1*(1+2/ε))^2< Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀≤ n → ∀ M c : F[X], M.Monic → IsCoprime c M →
      c.degree< M.natDegree → (M.natDegree : ℝ)≤(1/ε)*(n : ℝ) →
      ‖∑' g : MonicDegree F n, (moebius (c+g.val*M) : ℝ)‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(n : ℝ)) := by
  have hH : 0≤1/ε := by positivity
  have hA : 0≤1+1/ε := by positivity
  have hfield : ((p : ℝ)*(Fintype.card (Fin 1) : ℝ)*Real.exp 1*
      max (1+2*(1/ε)) ((1+1/ε)+1/ε))^2< Nat.card F := by
    have he : (1+1/ε)+1/ε=1+2*(1/ε) := by ring
    simpa only [Fintype.card_fin,Nat.cast_one,mul_one,he,max_self,mul_one_div] using hq
  exact exists_uniform_primeProgression_mobius_bound_of_affine_bound
    (exists_uniform_rational_affine_power_saving_of_card_gt
      hbound hp (0 : Fin 1) (1+1/ε) (1/ε) hA hH hfield)

/-- Primitive short-character API with the same cutoff and threshold. -/
theorem exists_uniform_primeProgression_mobius_bound_of_primitive
    {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hbound : PrimitiveQuadraticShortBound F A₀) (hp : Odd p) {ε : ℝ} (hε : 0<ε)
    (hq : ((p : ℝ)*Real.exp 1*(1+2/ε))^2< Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀≤ n → ∀ M c : F[X], M.Monic → IsCoprime c M →
      c.degree< M.natDegree → (M.natDegree : ℝ)≤(1/ε)*(n : ℝ) →
      ‖∑' g : MonicDegree F n, (moebius (c+g.val*M) : ℝ)‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(n : ℝ)) := by
  have hH : 0≤1/ε := by positivity
  have hA : 0≤1+1/ε := by positivity
  have hfield : ((p : ℝ)*(Fintype.card (Fin 1) : ℝ)*Real.exp 1*
      max (1+2*(1/ε)) ((1+1/ε)+1/ε))^2< Nat.card F := by
    have he : (1+1/ε)+1/ε=1+2*(1/ε) := by ring
    simpa only [Fintype.card_fin,Nat.cast_one,mul_one,he,max_self,mul_one_div] using hq
  exact exists_uniform_primeProgression_mobius_bound_of_affine_bound
    (exists_uniform_rational_affine_power_saving_of_card_gt_of_primitive
      hA₀ hbound hp (0 : Fin 1) (1+1/ε) (1/ε) hA hH hfield)

/-- The exact reduced-residue Möbius estimate, uniform over every positive cutoff. -/
def PrimeProgressionMobiusBound (F : Type*) [Field F] [Fintype F] (p : ℕ) : Prop :=
  ∀ {ε : ℝ}, 0<ε → ((p : ℝ)*Real.exp 1*(1+2/ε))^2< Nat.card F →
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀≤ n → ∀ M c : F[X], M.Monic → IsCoprime c M →
      c.degree< M.natDegree → (M.natDegree : ℝ)≤(1/ε)*(n : ℝ) →
      ‖∑' g : MonicDegree F n, (moebius (c+g.val*M) : ℝ)‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(n : ℝ))

/-- Swapping the complementary factors exposes one residue-progression sum for each complement. -/
theorem primeProgressionFactorSum_eq_complements (M a : F[X]) (k ℓ : ℕ) :
    (∑' A : MonicDegree F k, (moebius A.val : ℝ)*(primeProgressionFactorCount M a A.val ℓ : ℝ)) =
      ∑' B : MonicDegree F ℓ, ∑' A : MonicDegree F k,
        if M∣B.val*A.val-a then (moebius A.val : ℝ) else 0 := by
  let : ∀ n, Fintype (MonicDegree F n) := fun n => Fintype.ofFinite _
  simp only [←tsum_primeProgressionFactor_indicator,tsum_fintype,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B hB
  apply Finset.sum_congr rfl
  intro A hA
  rw [mul_comm A.val B.val]
  split_ifs <;> simp

omit [Fintype F] in
/-- Every invertible complementary factor yields a reduced inverse residue. -/
theorem exists_reduced_inverse_progression_residue {B M : F[X]} (hM : M.Monic)
    (hBM : IsCoprime B M) (a : F[X]) :
    ∃ c : F[X], c.degree< M.natDegree ∧ ∀ A : F[X], M∣B*A-a ↔ M∣A-c := by
  obtain ⟨b,hb⟩ := exists_inverse_progression_residue hBM a
  refine ⟨b %ₘ M,?_,fun A => ?_⟩
  · simpa only [degree_eq_natDegree hM.ne_zero] using degree_modByMonic_lt b hM
  · rw [hb]
    have hd : M∣b %ₘ M-b := dvd_modByMonic_sub b M
    constructor
    · intro h
      convert dvd_sub h hd using 1
      ring
    · intro h
      convert dvd_add h hd using 1
      ring

/-- A reciprocal-congruence Möbius sum is controlled by a uniform reduced-residue bound. -/
theorem norm_primeProgression_congruence_sum_le {M a B : F[X]} (hM : M.Monic)
    (ha : IsCoprime a M) (hBM : IsCoprime B M) (k : ℕ) (hmk : M.natDegree≤ k)
    {E : ℝ}
    (hbound : ∀ c : F[X], IsCoprime c M → c.degree< M.natDegree →
      ‖∑' g : MonicDegree F (k-M.natDegree), (moebius (c+g.val*M) : ℝ)‖≤ E) :
    ‖∑' A : MonicDegree F k, if M∣B*A.val-a then (moebius A.val : ℝ) else 0‖≤ E := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [Nat.add_sub_cancel_left] at hbound
  obtain ⟨c,hc,hcong⟩ := exists_reduced_inverse_progression_residue hM hBM a
  have hcc : IsCoprime c M := isCoprime_of_mul_congr ha
    (by rw [mul_comm]; exact (hcong c).mpr (by simp))
  have hck : c.degree<(M.natDegree+n : ℕ) :=
    hc.trans_le (by exact_mod_cast Nat.le_add_right M.natDegree n)
  have he := tsum_monicDegree_affine_eq_congruence hM hck (fun f => (moebius f : ℝ))
  simpa only [hcong,←he] using hbound c hcc hc

/-- Summing the complements costs exactly their cardinality, with no modulus-degree factor. -/
theorem norm_primeProgressionFactorSum_le_affine {M a : F[X]} (hM : M.Monic)
    (ha : IsCoprime a M) (k ℓ : ℕ) (hmk : M.natDegree≤ k) {E : ℝ} (hE : 0≤ E)
    (hbound : ∀ c : F[X], IsCoprime c M → c.degree< M.natDegree →
      ‖∑' g : MonicDegree F (k-M.natDegree), (moebius (c+g.val*M) : ℝ)‖≤ E) :
    ‖∑' A : MonicDegree F k, (moebius A.val : ℝ)*(primeProgressionFactorCount M a A.val ℓ : ℝ)‖ ≤
      (Nat.card F : ℝ)^ℓ*E := by
  rw [primeProgressionFactorSum_eq_complements]
  let := Fintype.ofFinite (MonicDegree F ℓ)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _B : MonicDegree F ℓ, E := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro B hB
      by_cases hc : IsCoprime B.val M
      · exact norm_primeProgression_congruence_sum_le hM ha hc k hmk hbound
      · have he : (∑' A : MonicDegree F k,
            if M∣B.val*A.val-a then (moebius A.val : ℝ) else 0)=0 := by
          calc
            _ = ∑' _A : MonicDegree F k, (0 : ℝ) := by
              apply tsum_congr
              intro A
              exact ite_eq_right (fun h => hc (isCoprime_of_mul_congr ha h))
            _ = 0 := by simp
        simpa only [he,norm_zero] using hE
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [←Nat.card_eq_fintype_card,card_monic_natDegree,Nat.cast_pow]

omit [Fact (Nat.Prime p)] [CharP F p] in
/-- The corrected reciprocal range and the fixed affine cutoff give a uniform
power saving for the entire large-divisor remainder. -/
theorem exists_primeProgressionDivisorDegreeTerm_bound_of_mobius_bound
    (hshort : PrimeProgressionMobiusBound F p) (hrec : CorrectedReciprocalMobiusBound F)
    {ω : ℝ} (hω : 0<ω) (hω32 : ω<1/32)
    (hq : (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*ω))^2< Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ M a : F[X], M.Monic → Squarefree M → IsCoprime a M →
      (1-ω)*(M.natDegree : ℝ)≤ d →
      ∀ k ∈ Finset.Ico (d+1) (M.natDegree+d+1),
        ‖primeProgressionDivisorDegreeTerm M a d k‖≤(k : ℝ)*C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  have hfield : (((p : ℝ)*Real.exp 1)*(1+50/(1-32*ω)))^2< Nat.card F := by
    convert hq using 1
    ring
  obtain ⟨θ,ε,hθ,hε,hε25,hid,hεfield⟩ := exists_primeProgression_cutoff_parameters hω hω32 hfield
  obtain ⟨δA,hδA,CA,hCA,n₀,hA⟩ := hshort hε hεfield
  obtain ⟨CR,hCR,hR⟩ := hrec θ hθ
  let γ := min (θ/2) (δA*ε/2)
  have hγ : 0<γ := lt_min (by positivity) (by positivity)
  have hq1 : (1 : ℝ)< Nat.card F := by
    exact_mod_cast (show 1< Nat.card F by simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F))
  have hq0 : (0 : ℝ)< Nat.card F := zero_lt_one.trans hq1
  obtain ⟨d₁,hd₁⟩ := exists_nat_ge (2*(n₀ : ℝ)/ε)
  refine ⟨γ,hγ,CR+CA,by positivity,d₁,fun d hd M a hM hsM ha hmd k hk => ?_⟩
  have hdR : (0 : ℝ)≤ d := Nat.cast_nonneg d
  have hmR : (0 : ℝ)≤ M.natDegree := Nat.cast_nonneg _
  have hn₀ : (n₀ : ℝ)≤ε/2*d := by
    have hd₁R : (d₁ : ℝ)≤ d := by exact_mod_cast hd
    have hh := (div_le_iff₀ hε).mp (hd₁.trans hd₁R)
    nlinarith only [hh]
  have hγθ : γ≤θ/2 := min_le_left _ _
  have hγA : γ≤δA*ε/2 := min_le_right _ _
  have hdk : d< k := by have hh:=(Finset.mem_Ico.mp hk).1; omega
  have hkN : k≤ M.natDegree+d := by have hh:=(Finset.mem_Ico.mp hk).2; omega
  have hdkR : (d : ℝ)< k := by exact_mod_cast hdk
  by_cases hcut : (k : ℝ)<(1+ε)*M.natDegree
  · obtain ⟨hkrange,hexponent⟩ := primeProgression_reciprocal_cutoff hθ hε25 hid hmR hmd hdkR hcut
    have hkrangeN : 13*k≤14*M.natDegree := by exact_mod_cast hkrange
    have hb := norm_primeProgressionDivisorDegreeTerm_le hM ha d k (by omega)
      (fun ψ => by
        simpa only [primeProgressionReciprocalResidue,AddChar.compAddMonoidHom_apply,
          AddMonoidHom.mulRight_apply] using
          hR M hM hsM k hkrangeN (ψ.compAddMonoidHom (AddMonoidHom.mulRight (AdjoinRoot.mk M a))))
    have heg : (3/16+θ)*(M.natDegree : ℝ)+25*(k : ℝ)/32≤(1-γ)*d :=
      hexponent.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hγθ 1) hdR)
    calc
      _ ≤ (k : ℝ)*(CR*(Nat.card F : ℝ)^((3/16+θ)*(M.natDegree : ℝ)+25*(k : ℝ)/32)) := hb
      _ ≤ (k : ℝ)*((CR+CA)*(Nat.card F : ℝ)^((1-γ)*(d : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
        exact mul_le_mul (le_add_of_nonneg_right hCA.le) (Real.rpow_le_rpow_of_exponent_le hq1.le heg)
          (Real.rpow_nonneg hq0.le _) (by positivity)
      _ = _ := by ring
  · have hcut' : (1+ε)*(M.natDegree : ℝ)≤ k := le_of_not_gt hcut
    obtain ⟨hlen,hMratio⟩ := primeProgression_affine_cutoff hε (by linarith only [hε25] : ε≤1) hmR hdkR hcut'
    have hmk : M.natDegree≤ k := by
      have hh : (M.natDegree : ℝ)≤ k := by nlinarith only [hcut',mul_nonneg hε.le hmR]
      exact_mod_cast hh
    have hlenN : ε/2*(d : ℝ)≤((k-M.natDegree : ℕ) : ℝ) := by simpa only [Nat.cast_sub hmk] using hlen
    have hn : n₀≤ k-M.natDegree := by exact_mod_cast hn₀.trans hlenN
    have hratio : (M.natDegree : ℝ)≤(1/ε)*((k-M.natDegree : ℕ) : ℝ) := by
      simpa only [Nat.cast_sub hmk] using hMratio
    have hf := norm_primeProgressionFactorSum_le_affine hM ha k (M.natDegree+d-k) hmk
      (show 0≤ CA*(Nat.card F : ℝ)^((1-δA)*((k-M.natDegree : ℕ) : ℝ)) by positivity)
      (fun c hc hcdeg => hA (k-M.natDegree) hn M c hM hc hcdeg hratio)
    have hlength : ((M.natDegree+d-k : ℕ) : ℝ)+((k-M.natDegree : ℕ) : ℝ)=(d : ℝ) := by
      exact_mod_cast (show (M.natDegree+d-k)+(k-M.natDegree)=d by omega)
    have hsave : (d : ℝ)-δA*((k-M.natDegree : ℕ) : ℝ)≤(1-γ)*d := by
      have hh := mul_le_mul_of_nonneg_left hlenN hδA.le
      have hg := mul_le_mul_of_nonneg_right hγA hdR
      nlinarith only [hh,hg]
    have hf' : ‖∑' A : MonicDegree F k,
        (moebius A.val : ℝ)*(primeProgressionFactorCount M a A.val (M.natDegree+d-k) : ℝ)‖≤
        (CR+CA)*(Nat.card F : ℝ)^((1-γ)*(d : ℝ)) := by
      calc
        _ ≤ _ := hf
        _ = CA*(Nat.card F : ℝ)^((d : ℝ)-δA*((k-M.natDegree : ℕ) : ℝ)) := by
          rw [←Real.rpow_natCast]
          calc
            _ = CA*((Nat.card F : ℝ)^((M.natDegree+d-k : ℕ) : ℝ)*
                (Nat.card F : ℝ)^((1-δA)*((k-M.natDegree : ℕ) : ℝ))) := by ring
            _ = _ := by rw [←Real.rpow_add hq0]; congr 2; nlinarith only [hlength]
        _ ≤ (CR+CA)*(Nat.card F : ℝ)^((1-γ)*(d : ℝ)) :=
          mul_le_mul (le_add_of_nonneg_left hCR.le) (Real.rpow_le_rpow_of_exponent_le hq1.le hsave)
            (Real.rpow_nonneg hq0.le _) (by positivity)
    rw [primeProgressionDivisorDegreeTerm,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg k)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg k)

/-- Original API with the same numerical assumptions. -/
theorem exists_primeProgressionDivisorDegreeTerm_bound
    (hshort : QuadraticShortCharacterBound F) (hrec : CorrectedReciprocalMobiusBound F)
    (hp : Odd p) {ω : ℝ} (hω : 0<ω) (hω32 : ω<1/32)
    (hq : (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*ω))^2< Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ M a : F[X], M.Monic → Squarefree M → IsCoprime a M →
      (1-ω)*(M.natDegree : ℝ)≤ d →
      ∀ k ∈ Finset.Ico (d+1) (M.natDegree+d+1),
        ‖primeProgressionDivisorDegreeTerm M a d k‖≤(k : ℝ)*C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  exact exists_primeProgressionDivisorDegreeTerm_bound_of_mobius_bound
    (fun {_} hε hfield => exists_uniform_primeProgression_mobius_bound hshort hp hε hfield)
    hrec hω hω32 hq

/-- Primitive API with the same numerical assumptions. -/
theorem exists_primeProgressionDivisorDegreeTerm_bound_of_primitive
    {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hshort : PrimitiveQuadraticShortBound F A₀) (hrec : CorrectedReciprocalMobiusBound F)
    (hp : Odd p) {ω : ℝ} (hω : 0<ω) (hω32 : ω<1/32)
    (hq : (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*ω))^2< Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ M a : F[X], M.Monic → Squarefree M → IsCoprime a M →
      (1-ω)*(M.natDegree : ℝ)≤ d →
      ∀ k ∈ Finset.Ico (d+1) (M.natDegree+d+1),
        ‖primeProgressionDivisorDegreeTerm M a d k‖≤(k : ℝ)*C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  exact exists_primeProgressionDivisorDegreeTerm_bound_of_mobius_bound
    (fun {_} hε hfield => exists_uniform_primeProgression_mobius_bound_of_primitive hA₀ hshort hp hε hfield)
    hrec hω hω32 hq

omit [Fact (Nat.Prime p)] [CharP F p] in
/-- Summing the degree terms and absorbing their quadratic loss gives the large-divisor saving. -/
theorem exists_primeProgressionLargeDivisorTerm_bound_of_mobius_bound
    (hshort : PrimeProgressionMobiusBound F p) (hrec : CorrectedReciprocalMobiusBound F)
    {ω : ℝ} (hω : 0<ω) (hω32 : ω<1/32)
    (hq : (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*ω))^2< Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ M a : F[X], M.Monic → Squarefree M → IsCoprime a M →
      (1-ω)*(M.natDegree : ℝ)≤ d →
      ‖primeProgressionLargeDivisorTerm M a d‖≤ C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  obtain ⟨γ,hγ,C,hC,d₁,hterm⟩ := exists_primeProgressionDivisorDegreeTerm_bound_of_mobius_bound hshort hrec hω hω32 hq
  have hq1 : (1 : ℝ)< Nat.card F := by
    exact_mod_cast (show 1< Nat.card F by simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F))
  have hq0 : (0 : ℝ)< Nat.card F := zero_lt_one.trans hq1
  have hexp := (isLittleO_nat_pow_mul_rpow hq1 (by linarith : 1-γ<1-γ/2) 2).bound
    (by norm_num : (0 : ℝ)<1)
  obtain ⟨d₂,hd₂⟩ := eventually_atTop.mp hexp
  refine ⟨γ/2,by positivity,6*C,by positivity,max d₁ d₂,fun d hd M a hM hsM ha hmd => ?_⟩
  have hmd2 : (M.natDegree : ℝ)≤2*d := by
    nlinarith [mul_nonneg (show 0≤(1 : ℝ)/2-ω by linarith) (Nat.cast_nonneg M.natDegree : (0 : ℝ)≤ M.natDegree)]
  have hcard : (Finset.Ico (d+1) (M.natDegree+d+1)).card=M.natDegree := by
    rw [Nat.card_Ico]
    omega
  have hlarge : ‖primeProgressionLargeDivisorTerm M a d‖≤
      6*C*((d : ℝ)^2*(Nat.card F : ℝ)^((1-γ)*(d : ℝ))) := by
    unfold primeProgressionLargeDivisorTerm
    calc
      _ ≤ ∑ k∈Finset.Ico (d+1) (M.natDegree+d+1),
          (k : ℝ)*C*(Nat.card F : ℝ)^((1-γ)*(d : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (hterm d ((le_max_left _ _).trans hd) M a hM hsM ha hmd))
      _ ≤ ∑ _k∈Finset.Ico (d+1) (M.natDegree+d+1),
          (3*(d : ℝ))*C*(Nat.card F : ℝ)^((1-γ)*(d : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkN : k≤ M.natDegree+d := by have hh:=(Finset.mem_Ico.mp hk).2; omega
        have hkR : (k : ℝ)≤3*d := by
          have hh : (k : ℝ)≤ M.natDegree+d := by exact_mod_cast hkN
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkR (by positivity)) (by positivity)
      _ = (M.natDegree : ℝ)*(3*(d : ℝ)*C*(Nat.card F : ℝ)^((1-γ)*(d : ℝ))) := by
        simp only [Finset.sum_const,hcard,nsmul_eq_mul]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hmd2
          (show 0≤3*(d : ℝ)*C*(Nat.card F : ℝ)^((1-γ)*(d : ℝ)) by positivity)
        exact hh.trans_eq (by ring)
  have habs := hd₂ d ((le_max_right _ _).trans hd)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hq0.le _)),
    Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _),one_mul] at habs
  exact hlarge.trans (mul_le_mul_of_nonneg_left habs (by positivity))

/-- Original API with the same numerical assumptions. -/
theorem exists_primeProgressionLargeDivisorTerm_bound
    (hshort : QuadraticShortCharacterBound F) (hrec : CorrectedReciprocalMobiusBound F)
    (hp : Odd p) {ω : ℝ} (hω : 0<ω) (hω32 : ω<1/32)
    (hq : (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*ω))^2< Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ M a : F[X], M.Monic → Squarefree M → IsCoprime a M →
      (1-ω)*(M.natDegree : ℝ)≤ d →
      ‖primeProgressionLargeDivisorTerm M a d‖≤ C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  exact exists_primeProgressionLargeDivisorTerm_bound_of_mobius_bound
    (fun {_} hε hfield => exists_uniform_primeProgression_mobius_bound hshort hp hε hfield)
    hrec hω hω32 hq

/-- Primitive API with the same numerical assumptions. -/
theorem exists_primeProgressionLargeDivisorTerm_bound_of_primitive
    {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hshort : PrimitiveQuadraticShortBound F A₀) (hrec : CorrectedReciprocalMobiusBound F)
    (hp : Odd p) {ω : ℝ} (hω : 0<ω) (hω32 : ω<1/32)
    (hq : (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*ω))^2< Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ M a : F[X], M.Monic → Squarefree M → IsCoprime a M →
      (1-ω)*(M.natDegree : ℝ)≤ d →
      ‖primeProgressionLargeDivisorTerm M a d‖≤ C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  exact exists_primeProgressionLargeDivisorTerm_bound_of_mobius_bound
    (fun {_} hε hfield => exists_uniform_primeProgression_mobius_bound_of_primitive hA₀ hshort hp hε hfield)
    hrec hω hω32 hq

omit [Fact (Nat.Prime p)] [CharP F p] in
/-- Conditional prime distribution in progressions, using the corrected reciprocal
range and retaining the original field-size threshold and uniform constants. -/
theorem exists_primeProgression_power_saving_of_mobius_bound
    (hshort : PrimeProgressionMobiusBound F p) (hrec : CorrectedReciprocalMobiusBound F)
    {ω : ℝ} (hω : 0<ω) (hω32 : ω<1/32)
    (hq : (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*ω))^2< Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ M a : F[X], M.Monic → Squarefree M → IsCoprime a M →
      a.degree<(M.natDegree+d : ℕ) → (1-ω)*(M.natDegree : ℝ)≤ d →
      ‖primeProgressionVonMangoldtSum M a d-
        (Nat.card F : ℝ)^(M.natDegree+d)/(polynomialTotient M : ℝ)‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  obtain ⟨γ,hγ,CL,hCL,d₀,hL⟩ := exists_primeProgressionLargeDivisorTerm_bound_of_mobius_bound hshort hrec hω hω32 hq
  obtain ⟨CS,hCS,hS⟩ := primeProgressionSmallDivisorError_bound (F := F) (1/6) (by norm_num)
  let δ := min γ (1/2)
  have hδ : 0<δ := lt_min hγ (by norm_num)
  refine ⟨δ,hδ,CL+CS,by positivity,d₀,fun d hd M a hM hsM ha hadeg hmd => ?_⟩
  have hq1 : (1 : ℝ)≤ Nat.card F := by
    exact_mod_cast (show 1≤ Nat.card F by simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := F)).le)
  have hmd2 : (M.natDegree : ℝ)≤2*d := by
    nlinarith [mul_nonneg (show 0≤(1 : ℝ)/2-ω by linarith) (Nat.cast_nonneg M.natDegree : (0 : ℝ)≤ M.natDegree)]
  have hS' : ‖primeProgressionSmallDivisorError M d‖≤ CS*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
    apply (hS M hM hsM d).trans
    apply mul_le_mul_of_nonneg_left _ hCS.le
    apply Real.rpow_le_rpow_of_exponent_le hq1
    have hδhalf : δ≤1/2 := min_le_right _ _
    have hh := mul_le_mul_of_nonneg_right hδhalf (Nat.cast_nonneg d)
    nlinarith
  have hL' : ‖primeProgressionLargeDivisorTerm M a d‖≤ CL*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
    apply (hL d hd M a hM hsM ha hmd).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (min_le_left γ (1/2)) 1) (Nat.cast_nonneg d))) hCL.le
  have he : primeProgressionVonMangoldtSum M a d-
      (Nat.card F : ℝ)^(M.natDegree+d)/(polynomialTotient M : ℝ) =
      primeProgressionSmallDivisorError M d-primeProgressionLargeDivisorTerm M a d := by
    rw [primeProgressionVonMangoldtSum_eq_main_error_large hM ha hadeg]
    ring
  rw [he]
  calc
    _ ≤ ‖primeProgressionSmallDivisorError M d‖+‖primeProgressionLargeDivisorTerm M a d‖ := norm_sub_le _ _
    _ ≤ CS*(Nat.card F : ℝ)^((1-δ)*(d : ℝ))+CL*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := add_le_add hS' hL'
    _ = _ := by ring

/-- Original API with the same numerical assumptions. -/
theorem exists_primeProgression_power_saving
    (hshort : QuadraticShortCharacterBound F) (hrec : CorrectedReciprocalMobiusBound F)
    (hp : Odd p) {ω : ℝ} (hω : 0<ω) (hω32 : ω<1/32)
    (hq : (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*ω))^2< Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ M a : F[X], M.Monic → Squarefree M → IsCoprime a M →
      a.degree<(M.natDegree+d : ℕ) → (1-ω)*(M.natDegree : ℝ)≤ d →
      ‖primeProgressionVonMangoldtSum M a d-
        (Nat.card F : ℝ)^(M.natDegree+d)/(polynomialTotient M : ℝ)‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  exact exists_primeProgression_power_saving_of_mobius_bound
    (fun {_} hε hfield => exists_uniform_primeProgression_mobius_bound hshort hp hε hfield)
    hrec hω hω32 hq

/-- Primitive API with the same numerical assumptions. -/
theorem exists_primeProgression_power_saving_of_primitive
    {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hshort : PrimitiveQuadraticShortBound F A₀) (hrec : CorrectedReciprocalMobiusBound F)
    (hp : Odd p) {ω : ℝ} (hω : 0<ω) (hω32 : ω<1/32)
    (hq : (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*ω))^2< Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ M a : F[X], M.Monic → Squarefree M → IsCoprime a M →
      a.degree<(M.natDegree+d : ℕ) → (1-ω)*(M.natDegree : ℝ)≤ d →
      ‖primeProgressionVonMangoldtSum M a d-
        (Nat.card F : ℝ)^(M.natDegree+d)/(polynomialTotient M : ℝ)‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ)) := by
  exact exists_primeProgression_power_saving_of_mobius_bound
    (fun {_} hε hfield => exists_uniform_primeProgression_mobius_bound_of_primitive hA₀ hshort hp hε hfield)
    hrec hω hω32 hq

end ChowlaAndTwinPrimeOverFqT
