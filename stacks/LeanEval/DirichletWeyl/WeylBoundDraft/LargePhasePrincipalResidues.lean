module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpatialResiduePhaseDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueAmbient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LargePhasePrincipalResidues
open Complex Real MeasureTheory Set ProductMellin PrincipalResidueStrata PrincipalDualRegularization
open PrincipalResidueBound
open scoped ContDiff

/-- All fifteen actual nonempty residue strata, with their original normalization. -/
def nonemptyResidues {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : Space 4 → ℂ) (c : ℝ) : ℂ :=
  ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin 4))), (2*π:ℂ)^S.card * PrincipalResidueStrata.integral χ f S (fun _ => 1-c)

/-- The genuine four-dimensional principal integral remaining after the contour shift. -/
def shiftedPrincipal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : Space 4 → ℂ) (c : ℝ) : ℂ :=
  ∫ t : Space 4, verticalSpectrum f (fun _ => 1-c) t * DualAllPrimes.principal χ (verticalLine (fun _ => 1-c) t)

/-- Exact decomposition with the empty stratum retained, rather than treated as a residue. -/
theorem full_expansion {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ} (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i)
    (hs : Function.support f ⊆ box a b) {c : ℝ} (hc : 0 < c) (hc' : c < 1/2) :
    (∫ t : Space 4, verticalSpectrum f (fun _ => 1+c) t * DualAllPrimes.principal χ (verticalLine (fun _ => 1+c) t)) =
      shiftedPrincipal χ f c + nonemptyResidues χ f c := by
  classical
  rw [PrincipalResidueAmbient.principal_full_expansion hq χ hχ hf ha hs hc hc']
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin 4)))]
  simp only [Finset.card_empty,pow_zero,one_mul]
  rw [PrincipalResidueAmbient.integral_empty χ f (fun _ => 1-c) (fun _ => by linarith)]
  rfl

lemma trace_majorant {f : Space 4 → ℂ} {c B A : ℝ} (hB : 0 ≤ B)
    (S : Finset (Fin 4)) (y : Remaining S)
    (hb : A*(1+‖imaginary S y‖)^13*‖mellin f (line S (fun _ => 1-c) y)‖ ≤ B) :
    (1+‖imaginary S y‖)^8*(A*‖mellin f (line S (fun _ => 1-c) y)‖) ≤ B/(1+‖y‖)^5 := by
  have hm : (1+‖imaginary S y‖)^8*(A*‖mellin f (line S (fun _ => 1-c) y)‖) ≤ B/(1+‖imaginary S y‖)^5 := by
    apply (le_div_iff₀ (by positivity : 0 < (1+‖imaginary S y‖)^5)).mpr
    refine le_trans (le_of_eq ?_) hb
    ring
  apply hm.trans
  apply div_le_div_of_nonneg_left hB (by positivity)
  gcongr
  exact norm_le_imaginary S y

/-- Genuine trace decay yields an integrable majorant for a filled principal residue. -/
lemma integrand_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {f : Space 4 → ℂ} {c ε D B A : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hR : ∀ s : Fin 4 → ℂ, (∀ i, 1-c ≤ (s i).re) →
      ‖regularized χ s‖ ≤ D*(q:ℝ)^(c+ε)*(1+‖s‖)^8)
    (S : Finset (Fin 4)) (y : Remaining S)
    (hb : A*(1+‖imaginary S y‖)^13*‖mellin f (line S (fun _ => 1-c) y)‖ ≤ B) :
    A*‖integrand χ f S (fun _ => 1-c) y‖ ≤
      (3^8*D*B*(q:ℝ)^(c+ε)*(c⁻¹)^(4-S.card))/(1+‖y‖)^5 := by
  have hr : ‖regularized χ (line S (fun _ => 1-c) y)‖ ≤
      (3^8*D*(q:ℝ)^(c+ε))*(1+‖imaginary S y‖)^8 := by
    calc
      _ ≤ D*(q:ℝ)^(c+ε)*(1+‖line S (fun _ => 1-c) y‖)^8 := hR _ (by
        intro i
        simpa [line,verticalLine] using (PrincipalResidueBound.realParts_mem S hc.le i).1)
      _ ≤ D*(q:ℝ)^(c+ε)*(3*(1+‖imaginary S y‖))^8 := by
        gcongr
        exact PrincipalResidueBound.line_norm_le S hc hc' y
      _ = _ := by rw [mul_pow]; ring
  rw [integrand,div_eq_mul_inv,norm_mul,norm_mul]
  calc
    _ ≤ A*(‖mellin f (line S (fun _ => 1-c) y)‖*
        ((3^8*D*(q:ℝ)^(c+ε))*(1+‖imaginary S y‖)^8)*(c⁻¹)^(4-S.card)) := by
      gcongr
      exact PrincipalResidueBound.denominator_bound S hc y
    _ = (3^8*D*(q:ℝ)^(c+ε)*(c⁻¹)^(4-S.card))*
        ((1+‖imaginary S y‖)^8*(A*‖mellin f (line S (fun _ => 1-c) y)‖)) := by ring
    _ ≤ (3^8*D*(q:ℝ)^(c+ε)*(c⁻¹)^(4-S.card))*(B/(1+‖y‖)^5) :=
      mul_le_mul_of_nonneg_left (trace_majorant hB S y hb) (by positivity)
    _ = _ := by ring

/-- Uniform bound on each true residue from its actual order-thirteen trace seminorm. -/
theorem exists_integral_bound (c ε : ℝ) (hc : 0 < c) (hc' : c < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ f : Space 4 → ℂ,
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ S : Finset (Fin 4),
      (∀ y : Remaining S, A*(1+‖imaginary S y‖)^13*‖mellin f (line S (fun _ => 1-c) y)‖ ≤ B) →
      A*‖PrincipalResidueStrata.integral χ f S (fun _ => 1-c)‖ ≤ C*B*(q:ℝ)^(c+ε) := by
  obtain ⟨D,hD,hreg⟩ := PrincipalConductorGrowth.exists_regularized_bound (1-c) ε (by linarith) (by linarith) hε
  let J : ℝ := ∑ S : Finset (Fin 4), kernelMass S
  have hJ : 0 ≤ J := Finset.sum_nonneg (fun S _ => kernelMass_nonneg S)
  refine ⟨3^8*D*(c⁻¹)^4*(J+1),by positivity,?_⟩
  intro q _ hq χ hχ f A B hA hB S hb
  let V := 3^8*D*B*(q:ℝ)^(c+ε)*(c⁻¹)^(4-S.card)
  have hbnd (y : Remaining S) : ‖(A:ℂ)*integrand χ f S (fun _ => 1-c) y‖ ≤ V/(1+‖y‖)^5 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA]
    exact integrand_le χ hc hc' hD.le hB hA
      (by simpa only [sub_sub_cancel] using hreg q hq χ hχ) S y (hb y)
  have h := norm_integral_le_of_norm_le (integrable_fifth S V) (Filter.Eventually.of_forall hbnd)
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA] at h
  have he : (∫ y : Remaining S, V/(1+‖y‖)^5) = V*kernelMass S := by
    simp only [div_eq_mul_inv,integral_const_mul,kernelMass,one_mul]
  rw [he] at h
  have hmass : kernelMass S ≤ J := Finset.single_le_sum (fun R _ => kernelMass_nonneg R) (Finset.mem_univ S)
  calc
    _ ≤ V*kernelMass S := h
    _ ≤ (3^8*D*B*(q:ℝ)^(c+ε)*(c⁻¹)^4)*(J+1) := by
      dsimp [V]
      apply mul_le_mul ?_ (by linarith) (kernelMass_nonneg S) (by positivity)
      exact mul_le_mul_of_nonneg_left (ResiduePowerAlgebra.inverse_dimension_le hc (by linarith) S.card) (by positivity)
    _ = _ := by ring

/-- All nonempty residues retain the same quantitative trace gain. -/
theorem exists_sum_bound (c ε : ℝ) (hc : 0 < c) (hc' : c < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ f : Space 4 → ℂ,
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ S : Finset (Fin 4), S.Nonempty → ∀ y : Remaining S,
        A*(1+‖imaginary S y‖)^13*‖mellin f (line S (fun _ => 1-c) y)‖ ≤ B) →
      A*‖nonemptyResidues χ f c‖ ≤ C*B*(q:ℝ)^(c+ε) := by
  classical
  obtain ⟨D,hD,hbnd⟩ := exists_integral_bound c ε hc hc' hε
  let K : ℝ := ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin 4))), ‖(2*π:ℂ)^S.card‖
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨(K+1)*D,by positivity,?_⟩
  intro q _ hq χ hχ f A B hA hB hb
  calc
    _ ≤ A*∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin 4))),
        ‖(2*π:ℂ)^S.card * PrincipalResidueStrata.integral χ f S (fun _ => 1-c)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hA
    _ = ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin 4))),
        ‖(2*π:ℂ)^S.card‖*(A*‖PrincipalResidueStrata.integral χ f S (fun _ => 1-c)‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [norm_mul]
      ring
    _ ≤ ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin 4))), ‖(2*π:ℂ)^S.card‖*(D*B*(q:ℝ)^(c+ε)) := by
      apply Finset.sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left (hbnd q hq χ hχ f A B hA hB S
        (hb S (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)))) (norm_nonneg _)
    _ = K*(D*B*(q:ℝ)^(c+ε)) := by rw [← Finset.sum_mul]
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hD.le hB) (Real.rpow_nonneg (by positivity : (0:ℝ)≤q) (c+ε))]

/-- One explicit positive scale envelope dominates every residue real-part product. -/
def scaleEnvelope (L : Fin 4 → ℝ) (c : ℝ) : ℝ :=
  ∑ S : Finset (Fin 4), ∏ i, L i^(realParts S (fun _ => 1-c) i)

lemma scaleEnvelope_pos {L : Fin 4 → ℝ} (hL : ∀ i, 0 < L i) (c : ℝ) : 0 < scaleEnvelope L c := by
  unfold scaleEnvelope
  exact Finset.sum_pos (fun S _ => Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (hL i) _)) Finset.univ_nonempty

/-- Actual nonempty principal residue bound from N+15 true spatial jets and the normalized phase. -/
theorem exists_bound (N : ℕ) (c ε : ℝ) (hc : 0 < c) (hc' : c < 1/2) (hε : 0 < ε)
    (a b : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ L : Fin 4 → ℝ, (∀ i, 0 < L i) →
      ∀ G : Space 4 → ℂ, ContDiff ℝ ∞ G → Function.support G ⊆ box a b →
      ∀ B : ℝ, 0 ≤ B → (∀ j ≤ N+15, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j G x‖ ≤ B) →
      ∀ P : ℝ, 1 ≤ |P*CubicPhaseScaling.ratioScale L| →
      |P*CubicPhaseScaling.ratioScale L|^N*
        ‖nonemptyResidues χ (fun x => CubicPhaseMellin.phase P x*MellinScaling.dilate L G x) c‖ ≤
          C*B*scaleEnvelope L c*(q:ℝ)^(c+ε) := by
  obtain ⟨D,hD,htrace⟩ := SpatialResiduePhaseDecay.exists_scaled_bound 13 N a b ha hab
    (isCompact_Icc : IsCompact (Icc (fun _ : Fin 4 => 1-c) (fun _ => 1)))
  obtain ⟨R,hR,hsum⟩ := exists_sum_bound c ε hc hc' hε
  refine ⟨R*D,by positivity,?_⟩
  intro q _ hq χ hχ L hL G hG hs B hB hb P hP
  have he := scaleEnvelope_pos hL c
  have h := hsum q hq χ hχ _ (|P*CubicPhaseScaling.ratioScale L|^N) (D*B*scaleEnvelope L c)
    (by positivity) (by positivity) (by
      intro S hS y
      have h' := htrace L hL G hG hs B hB (by simpa only [show 13+N+2=N+15 by omega] using hb)
        P (fun _ => 1-c) S hP hS
        ⟨fun i => (PrincipalResidueBound.realParts_mem S hc.le i).1,
          fun i => (PrincipalResidueBound.realParts_mem S hc.le i).2⟩ y
      apply h'.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold scaleEnvelope
      exact Finset.single_le_sum (fun R _ => Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hL i).le (realParts R (fun _ => 1-c) i))) (Finset.mem_univ S))
  convert h using 1; ring

end DirichletWeylBound.LargePhasePrincipalResidues
