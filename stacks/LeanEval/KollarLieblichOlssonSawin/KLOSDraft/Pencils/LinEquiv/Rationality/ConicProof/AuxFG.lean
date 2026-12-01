module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.GeometricInj

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `KLOS.Conic.fg_of_embedding`
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u v w

namespace KLOS.Conic.FG

lemma linearIndependent_pow_of_transcendental {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {x : A} (hx : Transcendental R x) :
    LinearIndependent R (fun n : ℕ => x ^ n) := by
  have h := (Polynomial.linearIndependent_powers_iff_aeval (Algebra.lmul R A x) 1).2 (by
    intro p hp
    have : Polynomial.aeval (Algebra.lmul R A x) p 1 = Polynomial.aeval x p := by
      rw [Polynomial.aeval_algHom_apply (Algebra.lmul R A)]
      simp
    rw [this] at hp
    by_contra hp0
    exact hx ⟨p, hp0, hp⟩)
  have e : ∀ n : ℕ, ((Algebra.lmul R A x) ^ n) 1 = x ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih]; simp [pow_succ']
  simpa only [e] using h

variable {k : Type u} [Field k] {F : Type v} [Field F] [Algebra k F]
  {E : Type w} [Field E] [Algebra k E]

/-- The `E`-algebra map `E ⊗_k F → E(X)` induced by `ι`. -/
def phi (ι : F →ₐ[k] RatFunc E) : E ⊗[k] F →ₐ[E] RatFunc E :=
  Algebra.TensorProduct.lift (Algebra.ofId E (RatFunc E)) ι (fun _ _ => Commute.all _ _)

lemma phi_tmul (ι : F →ₐ[k] RatFunc E) (e : E) (a : F) :
    phi ι (e ⊗ₜ[k] a) = algebraMap E (RatFunc E) e * ι a := by
  simp [phi]

lemma phi_one_tmul (ι : F →ₐ[k] RatFunc E) (a : F) :
    phi ι ((1 : E) ⊗ₜ[k] a) = ι a := by
  simp [phi_tmul]

/-- `x^n * v j` is `k`-linearly independent when `v` is `k(x)`-linearly independent. -/
lemma linearIndependent_pow_mul {x : F} (hx : Transcendental k x) {J : Type*} {v : J → F}
    (hv : LinearIndependent (IntermediateField.adjoin k {x}) v) :
    LinearIndependent k (fun p : ℕ × J => x ^ p.1 * v p.2) := by
  have h0 : LinearIndependent k (fun n : ℕ => x ^ n) :=
    linearIndependent_pow_of_transcendental hx
  have h1 : LinearIndependent k (fun n : ℕ =>
      (⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ : IntermediateField.adjoin k {x}) ^ n) := by
    refine LinearIndependent.of_comp (IntermediateField.val _).toLinearMap ?_
    convert h0 using 1
    funext n
    simp
  have := linearIndependent_smul h1 hv
  simpa [Algebra.smul_def] using this

/-- Key step: an `E`-polynomial relation (in `ι x`) among the `ι (v j)` forces all coefficients to
vanish, given injectivity of `phi`. -/
lemma poly_relation_zero (ι : F →ₐ[k] RatFunc E) (hinj : Function.Injective (phi ι))
    {x : F} (hx : Transcendental k x) {J : Type*} {v : J → F}
    (hv : LinearIndependent (IntermediateField.adjoin k {x}) v) (s : Finset J)
    (P : J → Polynomial E)
    (h : ∑ j ∈ s, Polynomial.aeval (ι x) (P j) * ι (v j) = 0) : ∀ j ∈ s, P j = 0 := by
  classical
  have hw := linearIndependent_pow_mul hx hv
  have hw' : LinearIndependent E (fun p : ℕ × J => (1 : E) ⊗ₜ[k] (x ^ p.1 * v p.2)) :=
    Module.Flat.linearIndependent_one_tmul hw
  set N := 1 + s.sup (fun j => (P j).natDegree) with hN
  have hlt : ∀ j ∈ s, (P j).natDegree < N := fun j hj => by
    have := Finset.le_sup (f := fun j => (P j).natDegree) hj
    omega
  have hθ : ∑ j ∈ s, Polynomial.aeval ((1 : E) ⊗ₜ[k] x) (P j) * ((1 : E) ⊗ₜ[k] v j) = 0 := by
    apply hinj
    rw [map_sum, map_zero, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← Polynomial.aeval_algHom_apply, phi_one_tmul, phi_one_tmul]
  have hθ' : ∑ p ∈ (Finset.range N) ×ˢ s, (P p.2).coeff p.1 • ((1 : E) ⊗ₜ[k] (x ^ p.1 * v p.2))
      = 0 := by
    rw [← hθ, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Polynomial.aeval_eq_sum_range' (hlt j hj), Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [Algebra.TensorProduct.tmul_pow, one_pow, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have := (linearIndependent_iff'.1 hw') _ _ hθ'
  intro j hj
  ext n
  by_cases hn : n < N
  · simpa using this (n, j) (Finset.mem_product.2 ⟨Finset.mem_range.2 hn, hj⟩)
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hlt j hj) (not_lt.1 hn))]

lemma linearIndependent_adjoin (ι : F →ₐ[k] RatFunc E) (hinj : Function.Injective (phi ι))
    {x : F} (hx : Transcendental k x) {J : Type*} {v : J → F}
    (hv : LinearIndependent (IntermediateField.adjoin k {x}) v) :
    LinearIndependent (IntermediateField.adjoin E {ι x}) (fun j => ι (v j)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hg' : ∑ j ∈ s, (g j : RatFunc E) * ι (v j) = 0 := by
    have := congrArg (fun z : RatFunc E => z) hg
    simpa [Algebra.smul_def, ← IntermediateField.coe_sum] using this
  have hex : ∀ j, ∃ r t : RatFunc E, r ∈ Algebra.adjoin E {ι x} ∧ t ∈ Algebra.adjoin E {ι x} ∧
      t ≠ 0 ∧ (g j : RatFunc E) = r / t := by
    intro j
    obtain ⟨r, hr, t, ht, e⟩ := IntermediateField.mem_adjoin_iff_div.1 (g j).2
    by_cases h0 : t = 0
    · refine ⟨0, 1, zero_mem _, one_mem _, one_ne_zero, ?_⟩
      simp [e, h0]
    · exact ⟨r, t, hr, ht, h0, e⟩
  choose r t hr ht ht0 hgj using hex
  set b : RatFunc E := ∏ j ∈ s, t j with hb
  have hb0 : b ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ht0 j
  have hbg : ∀ j ∈ s, b * (g j : RatFunc E) = r j * ∏ j' ∈ s.erase j, t j' := by
    intro j hj
    rw [hgj j, hb, ← Finset.mul_prod_erase s t hj]
    field_simp [ht0 j]
  have hmem : ∀ j ∈ s, r j * ∏ j' ∈ s.erase j, t j' ∈ Algebra.adjoin E {ι x} := by
    intro j hj
    exact mul_mem (hr j) (prod_mem fun j' _ => ht j')
  have hP : ∀ j, ∃ P : Polynomial E, j ∈ s → Polynomial.aeval (ι x) P = r j * ∏ j' ∈ s.erase j, t j' := by
    intro j
    by_cases hj : j ∈ s
    · have := hmem j hj
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      obtain ⟨P, hP⟩ := this
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose P hP using hP
  have hrel : ∑ j ∈ s, Polynomial.aeval (ι x) (P j) * ι (v j) = 0 := by
    have : ∑ j ∈ s, Polynomial.aeval (ι x) (P j) * ι (v j) =
        b * ∑ j ∈ s, (g j : RatFunc E) * ι (v j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hP j hj, ← hbg j hj, mul_assoc]
    rw [this, hg', mul_zero]
  have hPi := poly_relation_zero ι hinj hx hv s P hrel i hi
  have : b * (g i : RatFunc E) = 0 := by
    rw [hbg i hi, ← hP i hi, hPi]; simp
  have := (mul_eq_zero.1 this).resolve_left hb0
  exact Subtype.ext this

lemma finrank_pos_of_not_const (f : RatFunc E) (hf : ¬∃ c : E, f = RatFunc.C c) :
    0 < Module.finrank (IntermediateField.adjoin E {f}) (RatFunc E) := by
  rw [RatFunc.finrank_eq_max_natDegree]
  by_contra h0
  have h1 : f.num.natDegree = 0 := by omega
  have h2 : f.denom.natDegree = 0 := by omega
  obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.1 h1
  obtain ⟨b, hb⟩ := Polynomial.natDegree_eq_zero.1 h2
  apply hf
  refine ⟨a / b, ?_⟩
  rw [map_div₀, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ha, hb]
  exact (RatFunc.num_div_denom f).symm

lemma finite_over_adjoin (h1 : Algebra.trdeg k F = 1) [IsDomain (E ⊗[k] F)]
    (ι : F →ₐ[k] RatFunc E) {x : F} (hx : Transcendental k x) (hx' : Transcendental E (ι x))
    (hnc : ¬∃ c : E, ι x = RatFunc.C c) :
    FiniteDimensional (IntermediateField.adjoin k {x}) F := by
  have hinj : Function.Injective (phi ι) := by
    refine KLOS.Abh.C4.injective_of_transcendental h1 hx (phi ι) ?_
    rw [phi_one_tmul]; exact hx'
  have hfin : Module.Finite (IntermediateField.adjoin E {ι x}) (RatFunc E) :=
    Module.finite_of_finrank_pos (finrank_pos_of_not_const _ hnc)
  have hle : Module.rank (IntermediateField.adjoin k {x}) F ≤
      (Module.finrank (IntermediateField.adjoin E {ι x}) (RatFunc E) : ℕ) := by
    refine rank_le fun S hS => ?_
    have hS' : LinearIndependent (IntermediateField.adjoin k {x}) (fun j : S => (j : F)) := hS
    have := linearIndependent_adjoin ι hinj hx hS'
    simpa using this.fintype_card_le_finrank
  exact Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hle (Cardinal.natCast_lt_aleph0))

theorem fg_aux (h1 : Algebra.trdeg k F = 1) [IsDomain (E ⊗[k] F)]
    (ι : F →ₐ[k] RatFunc E) (hι : ∃ f : F, ι f ∉ Set.range (algebraMap E (RatFunc E))) :
    ∃ s : Finset F, IntermediateField.adjoin k (s : Set F) = ⊤ := by
  classical
  obtain ⟨x, hx⟩ := hι
  have hnc : ¬∃ c : E, ι x = RatFunc.C c := fun ⟨c, hc⟩ => hx ⟨c, by rw [hc]; rfl⟩
  have hx' : Transcendental E (ι x) := RatFunc.transcendental_of_ne_C _ hnc
  have hxk : Transcendental k x := by
    intro halg
    exact hx' ((IsAlgebraic.algHom ι halg).tower_top E)
  have := finite_over_adjoin h1 ι hxk hx' hnc
  let b := Module.finBasis (IntermediateField.adjoin k {x}) F
  refine ⟨insert x (Finset.univ.image b), ?_⟩
  rw [eq_top_iff]
  intro y _
  have hK : IntermediateField.adjoin k {x} ≤ IntermediateField.adjoin k
      ((insert x (Finset.univ.image b) : Finset F) : Set F) :=
    IntermediateField.adjoin.mono _ _ _ (by simp)
  rw [← b.sum_repr y]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  refine mul_mem (hK (b.repr y i).2) (IntermediateField.subset_adjoin _ _ ?_)
  simp

end KLOS.Conic.FG

end
