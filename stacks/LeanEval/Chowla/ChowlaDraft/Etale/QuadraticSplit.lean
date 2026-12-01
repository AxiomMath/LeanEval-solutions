module

public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.RingTheory.Spectrum.Prime.Topology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Splitting of the quadratic cover when `A[Y]/(Y² - G)` is disconnected

If `A` has no nontrivial idempotents and `A[Y]/(Y² - G)` has one, then `2` and `G` are units,
`G = v²`, and `A[Y]/(Y² - G) ≃ₐ[A] A × A`.
-/

@[expose] public noncomputable section

open Polynomial AlgebraicGeometry CategoryTheory Limits

universe u

namespace ChowlaDraft.QuadraticCover

section Alg

variable {A : Type u} [CommRing A] [Nontrivial A] (G : A)

/-- Every element of `A[√G]` is of the form `a + b √G` with `a, b ∈ A`. -/
lemma exists_decomp (x : Ring G) :
    ∃ a b : A, x = algebraMap A (Ring G) a + algebraMap A (Ring G) b * AdjoinRoot.root (poly G) := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  have hdeg : (f %ₘ poly G).degree < (poly G).degree :=
    degree_modByMonic_lt _ (monic_poly G)
  have h2 : (poly G).degree = 2 := by
    rw [poly]; exact degree_X_pow_sub_C (by norm_num) _
  have hle : (f %ₘ poly G).degree ≤ 1 := by
    rw [h2] at hdeg
    generalize (f %ₘ poly G).degree = d at hdeg ⊢
    rcases d with _ | n
    · exact bot_le
    · have : ((n : ℕ) : WithBot ℕ) < 2 := hdeg
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp this))
  have hx : AdjoinRoot.mk (poly G) f = AdjoinRoot.mk (poly G) (f %ₘ poly G) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨f /ₘ poly G, by
      have := modByMonic_add_div f (poly G); linear_combination -this⟩
  refine ⟨(f %ₘ poly G).coeff 0, (f %ₘ poly G).coeff 1, ?_⟩
  rw [hx, eq_X_add_C_of_degree_le_one hle]
  simp [AdjoinRoot.algebraMap_eq, AdjoinRoot.mk_X]
  ring

/-- The decomposition `a + b √G` is unique: `a + b √G = 0` forces `a = b = 0`. -/
lemma decomp_eq_zero {a b : A}
    (h : algebraMap A (Ring G) a + algebraMap A (Ring G) b * AdjoinRoot.root (poly G) = 0) :
    a = 0 ∧ b = 0 := by
  have h' : AdjoinRoot.mk (poly G) (C a + C b * Polynomial.X : A[X]) = 0 := by
    simpa [AdjoinRoot.algebraMap_eq, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at h'
  have hd : (C a + C b * Polynomial.X : A[X]).degree < (poly G).degree := by
    have : (poly G).degree = 2 := by rw [poly]; exact degree_X_pow_sub_C (by norm_num) _
    rw [this]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
    · exact lt_of_le_of_lt (degree_C_mul_X_le b) (by norm_num)
  have h0 : (C a + C b * Polynomial.X : A[X]) = 0 := by
    rw [← (modByMonic_eq_self_iff (monic_poly G)).mpr hd]
    exact (modByMonic_eq_zero_iff_dvd (monic_poly G)).mpr h'
  have c0 := congrArg (fun p => p.coeff 0) h0
  have c1 := congrArg (fun p => p.coeff 1) h0
  simp at c0 c1
  exact ⟨c0, c1⟩

/-- Algebraic core: an idempotent `a + bY` of `A[Y]/(Y²-G)` that is nontrivial forces
`4 b² G = 1` provided `A` has only trivial idempotents. -/
lemma four_mul_sq_mul_eq_one (hA : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1)
    {x : Ring G} (hx : IsIdempotentElem x) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ b : A, 4 * b ^ 2 * G = 1 := by
  obtain ⟨a, b, rfl⟩ := exists_decomp G x
  have hsq := root_sq G
  have key : algebraMap A (Ring G) (a ^ 2 + b ^ 2 * G - a) +
      algebraMap A (Ring G) (2 * a * b - b) * AdjoinRoot.root (poly G) = 0 := by
    have := hx.eq
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    linear_combination this - (algebraMap A (Ring G) b) ^ 2 * hsq
  obtain ⟨e1, e2⟩ := decomp_eq_zero G key
  have e3 : b * (1 - 4 * b ^ 2 * G) = 0 := by linear_combination (2 * a - 1) * e2 - 4 * b * e1
  have e4 : IsIdempotentElem (4 * b ^ 2 * G) := by
    unfold IsIdempotentElem
    linear_combination (-(4 * b * G)) * e3
  rcases hA _ e4 with h | h
  · exfalso
    rw [h] at e3
    have hb : b = 0 := by simpa using e3
    subst hb
    have ha : IsIdempotentElem a := by
      unfold IsIdempotentElem; linear_combination e1
    rcases hA a ha with rfl | rfl
    · exact h0 (by simp)
    · exact h1 (by simp)
  · exact ⟨b, h⟩

/-- If `4 b² G = 1` then `A[Y]/(Y² - G) ≃ₐ[A] A × A`, `Y ↦ (v, -v)` with `v = 2bG`. -/
lemma nonempty_algEquiv_prod {b : A} (hb : 4 * b ^ 2 * G = 1) : Nonempty (Ring G ≃ₐ[A] A × A) := by
  obtain ⟨v, w, z, hv2, hw2, hzv⟩ : ∃ v w z : A, v ^ 2 = G ∧ 2 * w = 1 ∧ z * v = 1 :=
    ⟨2 * b * G, 2 * b ^ 2 * G, 2 * b, by linear_combination G * hb, by linear_combination hb,
      by linear_combination hb⟩
  let φ : Ring G →ₐ[A] A × A := AdjoinRoot.liftAlgHom (poly G) (Algebra.ofId A (A × A)) (v, -v) (by
    refine Prod.ext ?_ ?_ <;> simp [poly, hv2, Algebra.algebraMap_eq_smul_one])
  have hφ : ∀ a c : A, φ (algebraMap A (Ring G) a + algebraMap A (Ring G) c *
      AdjoinRoot.root (poly G)) = (a + c * v, a - c * v) := by
    intro a c
    refine Prod.ext ?_ ?_ <;> simp [φ, Algebra.algebraMap_eq_smul_one]
    ring
  refine ⟨AlgEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, c, rfl⟩ := exists_decomp G x
    rw [hφ] at hx
    have h1 : a + c * v = 0 := congrArg Prod.fst hx
    have h2 : a - c * v = 0 := congrArg Prod.snd hx
    have ha : a = 0 := by linear_combination w * (h1 + h2)- a * hw2
    have hc : c = 0 := by
      have : 2 * (c * v) = 0 := by linear_combination h1 - h2
      linear_combination (w * z) * this - c * hzv - c * (z * v) * hw2
    subst ha; subst hc; simp
  · rintro ⟨p, q⟩
    refine ⟨algebraMap A (Ring G) ((p + q) * w) +
      algebraMap A (Ring G) ((p - q) * w * z) * AdjoinRoot.root (poly G), ?_⟩
    rw [hφ]
    ext
    · simp only
      linear_combination (p - q) * w * hzv + p * hw2
    · simp only
      linear_combination (-(p - q) * w) * hzv + q * hw2

end Alg

section Connected

variable {R : Type u} [CommRing R]

/-- `Spec R` is connected iff `PrimeSpectrum R` is connected. -/
lemma connectedSpace_spec_iff_primeSpectrum :
    ConnectedSpace (Spec (.of R)) ↔ ConnectedSpace (PrimeSpectrum R) :=
  Iff.rfl

/-- If `Spec R` is connected then `R` is nontrivial with only trivial idempotents. -/
lemma idempotent_trivial_of_connectedSpace [ConnectedSpace (Spec (.of R))] (e : R)
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have : ConnectedSpace (PrimeSpectrum R) := ‹ConnectedSpace (Spec (.of R))›
  rcases _root_.isClopen_iff.mp (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) with h | h
  · left
    have hb : PrimeSpectrum.basicOpen e = ⊥ := by
      apply TopologicalSpace.Opens.ext; simpa using h
    exact he.eq_zero_of_isNilpotent ((PrimeSpectrum.basicOpen_eq_bot_iff e).mp hb)
  · right
    have he' : IsIdempotentElem (1 - e) := he.one_sub
    have hb : PrimeSpectrum.basicOpen e = ⊤ := by
      apply TopologicalSpace.Opens.ext; simpa using h
    have : PrimeSpectrum.basicOpen (1 - e) = ⊥ := by
      have h0 : PrimeSpectrum.basicOpen (e * (1 - e)) = ⊥ := by
        rw [show e * (1 - e) = 0 by rw [mul_sub, mul_one, he.eq, sub_self]]
        exact PrimeSpectrum.basicOpen_zero
      rwa [PrimeSpectrum.basicOpen_mul, hb, top_inf_eq] at h0
    have := he'.eq_zero_of_isNilpotent ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp this)
    exact (sub_eq_zero.mp this).symm

/-- A nontrivial ring all of whose idempotents are trivial has connected spectrum. -/
lemma connectedSpace_of_idempotent_trivial [Nontrivial R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : ConnectedSpace (Spec (.of R)) := by
  have : ConnectedSpace (PrimeSpectrum R) := by
    haveI : Nonempty (PrimeSpectrum R) := inferInstance
    haveI : PreconnectedSpace (PrimeSpectrum R) := by
      rw [preconnectedSpace_iff_clopen]
      intro s hs
      obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
      rcases h e he with rfl | rfl
      · left; simp
      · right; simp
    exact { toNonempty := inferInstance }
  exact this

end Connected

section Scheme

variable {A : Type u} [CommRing A] {G : A}

/-- An `A`-algebra isomorphism `A[Y]/(Y²-G) ≃ A × A` splits the cover: the two projections give
open-immersion sections `i₁ i₂` of `π` with `Spec A[Y]/(Y²-G) ≅ Spec A ⊔ Spec A`. -/
theorem exists_sections_of_algEquiv_prod (e : Ring G ≃ₐ[A] A × A) :
    ∃ i₁ i₂ : Spec (.of A) ⟶ Spec (.of (Ring G)), IsOpenImmersion i₁ ∧ IsOpenImmersion i₂ ∧
      i₁ ≫ coverHom G = 𝟙 _ ∧ i₂ ≫ coverHom G = 𝟙 _ ∧ IsIso (Limits.coprod.desc i₁ i₂) := by
  let ε : CommRingCat.of (Ring G) ⟶ CommRingCat.of (A × A) := CommRingCat.ofHom e.toRingEquiv.toRingHom
  haveI : IsIso ε := (RingEquiv.toCommRingCatIso e.toRingEquiv).isIso_hom
  have hdesc : Limits.coprod.desc
      (Spec.map (CommRingCat.ofHom ((RingHom.fst A A).comp e.toRingEquiv.toRingHom)))
      (Spec.map (CommRingCat.ofHom ((RingHom.snd A A).comp e.toRingEquiv.toRingHom))) =
      coprodSpec A A ≫ Spec.map ε := by
    apply Limits.coprod.hom_ext
    · rw [Limits.coprod.inl_desc, ← Category.assoc, coprodSpec_inl, ← Spec.map_comp]; rfl
    · rw [Limits.coprod.inr_desc, ← Category.assoc, coprodSpec_inr, ← Spec.map_comp]; rfl
  have hl : Spec.map (CommRingCat.ofHom ((RingHom.fst A A).comp e.toRingEquiv.toRingHom)) =
      Limits.coprod.inl ≫ coprodSpec A A ≫ Spec.map ε := by
    rw [← hdesc, Limits.coprod.inl_desc]
  have hr : Spec.map (CommRingCat.ofHom ((RingHom.snd A A).comp e.toRingEquiv.toRingHom)) =
      Limits.coprod.inr ≫ coprodSpec A A ≫ Spec.map ε := by
    rw [← hdesc, Limits.coprod.inr_desc]
  refine ⟨Spec.map (CommRingCat.ofHom ((RingHom.fst A A).comp e.toRingEquiv.toRingHom)),
    Spec.map (CommRingCat.ofHom ((RingHom.snd A A).comp e.toRingEquiv.toRingHom)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl]; infer_instance
  · rw [hr]; infer_instance
  · rw [coverHom, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    have h := e.commutes a
    simpa [AdjoinRoot.algebraMap_eq] using congrArg Prod.fst h
  · rw [coverHom, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    have h := e.commutes a
    simpa [AdjoinRoot.algebraMap_eq] using congrArg Prod.snd h
  · rw [hdesc]; infer_instance

/-- **Algebra of the disconnected case**: if `A` is connected and `A[Y]/(Y²-G)` is not, then
the cover is split by two sections. -/
theorem exists_sections_of_not_connected_aux [ConnectedSpace (Spec (.of A))]
    (hc : ¬ ConnectedSpace (Spec (.of (Ring G)))) :
    ∃ i₁ i₂ : Spec (.of A) ⟶ Spec (.of (Ring G)), IsOpenImmersion i₁ ∧ IsOpenImmersion i₂ ∧
      i₁ ≫ coverHom G = 𝟙 _ ∧ i₂ ≫ coverHom G = 𝟙 _ ∧ IsIso (Limits.coprod.desc i₁ i₂) := by
  haveI : Nontrivial A := by
    have : ConnectedSpace (PrimeSpectrum A) := ‹ConnectedSpace (Spec (.of A))›
    exact PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have hA := idempotent_trivial_of_connectedSpace (R := A)
  obtain ⟨x, hx, h0, h1⟩ : ∃ x : Ring G, IsIdempotentElem x ∧ x ≠ 0 ∧ x ≠ 1 := by
    by_contra hno
    push Not at hno
    apply hc
    haveI : Nontrivial (Ring G) := by
      refine ⟨⟨0, 1, fun h => ?_⟩⟩
      have := decomp_eq_zero G (a := 1) (b := 0) (by simpa using h.symm)
      exact one_ne_zero this.1
    refine connectedSpace_of_idempotent_trivial fun e he => ?_
    by_cases h0 : e = 0
    · exact Or.inl h0
    · exact Or.inr (hno e he h0)
  obtain ⟨b, hb⟩ := four_mul_sq_mul_eq_one G hA hx h0 h1
  obtain ⟨e⟩ := nonempty_algEquiv_prod G hb
  exact exists_sections_of_algEquiv_prod e

end Scheme

end ChowlaDraft.QuadraticCover
