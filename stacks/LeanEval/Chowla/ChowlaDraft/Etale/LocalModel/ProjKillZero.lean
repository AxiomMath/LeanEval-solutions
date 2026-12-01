module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.Limits.ProjGradedSurjection01N0
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Projectivisation

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The hyperplane `{X₀ = 0}` in `ℙ^{s+1}` as `Proj` of the graded surjection `X₀ ↦ 0`

`killZeroG : K[X₀,…,X_{s+1}] →+*ᵍ K[X₀,…,X_s]`, `X₀ ↦ 0`, `X_{j+1} ↦ X_j`, is a surjective graded
ring homomorphism, so `Proj.map killZeroG : ℙ^s ⟶ ℙ^{s+1}` is a closed immersion, with range
`{X₀ = 0}`.  Used by `exists_closedImmersion_complement` (`MonicEvenExcision.lean`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace ChowlaDraft
namespace KillZero

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [Field K] (s : ℕ)

/-- `X₀ ↦ 0`, `X_{j+1} ↦ X_j`. -/
noncomputable def hom : MvPolynomial (Fin (s + 2)) K →ₐ[K] MvPolynomial (Fin (s + 1)) K :=
  MvPolynomial.aeval (Fin.cons (α := fun _ => MvPolynomial (Fin (s + 1)) K) 0 MvPolynomial.X)

@[simp] lemma hom_X_zero : hom K s (X 0) = 0 := by simp [hom]

@[simp] lemma hom_X_succ (j : Fin (s + 1)) : hom K s (X j.succ) = X j := by simp [hom]

lemma hom_surjective : Function.Surjective (hom K s) := fun p =>
  ⟨rename Fin.succ p, by
    have : (hom K s).comp (rename (R := K) Fin.succ) = AlgHom.id K _ := by
      refine MvPolynomial.algHom_ext fun j => by simp
    simpa using congrArg (fun φ => φ p) this⟩

/-- `killZero` as a graded ring homomorphism. -/
noncomputable def gradedHom :
    Arrangement.gradedPieces K (s + 1) →+*ᵍ Arrangement.gradedPieces K s where
  toRingHom := (hom K s : MvPolynomial (Fin (s + 2)) K →+* _)
  map_mem := fun {i b} hb => by
    rw [Arrangement.gradedPieces, MvPolynomial.mem_homogeneousSubmodule] at hb ⊢
    have := hb.aeval (Fin.cons (α := fun _ => MvPolynomial (Fin (s + 1)) K) 0 MvPolynomial.X)
      (n := 1) fun j => by
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using isHomogeneous_zero (Fin (s + 1)) K 1
      · simpa using isHomogeneous_X K j
    simpa [hom] using this

lemma gradedHom_apply (p) : gradedHom K s p = hom K s p := rfl

lemma gradedHom_surjective : Function.Surjective (gradedHom K s) := hom_surjective K s

/-- `Proj` of the graded surjection: the closed immersion `ℙ^s ⟶ ℙ^{s+1}` onto `{X₀ = 0}`. -/
noncomputable def map : AlgebraicGeometry.Proj (Arrangement.gradedPieces K s) ⟶ AlgebraicGeometry.Proj (Arrangement.gradedPieces K (s + 1)) :=
  Proj.map (gradedHom K s) (Proj.irrelevant_le_map_of_surjective _ (gradedHom_surjective K s))

instance : IsClosedImmersion (map K s) :=
  Proj.isClosedImmersion_map_of_surjective' _ (gradedHom_surjective K s)


section Arrangement

open HomogeneousLocalization

variable {K s} {r : ℕ} (A : GenPosArrangement K (s + 1) r) (B : GenPosArrangement K s r)
  (hAB : ∀ i j, A.form i j.succ = B.form i j)

include hAB in
lemma hom_formPoly (i : Fin (r + 1)) : hom K s (A.formPoly i) = B.formPoly i := by
  unfold GenPosArrangement.formPoly
  rw [map_sum, Fin.sum_univ_succ]
  simp only [map_mul, algHom_C, hom_X_zero, hom_X_succ, mul_zero, zero_add, hAB]
  rfl

include hAB in
lemma hom_prodForm : hom K s A.prodForm = B.prodForm := by
  simp [GenPosArrangement.prodForm, map_prod, hom_formPoly A B hAB]

include hAB in
lemma gradedHom_prodForm : gradedHom K s A.prodForm = B.prodForm := hom_prodForm A B hAB

include hAB in
lemma hom_prodTail : hom K s A.prodTail = B.prodTail := by
  simp [GenPosArrangement.prodTail, map_prod, hom_formPoly A B hAB]

include hAB in
lemma preimage_opens : map K s ⁻¹ᵁ A.opens = B.opens := by
  change Proj.basicOpen _ (gradedHom K s (∏ i ∈ Finset.univ, A.formPoly i)) =
    Proj.basicOpen _ (∏ i ∈ Finset.univ, B.formPoly i)
  congr 1
  exact (map_prod (hom K s) _ _).trans (Finset.prod_congr rfl fun i _ => hom_formPoly A B hAB i)

/-- The closed immersion `B.U ⟶ A.U`. -/
noncomputable def iZ : B.U ⟶ A.U :=
  (Scheme.isoOfEq _ (preimage_opens A B hAB).symm).hom ≫ (map K s ∣_ A.opens)

instance : IsClosedImmersion (iZ A B hAB) := by
  unfold iZ
  infer_instance

lemma iZ_ι : iZ A B hAB ≫ A.ι = B.ι ≫ map K s := by
  simp [iZ]

end Arrangement

section Away

open HomogeneousLocalization

variable {K s}

/-- Transport along `hom f = f'`: `Away f →+* Away f'`. -/
noncomputable def awayMapTo {f : MvPolynomial (Fin (s + 2)) K} {f' : MvPolynomial (Fin (s + 1)) K} (h : gradedHom K s f = f') :
    Away (Arrangement.gradedPieces K (s + 1)) f →+* Away (Arrangement.gradedPieces K s) f' := by
  subst h; exact Away.map (gradedHom K s) f

lemma awayMapTo_mk {f : MvPolynomial (Fin (s + 2)) K} {f' : MvPolynomial (Fin (s + 1)) K} (h : gradedHom K s f = f') {d : ℕ}
    (hf : f ∈ Arrangement.gradedPieces K (s + 1) d) (hf' : f' ∈ Arrangement.gradedPieces K s d)
    (k : ℕ) (a : MvPolynomial (Fin (s + 2)) K) (ha : a ∈ Arrangement.gradedPieces K (s + 1) (k • d)) :
    awayMapTo h (Away.mk _ hf k a ha) =
      Away.mk _ hf' k (gradedHom K s a) ((gradedHom K s).map_mem ha) := by
  subst h
  exact Away.map_mk (gradedHom K s) f hf k a ha

lemma awayι_comp_map {f : MvPolynomial (Fin (s + 2)) K} {f' : MvPolynomial (Fin (s + 1)) K} (h : gradedHom K s f = f') {d : ℕ}
    (hf : f ∈ Arrangement.gradedPieces K (s + 1) d) (hf' : f' ∈ Arrangement.gradedPieces K s d)
    (hd : 0 < d) :
    Proj.awayι (Arrangement.gradedPieces K s) f' hf' hd ≫ map K s =
      Spec.map (CommRingCat.ofHom (awayMapTo h)) ≫
        Proj.awayι (Arrangement.gradedPieces K (s + 1)) f hf hd := by
  subst h
  exact Proj.awayι_comp_map _ _ hd f hf

end Away

lemma map_comp_toSpec : map K s ≫ Arrangement.ProjSpace.toSpec K (s + 1) =
    Arrangement.ProjSpace.toSpec K s := by
  refine (Proj.mapAffineOpenCover (gradedHom K s)
    (Proj.irrelevant_le_map_of_surjective _ (gradedHom_surjective K s))).openCover.hom_ext _ _
    fun j => ?_
  obtain ⟨⟨i, hi⟩, ⟨a, ha⟩⟩ := j
  have ha' : a ∈ Arrangement.gradedPieces K (s + 1) i := ha
  have h1 := Proj.awayι_comp_map (gradedHom K s)
    (Proj.irrelevant_le_map_of_surjective _ (gradedHom_surjective K s)) hi a ha'
  change Proj.awayι _ (gradedHom K s a) _ hi ≫ map K s ≫ _ = Proj.awayι _ _ _ hi ≫ _
  rw [← Category.assoc, map, h1]
  unfold Arrangement.ProjSpace.toSpec
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc]
  erw [Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  ext
  show Localization.mk _ _ = Localization.mk _ _
  have : (hom K s) ((algebraMap K ↥(Arrangement.gradedPieces K (s + 1) 0)) c).1 =
      ((algebraMap K ↥(Arrangement.gradedPieces K s 0)) c).1 := by
    simp [MvPolynomial.algebraMap_eq]
  congr 1
  all_goals first | exact this | exact Subtype.ext (by simp)

lemma sub_rename_hom_mem (a : MvPolynomial (Fin (s + 2)) K) :
    a - rename Fin.succ (hom K s a) ∈ Ideal.span {(X 0 : MvPolynomial (Fin (s + 2)) K)} := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have := Ideal.add_mem _ hp hq
    convert this using 1
    simp only [map_add]
    ring
  | mul_X p n hp =>
    have hX : (X n : MvPolynomial (Fin (s + 2)) K) - rename Fin.succ (hom K s (X n)) ∈
        Ideal.span {(X 0 : MvPolynomial (Fin (s + 2)) K)} := by
      refine Fin.cases ?_ (fun j => ?_) n
      · simpa using Ideal.subset_span rfl
      · simp
    have := Ideal.add_mem _ (Ideal.mul_mem_right (X n) _ hp)
      (Ideal.mul_mem_left _ (rename Fin.succ (hom K s p)) hX)
    convert this using 1
    simp only [map_mul]
    ring

lemma mem_span_of_hom_eq_zero {a : MvPolynomial (Fin (s + 2)) K} (h : hom K s a = 0) :
    a ∈ Ideal.span {(X 0 : MvPolynomial (Fin (s + 2)) K)} := by
  simpa [h] using sub_rename_hom_mem K s a

/-- The points of `Proj K[X₀..X_{s+1}]` in the image of `map` are those whose prime contains
`X₀`. -/
theorem mem_range_map_iff (x : AlgebraicGeometry.Proj (Arrangement.gradedPieces K (s + 1))) :
    x ∈ Set.range (map K s) ↔
      (X 0 : MvPolynomial (Fin (s + 2)) K) ∈ x.asHomogeneousIdeal.toIdeal := by
  constructor
  · rintro ⟨z, rfl⟩
    change gradedHom K s (X 0) ∈ z.asHomogeneousIdeal
    rw [gradedHom_apply, hom_X_zero]
    exact zero_mem _
  · intro hX
    set q := gradedHom K s
    have hsurj : Function.Surjective q := gradedHom_surjective K s
    have hkery : RingHom.ker q.toRingHom ≤
        x.asHomogeneousIdeal.toIdeal := by
      intro a ha
      have := mem_span_of_hom_eq_zero K s (a := a) ha
      exact (Ideal.span_singleton_le_iff_mem _).2 hX this
    have hcomap : (x.asHomogeneousIdeal.toIdeal.map q.toRingHom).comap
        q.toRingHom = x.asHomogeneousIdeal.toIdeal := by
      refine (Ideal.comap_map_of_surjective q.toRingHom hsurj _).trans ?_
      rw [← RingHom.ker_eq_comap_bot]
      exact sup_eq_left.2 hkery
    have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have hprime : (x.asHomogeneousIdeal.toIdeal.map
        q.toRingHom).IsPrime :=
      Ideal.map_isPrime_of_surjective hsurj hkery
    have hirr : (HomogeneousIdeal.irrelevant (Arrangement.gradedPieces K (s + 1))).toIdeal ≤
        ((HomogeneousIdeal.irrelevant (Arrangement.gradedPieces K s)).toIdeal).comap
          q.toRingHom :=
      (HomogeneousIdeal.toIdeal_irrelevant_le _).2 fun i hi y hy =>
        HomogeneousIdeal.mem_irrelevant_of_mem _ hi (GradedRingHom.map_mem q hy)
    let z : ProjectiveSpectrum (Arrangement.gradedPieces K s) :=
      { asHomogeneousIdeal := x.asHomogeneousIdeal.map q
        isPrime := hprime
        not_irrelevant_le := fun hle => x.not_irrelevant_le fun a ha => by
          have h : a ∈ (x.asHomogeneousIdeal.toIdeal.map
              q.toRingHom).comap
              q.toRingHom := Ideal.comap_mono hle (hirr ha)
          rwa [hcomap] at h }
    exact ⟨z, ProjectiveSpectrum.ext (HomogeneousIdeal.ext hcomap)⟩

section Unit

open HomogeneousLocalization

variable {K s} {r : ℕ} (A : GenPosArrangement K (s + 1) r) (B : GenPosArrangement K s r)
  (hAB : ∀ i j, A.form i j.succ = B.form i j)

include hAB in
lemma iZ_comp_isoSpecAway : iZ A B hAB ≫ A.isoSpecAway.hom =
    B.isoSpecAway.hom ≫ Spec.map (CommRingCat.ofHom (awayMapTo (gradedHom_prodForm A B hAB))) := by
  have h1 := awayι_comp_map (gradedHom_prodForm A B hAB) A.prodForm_mem B.prodForm_mem (Nat.succ_pos r)
  have h2 : A.isoSpecAway.inv ≫ A.ι = Proj.awayι (Arrangement.gradedPieces K (s + 1))
      A.prodForm A.prodForm_mem (Nat.succ_pos r) := rfl
  have h3 : B.isoSpecAway.inv ≫ B.ι = Proj.awayι (Arrangement.gradedPieces K s)
      B.prodForm B.prodForm_mem (Nat.succ_pos r) := rfl
  rw [← h2, ← h3, Category.assoc, ← iZ_ι A B hAB, ← Category.assoc, ← Category.assoc,
    cancel_mono] at h1
  calc iZ A B hAB ≫ A.isoSpecAway.hom
      = B.isoSpecAway.hom ≫ (B.isoSpecAway.inv ≫ iZ A B hAB) ≫ A.isoSpecAway.hom := by simp
    _ = _ := by rw [h1]; simp

include hAB in
lemma iZ_appTop_awayToGamma (a : Away (Arrangement.gradedPieces K (s + 1)) A.prodForm) :
    (iZ A B hAB).appTop (A.awayToGamma a) =
      B.awayToGamma (awayMapTo (gradedHom_prodForm A B hAB) a) := by
  have hc := congrArg (fun g => g.appTop.hom
    ((Scheme.ΓSpecIso (.of (Away (Arrangement.gradedPieces K (s + 1)) A.prodForm))).inv a))
    (iZ_comp_isoSpecAway A B hAB)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at hc
  have hn := congrArg (fun g => g.hom a)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (awayMapTo (gradedHom_prodForm A B hAB))))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hn
  exact hc.trans (congrArg _ hn.symm)

include hAB in
lemma awayMapTo_gHL : awayMapTo (gradedHom_prodForm A B hAB) A.gHL = B.gHL := by
  unfold GenPosArrangement.gHL
  rw [awayMapTo_mk _ A.prodForm_mem B.prodForm_mem]
  rw [HomogeneousLocalization.ext_iff_val]
  simp only [Away.val_mk]
  congr 2
  rw [gradedHom_apply, map_pow, hom_prodTail A B hAB]

include hAB in
/-- `iZ^#(g_A) = g_B`. -/
theorem iZ_appTop_gUnit :
    (iZ A B hAB).appTop (A.gUnit : Γ(A.U, ⊤)) = (B.gUnit : Γ(B.U, ⊤)) := by
  change (iZ A B hAB).appTop (A.awayToGamma A.gHL) = B.awayToGamma B.gHL
  rw [iZ_appTop_awayToGamma A B hAB, awayMapTo_gHL A B hAB]

end Unit

end KillZero
end ChowlaDraft
