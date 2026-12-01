module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DepthGenDefs
public import StacksFrontier.RingTheory.Depth.Criteria
public import StacksFrontier.RingTheory.Sequence.Regular.Basic
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizationCoherentFormal.FinitenessDepthCriterionDualizing
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.DepthDimension.RegularSequences

set_option maxSynthPendingDepth 3

/-!
# Helpers for leaf R and the depth jump
-/

@[expose] public noncomputable section
namespace KLOS.Bertini.SmoothCI.S2.DepthGenR

open Stacks.Algebraization

open RingTheory.Sequence

/-- Depth drops by exactly the length of a weakly regular list with entries in `I`. -/
theorem depth_quot_ofList_add_length {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (rs : List R) : ∀ (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M],
    (∀ r ∈ rs, r ∈ I) → IsWeaklyRegular M rs →
    Module.depth R I (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) + rs.length =
      Module.depth R I M := by
  induction rs with
  | nil =>
    intro M _ _ _ _ _
    simp only [List.length_nil, Nat.cast_zero, add_zero]
    exact Module.depth_eq_depth_of_linearEquiv I (Submodule.quotEquivOfEqBot _ (by simp))
  | cons x rs ih =>
    intro M _ _ _ hmem hreg
    obtain ⟨hx, hrs⟩ := (isWeaklyRegular_cons_iff M x rs).mp hreg
    have h1 := (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append I M).1 x
      (hmem x (by simp)) hx
    have h2 := ih (QuotSMulTop x M) (fun r hr => hmem r (by simp [hr])) hrs
    rw [← h1, ← h2, Module.depth_eq_depth_of_linearEquiv I
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs)]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

def locEquiv (A : Type*) [CommRing A] (P : Ideal A) [P.IsPrime] :
    LocalizedModule P.primeCompl A ≃ₗ[Localization.AtPrime P] Localization.AtPrime P :=
  (IsLocalizedModule.linearEquiv P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl A)
    (Algebra.linearMap A (Localization.AtPrime P))).extendScalarsOfIsLocalization P.primeCompl _

theorem depthAt_eq_localized (A : Type*) [CommRing A] (P : Ideal A) [P.IsPrime] :
    depthAt A P = ((Module.depth (Localization.AtPrime P)
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (LocalizedModule P.primeCompl A) : ℕ∞) :
      WithBot ℕ∞) := by
  unfold depthAt
  rw [Module.depth_eq_depth_of_linearEquiv _ (locEquiv A P)]


/-- Localising the quotient ring `T ⧸ ofList xs` at `Q` is the quotient of `N_Q` by `xs`. -/
def quotLocEquiv {T : Type*} [CommRing T] (Q : Ideal T) [Q.IsPrime] (xs : List T) :
    LocalizedModule Q.primeCompl (T ⧸ Ideal.ofList xs) ≃ₗ[Localization.AtPrime Q]
      (LocalizedModule Q.primeCompl T ⧸
        (Ideal.ofList (xs.map (algebraMap T (Localization.AtPrime Q))) •
          (⊤ : Submodule (Localization.AtPrime Q) (LocalizedModule Q.primeCompl T)))) := by
  let e := (nonempty_localizedModule_quotient_ofList_equiv (M := T) xs Q.primeCompl).some
  have E0 : (T ⧸ (Ideal.ofList xs • ⊤ : Submodule T T)) ≃ₗ[T] (T ⧸ Ideal.ofList xs) :=
    Submodule.quotEquivOfEq _ _ (by simp)
  have e1 := IsLocalizedModule.mapEquiv Q.primeCompl
    (LocalizedModule.mkLinearMap Q.primeCompl (T ⧸ (Ideal.ofList xs • ⊤ : Submodule T T)))
    (LocalizedModule.mkLinearMap Q.primeCompl (T ⧸ Ideal.ofList xs)) (Localization.AtPrime Q) E0
  exact e1.symm.trans (e.extendScalarsOfIsLocalization Q.primeCompl _)




theorem depth_quotLoc {T : Type*} [CommRing T] (J Q : Ideal T) [Q.IsPrime]
    (hQ : J ≤ Q) [(Q.map (Ideal.Quotient.mk J)).IsPrime] :
    Module.depth (Localization.AtPrime Q) (IsLocalRing.maximalIdeal (Localization.AtPrime Q))
        (LocalizedModule Q.primeCompl (T ⧸ J)) =
      Module.depth (Localization.AtPrime (Q.map (Ideal.Quotient.mk J)))
        (IsLocalRing.maximalIdeal (Localization.AtPrime (Q.map (Ideal.Quotient.mk J))))
        (LocalizedModule (Q.map (Ideal.Quotient.mk J)).primeCompl (T ⧸ J)) := by
  have hP : (Q.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk _) = Q := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    simp [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, hQ]
  have key := depth_localizedModule_comap_quotientMk J
    (ModuleCat.of (T ⧸ J) (T ⧸ J)) (Q.map (Ideal.Quotient.mk J)) Q hP
  let E0 : ((ModuleCat.restrictScalars (Ideal.Quotient.mk J)).obj
      (ModuleCat.of (T ⧸ J) (T ⧸ J)) : Type _) ≃ₗ[T] (T ⧸ J) :=
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have e1 := IsLocalizedModule.mapEquiv Q.primeCompl
    (LocalizedModule.mkLinearMap Q.primeCompl ((ModuleCat.restrictScalars (Ideal.Quotient.mk J)).obj
      (ModuleCat.of (T ⧸ J) (T ⧸ J))))
    (LocalizedModule.mkLinearMap Q.primeCompl (T ⧸ J)) (Localization.AtPrime Q) E0
  rw [← Module.depth_eq_depth_of_linearEquiv _ e1]
  exact key



theorem depthAt_eq_length_add {T : Type*} [CommRing T] [IsNoetherianRing T] (Q : Ideal T)
    [Q.IsPrime] (xs : List T) (hmem : ∀ x ∈ xs, x ∈ Q)
    (hreg : IsWeaklyRegular (LocalizedModule Q.primeCompl T)
      (xs.map (algebraMap T (Localization.AtPrime Q)))) :
    depthAt T Q = (xs.length : WithBot ℕ∞) +
      depthQuot (Ideal.ofList xs) Q (Ideal.span_le.2 hmem) := by
  haveI : Module.Finite (Localization.AtPrime Q) (LocalizedModule Q.primeCompl T) :=
    Module.Finite.equiv (locEquiv T Q).symm
  have hA := depth_quot_ofList_add_length (IsLocalRing.maximalIdeal (Localization.AtPrime Q))
    (xs.map (algebraMap T (Localization.AtPrime Q))) (LocalizedModule Q.primeCompl T)
    (fun r hr => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q x).2 (hmem x hx)) hreg
  have hQ : Ideal.ofList xs ≤ Q := Ideal.span_le.2 hmem
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime hQ
  have h2 := depth_quotLoc (Ideal.ofList xs) Q hQ
  rw [depthAt_eq_localized, depthQuot, depthAt_eq_localized, ← h2,
    Module.depth_eq_depth_of_linearEquiv _ (quotLocEquiv Q xs)]
  rw [← hA]
  simp only [List.length_map]
  norm_cast
  rw [add_comm]



theorem list_common_denominator {R : Type*} [CommRing R] (S : Submonoid R)
    (ys : List (Localization S)) :
    ∃ s : S, ∃ xs : List R,
      xs.length = ys.length ∧
      xs.map (algebraMap R (Localization S)) =
        ys.map ((algebraMap R (Localization S) s.val) * ·) := by
  induction ys with
  | nil => exact ⟨1, [], rfl, rfl⟩
  | cons y ys ih =>
    obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq S y
    obtain ⟨s, xs, hlen, hxs⟩ := ih
    refine ⟨t * s, (a * s.val) :: xs.map (t.val * ·), by simp [hlen], ?_⟩
    simp only [List.map_cons, List.map_map, Function.comp_def, map_mul,
      Submonoid.coe_mul, List.cons.injEq]
    have hhead : (algebraMap R (Localization S)) a *
        (algebraMap R (Localization S)) s.val =
        ((algebraMap R (Localization S)) t.val *
          (algebraMap R (Localization S)) s.val) *
          IsLocalization.mk' (Localization S) a t := by
      rw [← (IsLocalization.mk'_spec' (Localization S) a t)]
      ring
    refine ⟨hhead, ?_⟩
    simpa only [List.map_map, Function.comp_def, mul_assoc, mul_left_comm, mul_comm]
      using congrArg (List.map ((algebraMap R (Localization S)) t.val * ·)) hxs

/-- If the depth of `Mₚ` at the maximal ideal equals `e`, then `e` elements of `p` form a regular
sequence on `Mₚ` after mapping them into the localization. (Copy of a private lemma of
`StacksDraft.AlgebraicGeometry.LocalCohomology.DepthDimension.DepthSpecialization`.) -/
theorem exists_regular_sequence_at_prime
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (p : Ideal R) [p.IsPrime] (e : ℕ)
    (he : Module.depth (Localization.AtPrime p)
      (IsLocalRing.maximalIdeal (Localization.AtPrime p))
      (LocalizedModule p.primeCompl M) = (e : ℕ∞)) :
    ∃ xs : List R, xs.length = e ∧ (∀ x ∈ xs, x ∈ p) ∧
      RingTheory.Sequence.IsRegular (LocalizedModule p.primeCompl M)
        (xs.map (algebraMap R (Localization.AtPrime p))) := by
  let S := Localization.AtPrime p
  let N := LocalizedModule p.primeCompl M
  have hnon : IsLocalRing.maximalIdeal S • (⊤ : Submodule S N) ≠ ⊤ := by
    intro h
    have htop : Module.depth S (IsLocalRing.maximalIdeal S) N = ⊤ := by
      simp [Module.depth, h]
    exact ENat.natCast_ne_top e (he.symm.trans htop)
  have hbot : (⊤ : Submodule S N) ≠ ⊥ := fun h => hnon (by simp [h])
  have hnil : RingTheory.Sequence.IsRegular N ([] : List S) := by
    refine ⟨RingTheory.Sequence.IsWeaklyRegular.nil S N, ?_⟩
    simpa using hbot
  obtain ⟨ys, hymem, hyreg, hylen⟩ :=
    (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
      (IsLocalRing.maximalIdeal S) N).2 hnon [] (by simp) hnil
  obtain ⟨t, xs, hlen, hxs⟩ := list_common_denominator p.primeCompl ys
  refine ⟨xs, ?_, ?_, ?_⟩
  · have hylen' : (ys.length : ℕ∞) = (e : ℕ∞) := by
      simpa only [List.nil_append] using hylen.trans he
    exact hlen.trans (by exact_mod_cast hylen')
  · intro x hx
    have hxmap : (algebraMap R S) x ∈
        ys.map ((algebraMap R S) t.val * ·) := by
      rw [← hxs]
      exact List.mem_map_of_mem hx
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hxmap
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S p x).mp
      (hxy ▸ Ideal.mul_mem_left _ _ (hymem y (by simpa using hy)))
  · rw [hxs]
    exact Module.isRegular_map_mul_unit (by simpa using hyreg)
      (IsLocalization.map_units S t)



theorem depthQuot_congr {T : Type*} [CommRing T] {J J' : Ideal T} (Q : Ideal T) [Q.IsPrime]
    (h : J = J') (h1 : J ≤ Q) (h2 : J' ≤ Q) : depthQuot J Q h1 = depthQuot J' Q h2 := by
  subst h; rfl

theorem exists_regular_sequence_generization_aux {T : Type*} [CommRing T] [IsNoetherianRing T]
    (ζ : Ideal T) [ζ.IsPrime] :
    ∃ (n : ℕ) (a : Fin n → T) (ha : ∀ i, a i ∈ ζ), depthAt T ζ = n ∧
      ∃ g : T, g ∉ ζ ∧ ∀ (Q : Ideal T) [Q.IsPrime] (hζ : ζ ≤ Q), g ∉ Q →
        depthAt T Q = n + depthQuot (Ideal.span (Set.range a)) Q
          (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hζ (ha i))) := by
  haveI : Module.Finite (Localization.AtPrime ζ) (LocalizedModule ζ.primeCompl T) :=
    Module.Finite.equiv (locEquiv T ζ).symm
  haveI : Nontrivial (LocalizedModule ζ.primeCompl T) := (locEquiv T ζ).toEquiv.nontrivial
  have hI : IsLocalRing.maximalIdeal (Localization.AtPrime ζ) •
      (⊤ : Submodule (Localization.AtPrime ζ) (LocalizedModule ζ.primeCompl T)) ≠ ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (IsLocalRing.maximalIdeal_le_jacobson _)).symm
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp
    (Module.depth_lt_top (Localization.AtPrime ζ) _ (LocalizedModule ζ.primeCompl T) hI).ne
  replace hd := hd.symm
  obtain ⟨xs, hlen, hmem, hreg⟩ := exists_regular_sequence_at_prime (M := T) ζ d hd
  obtain ⟨g, hgmem, hker, -⟩ := L_choose_g ζ xs hreg
  have hspan : Ideal.span (Set.range (fun i : Fin d => xs.get (Fin.cast hlen.symm i))) =
      Ideal.ofList xs := by
    unfold Ideal.ofList
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, rfl⟩; exact List.get_mem _ _
    · intro hx
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
      exact ⟨Fin.cast hlen i, by simp⟩
  refine ⟨d, fun i => xs.get (Fin.cast hlen.symm i), fun i => hmem _ (List.get_mem _ _), ?_,
    g, hgmem, ?_⟩
  · rw [depthAt_eq_localized, hd]; norm_cast
  · intro Q _ hζ hgQ
    have hregQ := Module.regular_sequence_at_specialization ⟨ζ, inferInstance⟩ ⟨Q, inferInstance⟩
      hζ xs hreg g hgQ hker
    have hmemQ : ∀ x ∈ xs, x ∈ Q := fun x hx => hζ (hmem x hx)
    rw [depthQuot_congr Q hspan _ (Ideal.span_le.2 hmemQ)]
    rw [depthAt_eq_length_add Q xs hmemQ hregQ.toIsWeaklyRegular, hlen]



theorem ringKrullDim_locQuot_map {T : Type*} [CommRing T] (J ζ Q : Ideal T) [ζ.IsPrime]
    [Q.IsPrime] (hJ : J ≤ ζ) (hζ : ζ ≤ Q) [(ζ.map (Ideal.Quotient.mk J)).IsPrime]
    [(Q.map (Ideal.Quotient.mk J)).IsPrime]
    (h : ζ.map (Ideal.Quotient.mk J) ≤ Q.map (Ideal.Quotient.mk J)) :
    ringKrullDim (locQuot (ζ.map (Ideal.Quotient.mk J)) (Q.map (Ideal.Quotient.mk J)) h) =
      ringKrullDim (locQuot ζ Q hζ) := by
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime h
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime hζ
  let φ : ((T ⧸ J) ⧸ ζ.map (Ideal.Quotient.mk J)) ≃+* (T ⧸ ζ) :=
    DoubleQuot.quotQuotEquivQuotOfLE hJ
  have hφ : ∀ t : T, φ (Ideal.Quotient.mk _ (Ideal.Quotient.mk J t)) = Ideal.Quotient.mk ζ t :=
    fun t => rfl
  have hmem : ∀ x : (T ⧸ J) ⧸ ζ.map (Ideal.Quotient.mk J),
      x ∈ (Q.map (Ideal.Quotient.mk J)).map (Ideal.Quotient.mk (ζ.map (Ideal.Quotient.mk J))) ↔
        φ x ∈ Q.map (Ideal.Quotient.mk ζ) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hφ, Ideal.mem_quotient_iff_mem h, Ideal.mem_quotient_iff_mem (hJ.trans hζ),
      Ideal.mem_quotient_iff_mem hζ]
  have hmap : Submonoid.map φ
      (Q.map (Ideal.Quotient.mk J) |>.map
        (Ideal.Quotient.mk (ζ.map (Ideal.Quotient.mk J)))).primeCompl
        = (Q.map (Ideal.Quotient.mk ζ)).primeCompl := by
    ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [Submonoid.mem_map]
    constructor
    · rintro ⟨z, hz, hzy⟩ hy
      exact hz ((hmem z).2 (by rwa [hzy]))
    · exact fun hy => ⟨x, fun hx => hy ((hmem x).1 hx), rfl⟩
  exact ringKrullDim_eq_of_ringEquiv (IsLocalization.ringEquivOfRingEquiv _ _ φ hmap)

end KLOS.Bertini.SmoothCI.S2.DepthGenR

end
