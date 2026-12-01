module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-!
# D1 node CPT: the coefficient rings `ℤ_[p]` and `𝓞_v` are profinite domains

Main results: `profDomain_padicInt` and `profDomain_Av` (the completion `Av v` of `ℤ[ω]` at a finite
place is compact, Hausdorff, totally disconnected), with the finiteness of its residue field. These are
the coefficient rings `A` to which the representation-counting argument (BMRS Lemmas 4.3, 4.5, 4.6)
is applied.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open IsDedekindDomain

/-- The completion `𝓞_v` of `ℤ[ω]` at a finite place `v`. -/
noncomputable abbrev Av (v : HeightOneSpectrum 𝓞) := HeightOneSpectrum.adicCompletionIntegers KK v

/-- An ultrametric metric space is totally disconnected (balls are clopen). -/
theorem totallyDisconnected_of_ultra (X : Type) [MetricSpace X] [IsUltrametricDist X] :
    TotallyDisconnectedSpace X := by
  refine ⟨fun s _ hs x hx y hy => ?_⟩
  by_contra hne
  have hd : 0 < dist x y := dist_pos.2 hne
  have hc := IsUltrametricDist.isClopen_ball x (dist x y)
  have := hs.subset_left_of_subset_union hc.isOpen hc.compl.isOpen disjoint_compl_right
    (by simp) ⟨x, hx, Metric.mem_ball_self hd⟩
  exact lt_irrefl _ (Metric.mem_ball.1 (this hy) |> fun h => by rwa [dist_comm] at h)

/-- `ℤ_[p]` is a profinite domain. -/
instance profDomain_padicInt (p : ℕ) [Fact p.Prime] : ProfDomain ℤ_[p] where
  topRing := inferInstance
  compact := inferInstance
  t2 := inferInstance
  totDisc := totallyDisconnected_of_ultra _
  domain := inferInstance
  charZero := inferInstance

/-- The canonical map `ℤ[ω] → 𝓞_v`. -/
noncomputable def toAv (v : HeightOneSpectrum 𝓞) : 𝓞 →+* Av v := algebraMap 𝓞 (Av v)

/-- The valuation of `toAv v a` in the completion equals the `v`-adic valuation of `a`. -/
theorem valuation_toAv (v : HeightOneSpectrum 𝓞) (a : 𝓞) :
    (Valued.v ((toAv v a : Av v) : HeightOneSpectrum.adicCompletion KK v)) =
      HeightOneSpectrum.valuation KK v (a : KK) := by
  rw [toAv, HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _

/-- `x ∈ 𝓞_v` iff its valuation is `< 1` is not a unit: elements of the maximal ideal. -/
theorem sub_mem_maximalIdeal {v : HeightOneSpectrum 𝓞} (z : Av v)
    (h : Valued.v (z : HeightOneSpectrum.adicCompletion KK v) < 1) :
    z ∈ IsLocalRing.maximalIdeal (Av v) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := (Valuation.Integers.isUnit_iff_valuation_eq_one
    (HeightOneSpectrum.adicCompletionIntegers.integers KK v)).1 hu
  exact absurd this (ne_of_lt h)

/-- Every element of `Av v` is congruent modulo the maximal ideal to the image of some `a ∈ 𝓞`. -/
theorem exists_toAv_sub_mem {v : HeightOneSpectrum 𝓞} (y : Av v) :
    ∃ a : 𝓞, toAv v a - y ∈ IsLocalRing.maximalIdeal (Av v) := by
  have hy : Valued.v (y : HeightOneSpectrum.adicCompletion KK v) ≤ 1 := y.2
  have hdense := HeightOneSpectrum.denseRange_algebraMap KK v
  obtain ⟨k, hk⟩ : ∃ k : KK, Valued.v ((k : HeightOneSpectrum.adicCompletion KK v) -
      (y : HeightOneSpectrum.adicCompletion KK v)) < 1 := by
    have hmem : {z : HeightOneSpectrum.adicCompletion KK v | Valued.v (z - y) < 1} ∈ nhds
        (y : HeightOneSpectrum.adicCompletion KK v) :=
      Valued.mem_nhds.2 ⟨1, fun z hz => by simpa using hz⟩
    obtain ⟨_, hz, k, rfl⟩ := mem_closure_iff_nhds.1 (hdense.closure_eq ▸ Set.mem_univ _) _ hmem
    exact ⟨k, hz⟩
  have hkc : Valued.v (k : HeightOneSpectrum.adicCompletion KK v) ≤ 1 := by
    have : (k : HeightOneSpectrum.adicCompletion KK v) =
        ((k : HeightOneSpectrum.adicCompletion KK v) - y) + y := by ring
    rw [this]
    exact Valuation.map_add_le _ hk.le hy
  rw [HeightOneSpectrum.adicCompletion.valued_coe] at hkc
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer v hkc 1
  refine ⟨a, sub_mem_maximalIdeal _ ?_⟩
  have h2 : Valued.v ((toAv v a : Av v) - y : HeightOneSpectrum.adicCompletion KK v) =
      Valued.v ((((toAv v a : Av v) : HeightOneSpectrum.adicCompletion KK v) - k) +
        (k - (y : HeightOneSpectrum.adicCompletion KK v))) := by congr 1; ring
  have h0 : (((toAv v a - y : Av v)) : HeightOneSpectrum.adicCompletion KK v) =
      ((toAv v a : Av v) : HeightOneSpectrum.adicCompletion KK v) - y := rfl
  rw [h0, h2]
  refine Valuation.map_add_lt _ ?_ hk
  have h3 : ((toAv v a : Av v) : HeightOneSpectrum.adicCompletion KK v) - k =
      ((algebraMap 𝓞 KK a - k : KK) : HeightOneSpectrum.adicCompletion KK v) := by
    have := congrArg (fun z : HeightOneSpectrum.adicCompletion KK v => z)
      (HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply 𝓞 KK v a)
    simp only [toAv] at *
    rw [this]
    exact (map_sub (algebraMap KK (HeightOneSpectrum.adicCompletion KK v)) _ _).symm
  rw [h3, HeightOneSpectrum.adicCompletion.valued_coe]
  simpa using ha

/-- The residue field of `Av v` is finite. -/
instance finite_residueField_Av (v : HeightOneSpectrum 𝓞) :
    Finite (IsLocalRing.ResidueField (Av v)) := by
  let f : 𝓞 →+* IsLocalRing.ResidueField (Av v) := (IsLocalRing.residue (Av v)).comp (toAv v)
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨a, ha⟩ := exists_toAv_sub_mem y
    refine ⟨a, ?_⟩
    have := (IsLocalRing.residue_eq_zero_iff _).2 ha
    simpa [f, sub_eq_zero] using this
  have hker : RingHom.ker f ≠ ⊥ := by
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro hbot
    apply hr0
    have : r ∈ RingHom.ker f := by
      rw [RingHom.mem_ker]
      have h1 : Valued.v ((toAv v r : Av v) : HeightOneSpectrum.adicCompletion KK v) < 1 := by
        rw [valuation_toAv]
        exact (HeightOneSpectrum.valuation_lt_one_iff_mem v r).2 hr
      exact (IsLocalRing.residue_eq_zero_iff _).2 (sub_mem_maximalIdeal _ h1)
    rwa [hbot] at this
  haveI := Ideal.finiteQuotientOfFreeOfNeBot (RingHom.ker f) hker
  exact Finite.of_surjective _ (RingHom.quotientKerEquivOfSurjective hsurj).surjective

/-- The completion `Av v` is a profinite domain. -/
instance profDomain_Av (v : HeightOneSpectrum 𝓞) : ProfDomain (Av v) where
  topRing := inferInstance
  compact := by
    have : CompleteSpace (Valued.integer (HeightOneSpectrum.adicCompletion KK v)) :=
      (Valued.isClosed_integer _).completeSpace_coe
    exact (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := HeightOneSpectrum.adicCompletion KK v)).2
      ⟨this, inferInstanceAs (IsDiscreteValuationRing (Av v)), inferInstanceAs (Finite (IsLocalRing.ResidueField (Av v)))⟩
  t2 := inferInstance
  totDisc := totallyDisconnected_of_ultra _
  domain := inferInstance
  charZero := by
    have : CharZero (HeightOneSpectrum.adicCompletion KK v) :=
      charZero_of_injective_algebraMap (R := KK) (RingHom.injective (algebraMap KK _))
    exact ⟨fun m n h => Nat.cast_injective (R := HeightOneSpectrum.adicCompletion KK v)
      (by simpa using congrArg Subtype.val h)⟩

/-- An element of `ℚ(√-3)` that is `v`-integral for every `v` lies in `ℤ[ω]`. -/
theorem mem_of_forall_integral (x : KK)
    (h : ∀ v : HeightOneSpectrum 𝓞, ∃ y : Av v, (y : HeightOneSpectrum.adicCompletion KK v) = x) :
    ∃ a : 𝓞, (a : KK) = x := by
  apply Exists.imp (fun a ha => ha)
  have := HeightOneSpectrum.mem_integers_of_valuation_le_one KK x (fun v => by
    obtain ⟨y, hy⟩ := h v
    have h1 : Valued.v (y : HeightOneSpectrum.adicCompletion KK v) ≤ 1 := y.2
    rw [hy, HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h1
    exact h1)
  obtain ⟨a, ha⟩ := this
  exact ⟨a, ha⟩

end AbsoluteProfiniteRigidity.Submission.D1
