module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.ClassBound
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.ClassBoundSmallAux
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.ClassBoundSmallBridge
public import CFSG.Adapters.LieModelSimple
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBSymplecticTwoGeneration
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilySpAut

/-!
# Forms families: `ClassBoundT` in small rank

`BLUEPRINT-MSForms.md` §5.  For `n ≤ 4` the bounded-dimension engine `MS.LieC.classBoundT_of_linearModel`
(the Nikolov–Segal development; cf. Nikolov–Segal, Ann. Math. 165 (2007), arXiv 1102.3037) applies to the
conjugation representation of `S = StatedProj Ŝ` on `M_ι(K)` (`cbsModel`, `|ι| ≤ 9`), once the
automorphisms of `S` are semilinear up to index `6` (`AutSemilinearIdx`), and the minimal index `m`
satisfies `|K| ≤ m^200` (`cbs_minIndex`, based on Landazuri–Seitz-type minimal degree bounds, plus the
bridge `cbsBridge_*` to `ValidLieTypeIndex`).
The two exceptional automorphism statements (`PSp_4(2^f)` graph automorphism, `PΩ⁺_8` triality) are
`statedSp_two_autSemilinearIdx` and `statedOmegaPlus_four_autSemilinearIdx`; both are fully proved here
from the corpus automorphism classification (this file contains no `sorry`).  The main result is
`classBoundT_stated_small`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open CFSG.Open TauCeti NikolovSegal.KeyThm.T1.ClassNum

universe u

/-- **Automorphisms of `PSp_4(K)`**: all odd `q` (corpus `SpTwoAut.automorphism_generation_two`) are
semilinear conjugations; for `q` even there is in addition the exceptional graph automorphism, of
which the semilinear automorphisms form a subgroup of index `2`. -/
theorem statedSp_two_autSemilinearIdx (K : Type) [Field K] [Finite K] :
    AutSemilinearIdx (StatedSp 2 K) := by
  obtain ⟨-, -, -, hidx⟩ :=
    CFSG.ComponentClassification.CatalogueBSymplecticTwo.kernel_generation (K := K)
  refine ⟨CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.spSemilinearAutGroup 2 K,
    hidx.trans (by norm_num), fun α hα => ?_⟩
  obtain ⟨A, σ, rfl⟩ :=
    CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.mem_spSemilinearAutGroup_iff.mp hα
  exact statedSp_semilinear_of_conjAut_mul_fieldAut 2 K A σ

open CFSG.ComponentClassification.CatalogueBOrthogonalPointPlusFamilyOrbit
  CFSG.ComponentClassification.CatalogueBOrthogonalPointData
  CFSG.ComponentClassification.CatalogueBOrthogonalPointReindexCovariance
  CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
  CFSG.ComponentClassification.CatalogueBOrthogonalPointAction
  CFSG.ComponentClassification.CatalogueBStabilizerFamily
  CFSG.ComponentClassification.CatalogueBOrthogonalSmallFamilyOrbit
  CFSG.ComponentClassification.CatalogueBOrthogonalPointPlusBorel
  CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
  CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.Spin in
open scoped Pointwise in
/-- **Automorphisms of `PΩ⁺_8(K)`**: the automorphisms induced by semilinear conjugations of the
natural module form a subgroup of index `≤ 6` (triality: `Out = S_3 ⋉ Gal`; the Nikolov–Segal development's
`AutForm/D4.lean` `af_D4_std_form`). -/
theorem statedOmegaPlus_four_autSemilinearIdx (K : Type) [Field K] [Finite K] :
    AutSemilinearIdx (StatedOmega (StatedQuadPlus 4 K)) := by
  classical
  refine ⟨MulAction.stabilizer (MulAut (StatedProj (StatedOmega (StatedQuadPlus 4 K))))
    (statedPointFamily (coe_quadPlus 4 K)), ?_, fun α hα => ?_⟩
  · rw [MulAction.index_stabilizer]
    have hsub := stated_pointFamily_orbit_subset (K := K) (n := 4) rfl
    have hfin := Set.toFinite ({statedPointFamily (coe_quadPlus 4 K),
        conjugacyFamily (statedProjectiveSubspaceStabilizer (StatedQuadPlus 4 K) (flag 4 K 4)),
        conjugacyFamily (statedProjectiveSubspaceStabilizer (StatedQuadPlus 4 K)
          (Xstar 4 K (by norm_num)))} : Set _)
    refine (Nat.card_mono hfin hsub).trans ?_
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_insert_le _ _).trans ?_
    have := Set.ncard_insert_le (conjugacyFamily (statedProjectiveSubspaceStabilizer
      (StatedQuadPlus 4 K) (flag 4 K 4))) {conjugacyFamily (statedProjectiveSubspaceStabilizer
      (StatedQuadPlus 4 K) (Xstar 4 K (by norm_num)))}
    rw [Set.ncard_singleton] at this
    omega
  · have hα' : α • statedPointFamily (coe_quadPlus 4 K) = statedPointFamily (coe_quadPlus 4 K) :=
      hα
    obtain ⟨f, hp, hf, hK⟩ := NikolovSegal.Quasisimple.LargeField.AutForm.af_exists_prime_pow K
    have hT : StatedClassicalModel (StatedProj (StatedOmega (StatedQuadPlus 4 K))) .POmegaPlus 4
        (ringChar K) f :=
      ⟨⟨hp, hf, by omega⟩, K, inferInstance, inferInstance, hK, ⟨MulEquiv.refl _⟩⟩
    have hmem : MulAut.congr (plusCoordinateEquiv 4 K) α ∈
        matrixProjectiveImage (coordinateQuadPlus 4 K) := by
      rw [← coordinate_plus_family_eq_matrixImage hT _ hK (MulEquiv.refl _),
        mem_projectivePointFamilyAut_iff]
      have key := familyTransport_automorphism (plusCoordinateEquiv 4 K)
        (statedPointFamily (coe_quadPlus 4 K)) α
      rw [hα', plusCoordinate_pointFamily] at key
      exact key.symm
    exact semilinear_of_mem_image (plusIndexEquiv 4) (quadPlus 4 K) (coe_quadPlus 4 K) α hmem

/-- The engine statement (`MS.LieC.classBoundT_of_linearModel`). -/
def CbsEngine (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N e : ℕ) (S : Type u) [Group S] [Finite S], IsSimpleGroup S →
    ¬ IsMulCommutative S → ∀ (K : Type) [Field K] [Fintype K], MS.LieC.LinearModel S N K →
    ∀ m : ℕ, 2 ≤ m → (∀ H : Subgroup S, H ≠ ⊤ → m ≤ H.index) → Fintype.card K ≤ m ^ e →
    ClassBoundT (F N e) S

/-- The engine applied to a stated model with semilinear automorphisms. -/
theorem cbs_of_model {F : ℕ → ℕ → ℕ} (hF : CbsEngine.{u} F) {G : Type} [Group G] {ι : Type}
    [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Finite K] (Ŝ : Subgroup (GL ι K))
    (hA : AutSemilinearIdx Ŝ) (θ : G ≃* StatedProj Ŝ) (hsimple : IsSimpleGroup G) {p f : ℕ}
    (hb : CbsBridge G p f) (hKp : Nat.card K ≤ (p ^ f) ^ 2) :
    ClassBoundT (F (Fintype.card (ι × ι)) 200) (ULift.{u} G) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Finite G := Finite.of_equiv _ θ.symm.toEquiv
  haveI : Finite (ULift.{u} G) := Finite.of_equiv G Equiv.ulift.symm
  let eU : ULift.{u} G ≃* G := MulEquiv.ulift
  haveI := hsimple
  haveI : IsSimpleGroup (ULift.{u} G) := MulEquiv.isSimpleGroup eU
  intro A _ _ S' hS hiso t
  obtain ⟨iso⟩ := hiso
  have hnc : ¬ IsMulCommutative (ULift.{u} G) := by
    intro hc
    apply hS.2.2.1
    refine ⟨⟨fun a b => ?_⟩⟩
    apply iso.injective
    rw [map_mul, map_mul]
    exact hc.is_comm.comm _ _
  obtain ⟨d, ⟨ed⟩, hle⟩ := hb
  obtain ⟨m, hm2, hmin, hq⟩ := cbs_minIndex hnc d (eU.trans ed)
  refine hF _ 200 (ULift.{u} G) inferInstance hnc K
    (cbsModelOfEquiv (eU.trans θ) (cbsModel Ŝ hA)) m hm2 hmin ?_ A S' hS ⟨iso⟩ t
  rw [← Nat.card_eq_fintype_card]
  calc Nat.card K ≤ (p ^ f) ^ 2 := hKp
    _ ≤ (d.fieldOrder ^ 2) ^ 2 := Nat.pow_le_pow_left hle 2
    _ = d.fieldOrder ^ 4 := by ring
    _ ≤ (m ^ 50) ^ 4 := Nat.pow_le_pow_left hq 4
    _ = m ^ 200 := by ring

/-- In a finite field of order `p ^ f` with `p ≠ 2` prime, `2 ≠ 0`. -/
theorem cbs_two_ne_zero {K : Type} [Field K] [Finite K] {p f : ℕ} (hp : p.Prime)
    (hK : Nat.card K = p ^ f) (hf : 1 ≤ f) (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h2
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨q, hq⟩ := CharP.exists K
  have hqp : q.Prime := CharP.char_is_prime K q
  have h2q : q ∣ 2 := (CharP.cast_eq_zero_iff K q 2).1 (by exact_mod_cast h2)
  have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h2q
  subst hq2
  obtain ⟨m, -, hm⟩ := FiniteField.card K 2
  have : p ∣ 2 ^ (m : ℕ) := by
    rw [← hm, Nat.card_eq_fintype_card.symm, hK]
    exact dvd_pow_self p (by omega)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this))

/-- The forms families in small rank (`n ≤ 4`). -/
theorem classBoundT_stated_small (hCFSG : TauCeti.ClassificationStatement.{u}) : ∃ C : ℕ,
    ∀ (G : Type) [Group G] (t : StatedLieTag) (n p f : ℕ), StatedClassicalModel G t n p f →
      (t = .PSU ∨ t = .PSp ∨ t = .POmegaOdd ∨ t = .POmegaPlus ∨ t = .POmegaMinus) → n ≤ 4 →
      ClassBoundT C (ULift.{u} G) := by
  obtain ⟨F, hF⟩ := MS.LieC.classBoundT_of_linearModel
    (NikolovSegal.boundedGenSimple_of_classification hCFSG)
    (NikolovSegal.outDerivedBound_of_classification hCFSG)
  have hF' : CbsEngine.{u} F := hF
  refine ⟨∑ N ∈ Finset.range 82, F N 200, fun G _ t n p f hM ht hn => ?_⟩
  have hsimple := CFSG.Open.StatedAPI.isSimpleGroup_of_statedClassicalModel hM
  suffices h : ∃ N, N < 82 ∧ ClassBoundT (F N 200) (ULift.{u} G) by
    obtain ⟨N, hN, h⟩ := h
    exact h.mono (Finset.single_le_sum (f := fun N => F N 200) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hN))
  have h0 := hM
  obtain ⟨hadm, hrest⟩ := hM
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · -- PSU
    obtain ⟨hp, hf, hn3, hq32⟩ := hadm
    obtain ⟨K, hfield, hfinite, hK, ⟨θ⟩⟩ := hrest
    let _ := hfield
    let _ := hfinite
    let _ : Fintype K := Fintype.ofFinite K
    haveI : Fact p.Prime := ⟨hp⟩
    have hK' : Fintype.card K = (p ^ f) ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
    haveI : CharP K p := charP_of_card hp hK'
    have hq : ¬ (n = 3 ∧ p ^ f = 2) := fun h => hq32 (by rw [h.1, h.2])
    exact ⟨_, by simp; nlinarith, cbs_of_model hF' (StatedSU n (p ^ f) K)
      (statedSU_autSemilinear n hK' hf hn3 hq).idx θ hsimple (cbsBridge_psu h0) (le_of_eq hK)⟩
  · -- PSp
    obtain ⟨hp, hf, hn2, -⟩ := hadm
    obtain ⟨K, hfield, hfinite, hK, ⟨θ⟩⟩ := hrest
    let _ := hfield
    let _ := hfinite
    let _ : Fintype K := Fintype.ofFinite K
    have hKp : Nat.card K ≤ (p ^ f) ^ 2 := hK.le.trans (Nat.le_self_pow (by norm_num) _)
    have hA : AutSemilinearIdx (StatedSp n K) := by
      rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
      · exact statedSp_two_autSemilinearIdx K
      · exact (statedSp_autSemilinear n K hn3).idx
    exact ⟨_, by simp; nlinarith, cbs_of_model hF' (StatedSp n K) hA θ hsimple (cbsBridge_psp h0) hKp⟩
  · -- PΩ_odd
    obtain ⟨hp, hf, hn3, hp2⟩ := hadm
    obtain ⟨K, hfield, hfinite, hK, ⟨θ⟩⟩ := hrest
    let _ := hfield
    let _ := hfinite
    let _ : Fintype K := Fintype.ofFinite K
    have hKp : Nat.card K ≤ (p ^ f) ^ 2 := hK.le.trans (Nat.le_self_pow (by norm_num) _)
    have h2 : (2 : K) ≠ 0 := cbs_two_ne_zero hp hK hf hp2
    exact ⟨_, by simp; nlinarith, cbs_of_model hF' (StatedOmega (StatedQuadOdd n K))
      (statedOmegaOdd_autSemilinear n K hn3 h2).idx θ hsimple (cbsBridge_odd h0) hKp⟩
  · -- PΩ⁺
    obtain ⟨hp, hf, hn4⟩ := hadm
    obtain ⟨K, hfield, hfinite, hK, ⟨θ⟩⟩ := hrest
    let _ := hfield
    let _ := hfinite
    let _ : Fintype K := Fintype.ofFinite K
    have hKp : Nat.card K ≤ (p ^ f) ^ 2 := hK.le.trans (Nat.le_self_pow (by norm_num) _)
    obtain rfl : n = 4 := by omega
    exact ⟨_, by simp, cbs_of_model hF' (StatedOmega (StatedQuadPlus 4 K))
      (statedOmegaPlus_four_autSemilinearIdx K) θ hsimple (cbsBridge_plus h0) hKp⟩
  · -- PΩ⁻
    obtain ⟨hp, hf, hn4⟩ := hadm
    obtain ⟨K, hfield, hfinite, hK, b, c, hirr, ⟨θ⟩⟩ := hrest
    let _ := hfield
    let _ := hfinite
    let _ : Fintype K := Fintype.ofFinite K
    have hKp : Nat.card K ≤ (p ^ f) ^ 2 := hK.le.trans (Nat.le_self_pow (by norm_num) _)
    obtain rfl : n = 4 := by omega
    exact ⟨_, by simp, cbs_of_model hF' (StatedOmega (StatedQuadMinus 4 K b c))
      (statedOmegaMinus_autSemilinear 4 K (le_refl _) b c hirr).idx θ hsimple (cbsBridge_minus h0) hKp⟩

end NikolovSegal.MS.Forms
