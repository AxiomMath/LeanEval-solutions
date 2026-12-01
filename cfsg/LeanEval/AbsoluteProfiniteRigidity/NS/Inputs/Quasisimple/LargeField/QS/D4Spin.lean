module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.D4Q
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.TransferF
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.Util4
public import CFSG.HardMathSupport.Lang.Coordinator.D4Bridge.Bridge
public import CFSG.LieType.Universal.SpinOmega.Center
public import CFSG.LieType.Steinberg.CentralExt.Families
public import CFSG.LieType.Steinberg.CentralExt.SpinPlusCentrallyClosed
public import CFSG.LieType.Steinberg.Classical.SpinPlus
public import CFSG.LieType.CurtisTits.Spin
public import CFSG.LocalAnalysis.GLTheoremA.CatA.S2019OrthD4GraphHH
public import CFSG.LocalAnalysis.StandardType.GGSixAutSteinbergE6Root
public import CFSG.LocalAnalysis.StandardType.GGRootInvolutionRestSpinPlus
public import CFSG.LieType.TitsSimplicity.Core
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.E67
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.D4.Final
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal

/-!
# Node `lf-QS-d4spin`: the context `QCtx .D4` for `Spin_8^+(K)`
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.QS

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Universal
  CFSG.LieType.Universal.Spin CFSG.LieType.Steinberg CFSG.ClassicalGroups.Orthogonal
  CFSG.HardMathSupport.Lang.Coordinator.D4Bridge CFSG.Assembly.LowTwoRank
  CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed QuadraticMap CFSG.TauCetiBridge.Twisted
  CFSG.LieType.Steinberg.Minuscule

namespace D4S

variable (K : Type) [Field K] [Finite K]

theorem h34 : 3 ≤ 4 := by norm_num

/-- `Spin → Ω₈⁺`. -/
@[expose] def spinOm : spinGroup (quadPlus 4 K) →* StatedOmega (StatedQuadPlus 4 K) :=
  (spinMatrix (quadPlus 4 K)).codRestrict _ (fun x =>
    spinMatrix_mem_of_range_eq (quadPlus 4 K) (range_spinMatrix_quadPlus h34) x)

/-- `Spin → adjointGroup D4`. -/
@[expose] def iota : spinGroup (quadPlus 4 K) →* adjointGroup Tag.D4 K :=
  (thetaOmega K).comp (spinOm K)

theorem spinOm_surj : Function.Surjective (spinOm K) := by
  rintro ⟨y, hy⟩
  have : y ∈ (spinMatrix (quadPlus 4 K)).range := by rw [range_spinMatrix_quadPlus h34]; exact hy
  obtain ⟨x, hx⟩ := this
  exact ⟨x, Subtype.ext hx⟩

theorem iota_surj : Function.Surjective (iota K) :=
  (thetaOmega_surjective K).comp (spinOm_surj K)

theorem ker_iota : (iota K).ker = Subgroup.center (spinGroup (quadPlus 4 K)) := by
  apply le_antisymm
  · intro x hx
    have hth : (thetaOmega K).ker ≤ Subgroup.center (StatedOmega (StatedQuadPlus 4 K)) := by
      refine CFSG.LieType.CurtisTits.ker_le_center_of_isQuasisimple
        (isQuasisimple_statedOmega_quadPlus h34) ?_
      obtain ⟨c, hc⟩ := exists_ne_one_adjointGroup_D4 K
      obtain ⟨y, rfl⟩ := thetaOmega_surjective K c
      exact ⟨y, hc⟩
    have h1 : spinOm K x ∈ (thetaOmega K).ker := hx
    have h2 := hth h1
    rw [center_statedOmega_quadPlus h34, Subgroup.mem_subgroupOf] at h2
    exact comap_statedScalars_le_center (quadPlus 4 K)
      (exists_map_ne_zero_of_hypPair _ (plusPair K (⟨0, by omega⟩ : Fin 4))) h2
  · intro x hx
    have hc : iota K x ∈ Subgroup.center (adjointGroup Tag.D4 K) := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨y, rfl⟩ := iota_surj K g
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx y]
    rw [center_adjointGroup_eq_bot] at hc
    exact hc

theorem spin_sq_one {K' : Type} [Field K'] {Q : QuadraticForm K' (Fin 4 ⊕ Fin 4 → K')}
    {x : spinGroup Q}
    (h : x = 1 ∨ (x : CliffordAlgebra Q) = -1) : x * x = 1 := by
  rcases h with rfl | h
  · exact one_mul 1
  · apply Subtype.ext
    change (x : CliffordAlgebra Q) * (x : CliffordAlgebra Q) = 1
    rw [h]
    simp

theorem perf_spin : commutator (spinGroup (quadPlus 4 K)) = ⊤ := by
  have := isPerfect_spinGroup_quadPlus (K := K) h34
  exact Group.IsPerfect.commutator_eq_top

theorem closed_spin (hK : 4 ≤ Nat.card K) : CentrallyClosed.{0} (spinGroup (quadPlus 4 K)) :=
  fun {E} _ π hπ hc => spinPlus_exists_section_of_central h34 hK hπ hc

theorem zp_spin (z : spinGroup (quadPlus 4 K)) (hz : z ∈ (iota K).ker)
    (hzp : z ^ ringChar K = 1) : z = 1 := by
  rw [ker_iota] at hz
  have hZ := center_statedOmega_quadPlus (K := K) h34
  have hv : ∃ v, quadPlus 4 K v ≠ 0 :=
    exists_map_ne_zero_of_hypPair _ (plusPair K (⟨0, by omega⟩ : Fin 4))
  have hsc : spinMatrix (quadPlus 4 K) z ∈ StatedScalars (Fin 4 ⊕ Fin 4) K :=
    center_le_comap_statedScalars (quadPlus 4 K) (range_spinMatrix_quadPlus h34) hZ hz
  rw [mem_statedScalars_iff, toLinEquiv_spinMatrix] at hsc
  obtain ⟨c, hc⟩ := mem_scalars.mp hsc
  obtain ⟨v, hv0⟩ := hv
  have hc2 : c ^ 2 = 1 := by
    have h1 := map_spinAction (quadPlus 4 K) z v
    rw [hc v, QuadraticMap.map_smul] at h1
    have : (c ^ 2 - 1) * quadPlus 4 K v = 0 := by rw [sub_mul, one_mul, ← smul_eq_mul, pow_two]; simpa [smul_eq_mul, _root_.sq] using sub_eq_zero.mpr h1
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hv0
  have hsq : z * z ∈ (spinMatrix (quadPlus 4 K)).ker := by
    rw [ker_spinMatrix, MonoidHom.mem_ker]
    refine LinearEquiv.ext fun w => ?_
    have e : spinAction (quadPlus 4 K) (z * z) w = c • c • w := by
      rw [map_mul, LinearEquiv.mul_apply, hc w, map_smul, hc w]
    rw [e, smul_smul, ← pow_two, hc2, one_smul]
    rfl
  have h4 : z ^ 4 = 1 := by
    have := spin_sq_one ((mem_ker_spinMatrix_quadPlus_iff (z * z)).mp hsq)
    calc z ^ 4 = (z * z) * (z * z) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := this
  by_cases h2 : (2 : K) = 0
  · have hc1 : c = 1 := by
      have : (c - 1) ^ 2 = 0 := by
        have : (c - 1) ^ 2 = (c ^ 2 - 1) - 2 * (c - 1) := by ring
        rw [this, hc2, h2]; ring
      exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)
    have hker := ker_spinMatrix_quadPlus_eq_bot (n := 4) (K := K) h2
    have : z ∈ (spinMatrix (quadPlus 4 K)).ker := by
      rw [ker_spinMatrix, MonoidHom.mem_ker]
      exact LinearEquiv.ext fun w => by rw [hc, hc1, one_smul]; rfl
    rw [hker] at this
    exact this
  · have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
    have hp2 : ringChar K ≠ 2 := by
      intro h; apply h2
      have := ringChar.Nat.cast_ringChar (R := K)
      rw [h] at this; simpa using this
    have hcop : Nat.Coprime (ringChar K) 4 := by
      have := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right 2
      simpa using this
    have : z ^ Nat.gcd (ringChar K) 4 = 1 := pow_gcd_eq_one.2 ⟨hzp, h4⟩
    rwa [hcop, pow_one] at this

theorem spinAction_longRoot_eichler {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) (s t : Bool)
    (c : K) :
    spinAction (quadPlus n K) ((plusFrame n K hn).longRoot hij s t (Multiplicative.ofAdd c)) =
      eichler (quadPlus n K) ((plusFrame n K hn).vec j t) (c • (plusFrame n K hn).vec i s) := by
  refine LinearEquiv.ext fun v => ?_
  have hu : quadPlus n K ((plusFrame n K hn).vec j t) = 0 := (plusFrame n K hn).map_vec j t
  have hw : polar (quadPlus n K) ((plusFrame n K hn).vec j t) (c • (plusFrame n K hn).vec i s) = 0 := by
    rw [polar_smul_right, (plusFrame n K hn).polar_vec_of_ne hij.symm t s, smul_zero]
  rw [eichler_apply hu hw, (plusFrame n K hn).spinAction_longRoot hij s t c v]
  simp only [QuadraticMap.map_smul, (plusFrame n K hn).map_vec, polar_smul_right, smul_eq_mul,
    mul_zero, zero_mul, add_zero, smul_smul]
  rw [mul_comm c (polar (quadPlus n K) v ((plusFrame n K hn).vec j t))]

theorem iota_of_action (g : spinGroup (quadPlus 4 K)) (β : Fin Tag.D4.rank → ℤ) (c' : K)
    (h : spinAction (quadPlus 4 K) g = blockRep K (d4tData_valid.xm K β c')) :
    iota K g = adjRep K (d4tData_valid.xm K β c') := by
  have e : omegaEquiv K (spinOm K g) = blockRepE K (d4tData_valid.xm K β c') := by
    apply Subtype.ext
    refine LinearEquiv.ext fun v => ?_
    change (toLinEquiv (Fin 4 ⊕ Fin 4) K (spinMatrix (quadPlus 4 K) g)) v = _
    rw [toLinEquiv_spinMatrix, h]
    rfl
  change theta K (omegaEquiv K (spinOm K g)) = _
  rw [e, theta_blockRepE]

open CFSG.LocalAnalysis.GLTheoremA.S2019 in
theorem adjRep_single_adjX (i : Fin Tag.D4.rank) (c : K) :
    adjRep K (d4tData_valid.xm K (Pi.single i 1) c) = adjX Tag.D4 K i c := by
  rw [adjRep_xm_single, CFSG.StandardType.AutSt.xPar_single_eq_adjX]

open CFSG.LocalAnalysis.GLTheoremA.S2019 in
theorem adjRep_neg_single_adjY (i : Fin Tag.D4.rank) (c : K) :
    adjRep K (d4tData_valid.xm K (-Pi.single i 1) c) = adjY Tag.D4 K i c := by
  rw [adjRep_xm_neg_single, CFSG.StandardType.AutSt.xPar_neg_single_eq_adjY]

theorem eich_link (kk : Fin 24) (hS : rS kk = -1) (c : K) :
    eichler (quadPlus 4 K) (Pi.single (rW kk) 1) (c • Pi.single (rU kk) 1) =
      eichler (quadPlus 4 K) (Pi.single (rU kk) 1)
        ((((rS kk : ℤ) : K) * c) • Pi.single (rW kk) 1) := by
  rw [eichler_single_swap (rootData_spec kk).1.symm, hS]
  simp

theorem link_up0 (c : K) :
    iota K (rankOneD K h34 ⟨0, by decide⟩ (upperSL2 c)) = adjX Tag.D4 K ⟨0, by decide⟩ c := by
  have h1 : spinAction (quadPlus 4 K) (rankOneD K h34 ⟨0, by decide⟩ (upperSL2 c)) =
      blockRep K (d4tData_valid.xm K (Pi.single (⟨0, by decide⟩ : Fin Tag.D4.rank) 1) c) := by
    rw [rankOneD_upperSL2]
    change spinAction (quadPlus 4 K) ((plusFrame 4 K h34).longRoot _ true false
      (Multiplicative.ofAdd c)) = _
    rw [spinAction_longRoot_eichler]
    have hr : Tag.D4.rootCertificate.root 0 = Pi.single (⟨0, by decide⟩ : Fin Tag.D4.rank) 1 := by
      decide +kernel
    rw [← hr]
    refine Eq.trans ?_ (blockRep_xm (F := K) (0 : Fin 24) c).symm
    exact eich_link K (0 : Fin 24) (by decide) c
  rw [iota_of_action K _ _ _ h1, adjRep_single_adjX]

theorem link_up1 (c : K) :
    iota K (rankOneD K h34 ⟨1, by decide⟩ (upperSL2 c)) = adjX Tag.D4 K ⟨2, by decide⟩ c := by
  have h1 : spinAction (quadPlus 4 K) (rankOneD K h34 ⟨1, by decide⟩ (upperSL2 c)) =
      blockRep K (d4tData_valid.xm K (Pi.single (⟨2, by decide⟩ : Fin Tag.D4.rank) 1) c) := by
    rw [rankOneD_upperSL2]
    unfold rootD
    rw [spinAction_longRoot_eichler]
    have hr : Tag.D4.rootCertificate.root 2 = Pi.single (⟨2, by decide⟩ : Fin Tag.D4.rank) 1 := by
      decide +kernel
    rw [← hr]
    refine Eq.trans ?_ (blockRep_xm (F := K) (2 : Fin 24) c).symm
    exact eich_link K (2 : Fin 24) (by decide) c
  rw [iota_of_action K _ _ _ h1, adjRep_single_adjX]

theorem link_up2 (c : K) :
    iota K (rankOneD K h34 ⟨2, by decide⟩ (upperSL2 c)) = adjX Tag.D4 K ⟨1, by decide⟩ c := by
  have h1 : spinAction (quadPlus 4 K) (rankOneD K h34 ⟨2, by decide⟩ (upperSL2 c)) =
      blockRep K (d4tData_valid.xm K (Pi.single (⟨1, by decide⟩ : Fin Tag.D4.rank) 1) c) := by
    rw [rankOneD_upperSL2]
    unfold rootD
    rw [spinAction_longRoot_eichler]
    have hr : Tag.D4.rootCertificate.root 1 = Pi.single (⟨1, by decide⟩ : Fin Tag.D4.rank) 1 := by
      decide +kernel
    rw [← hr]
    refine Eq.trans ?_ (blockRep_xm (F := K) (1 : Fin 24) c).symm
    exact eich_link K (1 : Fin 24) (by decide) c
  rw [iota_of_action K _ _ _ h1, adjRep_single_adjX]

theorem link_up3 (c : K) :
    iota K (rankOneD K h34 ⟨3, by decide⟩ (upperSL2 c)) = adjX Tag.D4 K ⟨3, by decide⟩ c := by
  have h1 : spinAction (quadPlus 4 K) (rankOneD K h34 ⟨3, by decide⟩ (upperSL2 c)) =
      blockRep K (d4tData_valid.xm K (Pi.single (⟨3, by decide⟩ : Fin Tag.D4.rank) 1) c) := by
    rw [rankOneD_upperSL2]
    unfold rootD
    rw [spinAction_longRoot_eichler]
    have hr : Tag.D4.rootCertificate.root 3 = Pi.single (⟨3, by decide⟩ : Fin Tag.D4.rank) 1 := by
      decide +kernel
    rw [← hr]
    refine Eq.trans ?_ (blockRep_xm (F := K) (3 : Fin 24) c).symm
    exact eich_link K (3 : Fin 24) (by decide) c
  rw [iota_of_action K _ _ _ h1, adjRep_single_adjX]

theorem link_lo0 (c : K) :
    iota K (rankOneD K h34 ⟨0, by decide⟩ (lowerSL2 c)) = adjY Tag.D4 K ⟨0, by decide⟩ c := by
  have h1 : spinAction (quadPlus 4 K) (rankOneD K h34 ⟨0, by decide⟩ (lowerSL2 c)) =
      blockRep K (d4tData_valid.xm K (-Pi.single (⟨0, by decide⟩ : Fin Tag.D4.rank) 1) c) := by
    rw [rankOneD_lowerSL2]
    unfold negRootD
    rw [spinAction_longRoot_eichler]
    have hr : Tag.D4.rootCertificate.root 4 = -Pi.single (⟨0, by decide⟩ : Fin Tag.D4.rank) 1 := by
      decide +kernel
    rw [← hr]
    refine Eq.trans ?_ (blockRep_xm (F := K) (4 : Fin 24) c).symm
    exact eich_link K (4 : Fin 24) (by decide) c
  rw [iota_of_action K _ _ _ h1, adjRep_neg_single_adjY]

theorem link_lo1 (c : K) :
    iota K (rankOneD K h34 ⟨1, by decide⟩ (lowerSL2 c)) = adjY Tag.D4 K ⟨2, by decide⟩ c := by
  have h1 : spinAction (quadPlus 4 K) (rankOneD K h34 ⟨1, by decide⟩ (lowerSL2 c)) =
      blockRep K (d4tData_valid.xm K (-Pi.single (⟨2, by decide⟩ : Fin Tag.D4.rank) 1) c) := by
    rw [rankOneD_lowerSL2]
    unfold negRootD
    rw [spinAction_longRoot_eichler]
    have hr : Tag.D4.rootCertificate.root 8 = -Pi.single (⟨2, by decide⟩ : Fin Tag.D4.rank) 1 := by
      decide +kernel
    rw [← hr]
    refine Eq.trans ?_ (blockRep_xm (F := K) (8 : Fin 24) c).symm
    exact eich_link K (8 : Fin 24) (by decide) c
  rw [iota_of_action K _ _ _ h1, adjRep_neg_single_adjY]

theorem link_lo2 (c : K) :
    iota K (rankOneD K h34 ⟨2, by decide⟩ (lowerSL2 c)) = adjY Tag.D4 K ⟨1, by decide⟩ c := by
  have h1 : spinAction (quadPlus 4 K) (rankOneD K h34 ⟨2, by decide⟩ (lowerSL2 c)) =
      blockRep K (d4tData_valid.xm K (-Pi.single (⟨1, by decide⟩ : Fin Tag.D4.rank) 1) c) := by
    rw [rankOneD_lowerSL2]
    unfold negRootD
    rw [spinAction_longRoot_eichler]
    have hr : Tag.D4.rootCertificate.root 6 = -Pi.single (⟨1, by decide⟩ : Fin Tag.D4.rank) 1 := by
      decide +kernel
    rw [← hr]
    refine Eq.trans ?_ (blockRep_xm (F := K) (6 : Fin 24) c).symm
    exact eich_link K (6 : Fin 24) (by decide) c
  rw [iota_of_action K _ _ _ h1, adjRep_neg_single_adjY]

theorem link_lo3 (c : K) :
    iota K (rankOneD K h34 ⟨3, by decide⟩ (lowerSL2 c)) = adjY Tag.D4 K ⟨3, by decide⟩ c := by
  have h1 : spinAction (quadPlus 4 K) (rankOneD K h34 ⟨3, by decide⟩ (lowerSL2 c)) =
      blockRep K (d4tData_valid.xm K (-Pi.single (⟨3, by decide⟩ : Fin Tag.D4.rank) 1) c) := by
    rw [rankOneD_lowerSL2]
    unfold negRootD
    rw [spinAction_longRoot_eichler]
    have hr : Tag.D4.rootCertificate.root 10 = -Pi.single (⟨3, by decide⟩ : Fin Tag.D4.rank) 1 := by
      decide +kernel
    rw [← hr]
    refine Eq.trans ?_ (blockRep_xm (F := K) (10 : Fin 24) c).symm
    exact eich_link K (10 : Fin 24) (by decide) c
  rw [iota_of_action K _ _ _ h1, adjRep_neg_single_adjY]

/-- The node correspondence (spin node `π a` ↔ adjoint node `a`). -/
@[expose] def pi4 : Fin 4 → Fin 4 := ![0, 2, 1, 3]

/-- Simple root elements of `Spin₈` matching those of the adjoint group. -/
@[expose] def qS (sg : Bool) (a : Fin Tag.D4.rank) (t : K) : spinGroup (quadPlus 4 K) :=
  rankOneD K h34 (pi4 a) (if sg then lowerSL2 t else upperSL2 t)

theorem qS_ι (sg : Bool) (a : Fin Tag.D4.rank) (t : K) :
    iota K (qS K sg a t) = NikolovSegal.Quasisimple.LargeField.E.rootElt Tag.D4 K sg a t := by
  unfold qS
  fin_cases a <;> cases sg
  · exact link_up0 K t
  · exact link_lo0 K t
  · exact link_up2 K t
  · exact link_lo2 K t
  · exact link_up1 K t
  · exact link_lo1 K t
  · exact link_up3 K t
  · exact link_lo3 K t

theorem qS_add (sg : Bool) (a : Fin Tag.D4.rank) (s t : K) :
    qS K sg a (s + t) = qS K sg a s * qS K sg a t := by
  unfold qS
  cases sg
  · simp only [Bool.false_eq_true, if_false]; rw [upperSL2_add, map_mul]
  · simp only [if_true]; rw [lowerSL2_add, map_mul]

theorem qS_zero (sg : Bool) (a : Fin Tag.D4.rank) : qS K sg a 0 = 1 := by
  unfold qS
  cases sg
  · simp only [Bool.false_eq_true, if_false]; rw [upperSL2_zero, map_one]
  · simp only [if_true]; rw [lowerSL2_zero, map_one]

theorem center_le_iSup_torus {z : spinGroup (quadPlus 4 K)}
    (hz : z ∈ Subgroup.center (spinGroup (quadPlus 4 K))) :
    z ∈ ⨆ k : Fin 4, (torusD K h34 k).range := by
  have hct := SpinPlus.isCTGroupDatum (K := K) h34
  have hext := plusDatum_steinbergExtras (K := K) h34
  have hBU := CFSG.StandardType.GGRootSpinPlus.bruhatExtras (K := K) h34
  have h1 := (CFSG.LieType.TitsSimplicity.center_eq_normalCore_borel hct hext hBU) ▸ hz
  exact CFSG.LieType.TitsSimplicity.normalCore_borel_le_iSup hct hBU h1

theorem torus_prod {z : spinGroup (quadPlus 4 K)} (hz : z ∈ ⨆ k : Fin 4, (torusD K h34 k).range) :
    ∃ u : Fin 4 → Kˣ, z = torusD K h34 0 (u 0) * torusD K h34 1 (u 1) * torusD K h34 2 (u 2) *
      torusD K h34 3 (u 3) :=
  mem_iSup_four_prod (fun k : Fin 4 => torusD K h34 k)
    (fun i j x y => commute_torusD K h34 i j x y) hz

theorem pat_diag (u : Kˣ) :
    upperSL2 (u : K) * lowerSL2 (-((u⁻¹ : Kˣ) : K)) * upperSL2 ((u : K) - 1) * lowerSL2 1 *
      upperSL2 (-1) = diagSL2 u := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_upperSL2, coe_lowerSL2, coe_diagSL2]
  ext i j
  have hu : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hu0, mul_inv_cancel₀ hu0] <;> first | ring1 | (field_simp; ring1) | field_simp

theorem qS_pat (a : Fin Tag.D4.rank) (u : Kˣ) :
    qS K false a (u : K) * qS K true a (-((u⁻¹ : Kˣ) : K)) * qS K false a ((u : K) - 1) *
      qS K true a 1 * qS K false a (-1) = torusD K h34 (pi4 a) u := by
  unfold qS
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, pat_diag, torusD_apply]

theorem pat_spin (z : spinGroup (quadPlus 4 K)) (hz : z ∈ (iota K).ker) :
    ∃ u : Fin Tag.D4.rank → Kˣ, z = (List.ofFn fun a : Fin Tag.D4.rank =>
      qS K false a (u a) * qS K true a (-((u a)⁻¹ : Kˣ)) * qS K false a ((u a : Kˣ) - 1) *
        qS K true a 1 * qS K false a (-1)).prod := by
  rw [ker_iota] at hz
  obtain ⟨w, hw⟩ := torus_prod K (center_le_iSup_torus K hz)
  have hc : Commute (torusD K h34 1 (w 1)) (torusD K h34 2 (w 2)) :=
    commute_torusD K h34 1 2 (w 1) (w 2)
  refine ⟨fun a => w (pi4 a), ?_⟩
  have e : ∀ a : Fin Tag.D4.rank, qS K false a ((w (pi4 a) : Kˣ) : K) *
      qS K true a (-(((w (pi4 a))⁻¹ : Kˣ) : K)) * qS K false a (((w (pi4 a) : Kˣ) : K) - 1) *
      qS K true a 1 * qS K false a (-1) = torusD K h34 (pi4 a) (w (pi4 a)) :=
    fun a => qS_pat K a _
  have hl : ∀ g : Fin Tag.D4.rank → spinGroup (quadPlus 4 K), (List.ofFn g).prod =
      g ⟨0, by decide⟩ * g ⟨1, by decide⟩ * g ⟨2, by decide⟩ * g ⟨3, by decide⟩ := by
    intro g
    exact ofFn4_prod g
  rw [hl, e, e, e, e]
  show z = torusD K h34 0 (w 0) * torusD K h34 2 (w 2) * torusD K h34 1 (w 1) * torusD K h34 3 (w 3)
  rw [hw]
  calc torusD K h34 0 (w 0) * torusD K h34 1 (w 1) * torusD K h34 2 (w 2) * torusD K h34 3 (w 3)
      = torusD K h34 0 (w 0) * (torusD K h34 1 (w 1) * torusD K h34 2 (w 2)) *
          torusD K h34 3 (w 3) := by simp only [mul_assoc]
    _ = torusD K h34 0 (w 0) * (torusD K h34 2 (w 2) * torusD K h34 1 (w 1)) *
          torusD K h34 3 (w 3) := by rw [hc.eq]
    _ = _ := by simp only [mul_assoc]

/-- Context for `Spin₈⁺(K)`. -/
@[expose] def ctx (hK : 4 ≤ Nat.card K) : QCtx Tag.D4 K (spinGroup (quadPlus 4 K)) where
  ι := iota K
  surj := iota_surj K
  kerEq := ker_iota K
  perf := perf_spin K
  closed := closed_spin K hK
  q := qS K
  q_ι := qS_ι K
  q_add := qS_add K
  q_zero := qS_zero K
  Zp := fun z hz hp => zp_spin K z hz hp
  pat := fun z hz => pat_spin K z hz

end D4S

universe u

open TauCeti in
/-- Catalogue form for the simply connected `D4` (triality). -/
theorem qs_D4_catalog_autCover : ∃ K₀ M : ℕ, ∀ d : ValidLieTypeIndex,
    (∃ q, d.1 = .D 4 q) → ∀ (S : Type u) [Group S] [Finite S], Group.IsPerfect S →
      (S ⧸ Subgroup.center S ≃* d.Group) → K₀ < d.fieldOrder → AutCover S M := by
  obtain ⟨N, hN⟩ := autCover_QD
  refine ⟨12, N * ((2 + 2) * 3), fun d hd S _ _ hperf e hK => ?_⟩
  obtain ⟨K, _, _, hcard, ⟨e'⟩⟩ := NikolovSegal.Quasisimple.LargeField.D4.d4_bridge d hd
  have hKc : 12 < Nat.card K := hcard ▸ hK
  haveI : Small.{0} S := inferInstance
  haveI : Finite (Shrink.{0} S) := Finite.of_equiv S (equivShrink S : S ≃ Shrink.{0} S)
  let m : Shrink.{0} S ≃* S := Shrink.mulEquiv
  have hp' : Group.IsPerfect (Shrink.{0} S) := by
    haveI := hperf
    exact Group.IsPerfect.ofSurjective (f := m.symm.toMonoidHom) m.symm.surjective
  have e'' : Shrink.{0} S ⧸ Subgroup.center (Shrink.{0} S) ≃* d.Group :=
    (QuotientGroup.congr _ _ m (Subgroup.map_center_eq m)).trans e
  have C := D4S.ctx K (by omega)
  exact AutCover.of_mulEquiv m
    (catalog_of_ctx C e'.symm.symm hp' e'' (hN K (by omega) _ C))



open TauCeti in
/-- The `D₄(q)` leaf of `QSRest` (`QSRGoal`). -/
theorem qsr_leaf_D4_spin : QSRest.QSRGoal.{u} (fun d => ∃ (q : TauCeti.PrimePower), d.1 = .D 4 q) := by
  obtain ⟨K, M, h⟩ := qs_D4_catalog_autCover.{u}
  exact ⟨K, M, fun d hd hK S _ _ hS e => h d hd S hS e hK⟩

end NikolovSegal.Quasisimple.LargeField.QS
