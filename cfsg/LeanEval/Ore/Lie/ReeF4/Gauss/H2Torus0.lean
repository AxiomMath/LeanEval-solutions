module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Swap
public import LeanEval.Ore.Lie.ReeF4.Gauss.TorusAct
public import CFSG.LieType.Chevalley.RankOneCentralImage
public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords
public import CFSG.LocalAnalysis.ComponentInitial.RootDiagonalConjugation
public import LeanEval.Ore.Lie.ReeF4.Gauss.RankOneSL2

/-!
# `ree4_h2` P0: a nontrivial torus element does not centralise `V`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.LieType.Simplicity CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.LeanEval.Ore.Ree4 CFSG.LeanEval.Ore.Ree4A CFSG.LieType.Ree.LargeReeInvolution
  CFSG.LieType.Ree.LargeReeCover CFSG.LieType.Chevalley.RootOps CFSG.LieType.Ree.ReeTag

theorem torus_eq_one_of_commute1 {τ : Tag} {K : Type} [Field K] {T : ModGL τ K}
    (hT : T ∈ torusGroup τ K)
    (h : ∀ j : Fin τ.rank, T * xUnit τ K j 1 * T⁻¹ = xUnit τ K j 1) : T = 1 := by
  obtain ⟨a, rfl⟩ := exists_rootDiagUnit_eq_of_mem_torusGroup hT
  have hone : a = 1 := by
    funext j
    have h2 := h j
    rw [(root_diagonal_conjugation τ K a).1 j 1, mul_one] at h2
    have := (exceptional_ordinary_rank_one_central_image (K := K) τ j).choose_spec.2.2.2.2.2.2.1 h2
    exact Units.ext this
  subst hone
  ext1
  exact rootDiag_one

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]


theorem torusPair_mem_torusGroup (u v : Kˣ) :
    torusPair m (u, v) ∈ torusGroup ReeTag.F4.tag K := by
  rw [torusPair_apply]
  exact mul_mem (mul_mem (torusElt_mem_torusGroup _ _) (torusElt_mem_torusGroup _ _))
    (mul_mem (torusElt_mem_torusGroup _ _) (torusElt_mem_torusGroup _ _))

theorem sigma_one' : largeReeSigma m (1 : K) = 1 := by simp [largeReeSigma]

theorem orbitCertRoot_27 : orbitCertRoot ReeTag.F4.tag 27 = Pi.single (⟨1, by decide⟩ : Fin ReeTag.F4.tag.rank) 1 := by
  funext j; fin_cases j <;> rfl
theorem orbitCertRoot_25 : orbitCertRoot ReeTag.F4.tag 25 = Pi.single (⟨2, by decide⟩ : Fin ReeTag.F4.tag.rank) 1 := by
  funext j; fin_cases j <;> rfl

theorem commute_aux (u v : Kˣ) (r : ℕ) (h1 : 24 ≤ r) (h2 : r ≤ 47) (hw : wt m u v r = 1)
    (j : Fin ReeTag.F4.tag.rank) (hj : orbitCertRoot ReeTag.F4.tag r = Pi.single j 1) :
    torusPair m (u, v) * xUnit ReeTag.F4.tag K j 1 * (torusPair m (u, v))⁻¹ =
      xUnit ReeTag.F4.tag K j 1 := by
  have := conj_sylowX (K := K) (m := m) u v h1 h2 1
  rw [hw, one_mul] at this
  have hx : sylowX K r (1 : K) = xUnit ReeTag.F4.tag K j 1 := by
    unfold sylowX
    rw [hj, pinnedX_single]
  rw [hx] at this
  exact this

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000 in
/-- **(P0, torus-only state)** a nontrivial torus element does not centralise `V`. -/
theorem ree4_torus_not_centralise_V' (hK : Nat.card K = 2 ^ (2 * m + 1))
    {t : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m) (ht1 : t ≠ 1) :
    ∃ y ∈ reeF4V m K, t * y * t⁻¹ ≠ y := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  set w := reeLongRep ReeTag.F4 K m with hw
  have hsq : w * w = 1 := longRep_sq
  have hinv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hsq
  have hwt : w * t * w⁻¹ = t⁻¹ := longRep_conj_torus ht
  -- t centralises U
  have hU : ∀ u ∈ reeUnipPart ReeTag.F4 K m, t * u * t⁻¹ = u := by
    intro u hu
    have h1 := hcon _ (longRep_conj_U hu)
    have e1 : w⁻¹ * t * w = t⁻¹ := by rw [hinv]; rw [hinv] at hwt; exact hwt
    have e2 : u = t⁻¹ * u * t := by
      calc u = w⁻¹ * (w * u * w⁻¹) * w := by group
        _ = w⁻¹ * (t * (w * u * w⁻¹) * t⁻¹) * w := by rw [h1]
        _ = (w⁻¹ * t * w) * u * (w⁻¹ * t * w)⁻¹ := by group
        _ = t⁻¹ * u * t := by rw [e1]; group
    have e3 : t * u = u * t := by
      calc t * u = t * (t⁻¹ * u * t) := by rw [← e2]
        _ = u * t := by group
    rw [e3]; group
  obtain ⟨u, v, htpair⟩ := torus_is_pair hK ht
  have hc := fun x => conj_ucElt hK u v t htpair x
  have wt24 : wt m u v 24 = 1 := by
    have h := hc (Pi.single 0 1)
    rw [hU _ (ucElt_mem_unip hK _)] at h
    have := congrFun (ucElt_injective hK h) 0
    simpa [rk] using this.symm
  have wt25 : wt m u v 25 = 1 := by
    have h := hc (Pi.single 1 1)
    rw [hU _ (ucElt_mem_unip hK _)] at h
    have := congrFun (ucElt_injective hK h) 1
    simpa [rk] using this.symm
  obtain ⟨r1, r2, -⟩ := rels
  have wt33 : wt m u v 33 = 1 := by rw [sig_wt hK u v r1, wt24, sigma_one']
  have wt27 : wt m u v 27 = 1 := by rw [sig_wt hK u v r2, wt25, sigma_one']
  have hT1 : ((t : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) = 1 := by
    rw [htpair]
    refine torus_eq_one_of_commute1 (torusPair_mem_torusGroup u v) fun j => ?_
    fin_cases j
    · exact commute_aux (m := m) u v 33 (by norm_num) (by norm_num) wt33 _ orbitCertRoot_33
    · exact commute_aux (m := m) u v 27 (by norm_num) (by norm_num) wt27 _ orbitCertRoot_27
    · exact commute_aux (m := m) u v 25 (by norm_num) (by norm_num) wt25 _ orbitCertRoot_25
    · exact commute_aux (m := m) u v 24 (by norm_num) (by norm_num) wt24 _ orbitCertRoot_24
  exact ht1 (Subtype.ext (Subtype.ext hT1))

end CFSG.LeanEval.Ore
