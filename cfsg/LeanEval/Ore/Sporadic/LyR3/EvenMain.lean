module

public import LeanEval.Ore.Sporadic.LyR3.EvenWit
public import LeanEval.Ore.Sporadic.LyR3.A11.Cover
public import LeanEval.Ore.Sporadic.Local.Cover
public import CFSG.Sporadic.Schreier.LyCentralizer

/-!
# Lyons group: every element of `C(lyz) = lyC = 2.A₁₁` is a commutator in `J`

* `LyA11.cover_A11`: every element of `A₁₁` is conjugate to one of 31 explicit representatives `repA j`.
* `Wl`: for each `j`, a word over the strong generators `cStar` whose image in `A₁₁` is `repA j`.
* `EvenWit`: for each `j` the lifts `a_j` and `a_j · lyz` are commutators in `J` (kernel-checked witnesses).
* `lyCoverEquiv : lyC / ⟨lyz⟩ ≃ A₁₁` lifts the conjugacy.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyEven

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier Equiv

/-- representative words (one per conjugacy class of `A₁₁`) -/
@[expose] def Wl : List (List Int) := [
  [-11, -12, -9, -8, 6, 8, -5, 3, -7, 1, -3],
  [1, 1, 4, -5, -4, -4, -8, -6, 8, 9, 12, 11],
  [1, 1, 4, -5, -4, -4, -8, -6, 8, 9, 12],
  [1, 1, 4, -5, -4, -4, -8, -6, 8, -11],
  [12, -10, 8, 9, -6, -5, 3, 4, 1, -3],
  [1, 1, 4, -5, -4, -4, -8, -6, 8],
  [1, 1, 4, -5, -4, -4, -8, -6, 10, 12, -11],
  [12, -10, 8, 6, 6, -5, 3, -6, 1, -3],
  [1, 1, 4, -5, -4, -4, -8, -6, 10, 12],
  [11, -12, -10, -8, -7, 3, 1, -3],
  [-11, -12, -11, -9, 8, -7, 3, 1, -3],
  [-9, 8, 10, -7, 3, 1, -3],
  [-12, -9, 8, 10, -7, 3, 1, -3],
  [-11, -12, -9, 8, 9, -7, 3, 1, -3],
  [-12, -11, 9, -11, -8, 12, -7, 3, 1, -3],
  [1, 1, 4, -5, -7, -6, -12, 8, 9, -12],
  [1, 1, 4, -5, -7, -6, -12, 8, 9, 12],
  [1, 1, 4, -5, -7, -6, -12, 8, 11],
  [1, 1, 4, -5, -7, -6, 9, 10, 11],
  [12, -8, 6, 8, -7, 6, 5, 6, -4, 1, -3],
  [1, 1, 4, -6, 5, -6, 7, -9, -6, 8, 12, -11],
  [1, 1, 4, -6, 5, -6, 7, -9, -6, 8, 12, 11],
  [11, -12, 8, 10, -6, -6, 5, 6, 1, -7, -2, 1, -3],
  [1, 1, 4, -6, 5, -6, 7, 6, -10, -8, 12, -11],
  [11, -10, -9, 6, -7, 6, 5, 6, 1, -7, -2, 1, -3],
  [1, 1, 4, -6, 5, -4, -4, -8, -6, -9, -8, -12],
  [-11, -10, 8, 7, -5, 6, -3, -3, 1, -3],
  [11, -9, 8, 10, -6, 7, -5, 6, -3, -3, 1, -3],
  [],
  [-11, -10, -9, -8, 6, 9, 7, 5, 6, 3, -7, -2],
  [11, -8, 12, 6, 5, 3, 4, 1, 2]]

theorem Wl_idx : ∀ w ∈ Wl, ∀ l ∈ w, letterIdx l < 12 := by decide +kernel

theorem Wl_perm : ∀ j : Fin 31, evalWord pPerm (Wl.getD j.1 []) =
    ((LyA11.repA j : alternatingGroup (Fin 11)) : Perm (Fin 11)) := by decide +kernel

theorem wit0 (j : Fin 31) : evalWord cStar (Wl.getD j.1 []) ∈ commutatorSet J := by
  fin_cases j
  · exact wit_1_0
  · exact wit_2_0
  · exact wit_3_0
  · exact wit_4_0
  · exact wit_5_0
  · exact wit_6_0
  · exact wit_7_0
  · exact wit_8_0
  · exact wit_9_0
  · exact wit_10_0
  · exact wit_11_0
  · exact wit_12_0
  · exact wit_13_0
  · exact wit_14_0
  · exact wit_15_0
  · exact wit_16_0
  · exact wit_17_0
  · exact wit_18_0
  · exact wit_19_0
  · exact wit_20_0
  · exact wit_21_0
  · exact wit_22_0
  · exact wit_23_0
  · exact wit_24_0
  · exact wit_25_0
  · exact wit_26_0
  · exact wit_27_0
  · exact wit_28_0
  · exact wit_29_0
  · exact wit_30_0
  · exact wit_31_0

theorem wit1 (j : Fin 31) : evalWord cStar (Wl.getD j.1 []) * lyz ∈ commutatorSet J := by
  fin_cases j
  · exact wit_1_1
  · exact wit_2_1
  · exact wit_3_1
  · exact wit_4_1
  · exact wit_5_1
  · exact wit_6_1
  · exact wit_7_1
  · exact wit_8_1
  · exact wit_9_1
  · exact wit_10_1
  · exact wit_11_1
  · exact wit_12_1
  · exact wit_13_1
  · exact wit_14_1
  · exact wit_15_1
  · exact wit_16_1
  · exact wit_17_1
  · exact wit_18_1
  · exact wit_19_1
  · exact wit_20_1
  · exact wit_21_1
  · exact wit_22_1
  · exact wit_23_1
  · exact wit_24_1
  · exact wit_25_1
  · exact wit_26_1
  · exact wit_27_1
  · exact wit_28_1
  · exact wit_29_1
  · exact wit_30_1
  · exact wit_31_1

@[expose] noncomputable def aC (j : Fin 31) : lyC :=
  ⟨evalWord cStar (Wl.getD j.1 []), evalWord_mem (fun l _ => cStar_mem _)⟩

theorem imgC_aC (j : Fin 31) :
    imgC (aC j) = ((LyA11.repA j : alternatingGroup (Fin 11)) : Perm (Fin 11)) := by
  have h1 : aC j = evalWord (fun i => (⟨cStar i, cStar_mem i⟩ : lyC)) (Wl.getD j.1 []) := by
    apply Subtype.ext
    have := map_evalWord lyC.subtype (fun i => (⟨cStar i, cStar_mem i⟩ : lyC)) (Wl.getD j.1 [])
    simpa [aC] using this.symm
  rw [h1, map_evalWord, ← Wl_perm j]
  apply evalWord_congr
  intro l hl
  have hw : Wl.getD j.1 [] ∈ Wl := by
    have : j.1 < Wl.length := by
      have : Wl.length = 31 := by decide
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    exact List.getElem_mem this
  exact imgC_cStar (Wl_idx _ hw l hl)

theorem all_comm_lyC (g : lyC) : (g : J) ∈ commutatorSet J := by
  have hσ : imgC g ∈ alternatingGroup (Fin 11) := by
    rw [imgC_apply]; exact (lyCoverEquiv _).2
  obtain ⟨j, hj⟩ := LyA11.cover_A11 ⟨imgC g, hσ⟩
  obtain ⟨t, ht⟩ := isConj_iff.1 hj
  obtain ⟨c, hc⟩ : ∃ c : lyC, imgC c = (t : Perm (Fin 11)) := by
    obtain ⟨q, hq⟩ := lyCoverEquiv.surjective t
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨c, by rw [imgC_apply, hq]⟩
  have himg : imgC (c * aC j * c⁻¹) = imgC g := by
    rw [map_mul, map_mul, map_inv, hc, imgC_aC]
    have := congrArg Subtype.val ht
    simpa using this
  have hker : g⁻¹ * (c * aC j * c⁻¹) ∈ zGroup := by
    rw [← imgC_eq_one_iff, map_mul, map_inv, himg, inv_mul_cancel]
  rw [mem_zGroup] at hker
  rcases hker with h | h
  · have hg : g = c * aC j * c⁻¹ := by
      rw [inv_mul_eq_one] at h; exact h
    have e : (g : J) = (c : J) * evalWord cStar (Wl.getD j.1 []) * (c : J)⁻¹ := by
      have := congrArg Subtype.val hg
      simpa [aC] using this
    rw [e]
    exact commutatorSet_conj_mem (wit0 j) (c : J)
  · have hg : g = c * (aC j * zC) * c⁻¹ := by
      have h2 : c * aC j * c⁻¹ = g * zC := by
        rw [inv_mul_eq_iff_eq_mul] at h; exact h
      have hz : zC ∈ Subgroup.center lyC := zC_mem_center
      have h3 : c * (aC j * zC) * c⁻¹ = c * aC j * c⁻¹ * zC := by
        have hcomm : zC * c⁻¹ = c⁻¹ * zC := (Subgroup.mem_center_iff.1 hz c⁻¹).symm
        calc c * (aC j * zC) * c⁻¹ = c * aC j * (zC * c⁻¹) := by simp only [mul_assoc]
          _ = c * aC j * (c⁻¹ * zC) := by rw [hcomm]
          _ = c * aC j * c⁻¹ * zC := by simp only [mul_assoc]
      have hzz : zC * zC = 1 := by
        have := pow_orderOf_eq_one zC
        rw [orderOf_zC] at this
        simpa [pow_two] using this
      rw [h3, h2, mul_assoc, hzz, mul_one]
    have e : (g : J) = (c : J) * (evalWord cStar (Wl.getD j.1 []) * lyz) * (c : J)⁻¹ := by
      have := congrArg Subtype.val hg
      simpa [aC, zC] using this
    rw [e]
    exact commutatorSet_conj_mem (wit1 j) (c : J)

/-- **`heven`**: every `g ∈ C(lyz)` is a commutator in `J`. -/
theorem heven_all : ∀ g ∈ Subgroup.centralizer ({lyz} : Set J), g ∈ commutatorSet J := by
  intro g hg
  have hl : g ∈ lyC := by
    rw [(full_involution_centralizer).1]; exact hg
  exact all_comm_lyC ⟨g, hl⟩

end CFSG.LeanEval.Ore.LyEven

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

/-- every `g ∈ C(lyz)` (= 2.A11) with `lyz ∈ ⟨g⟩` is a commutator in `J`; in fact all of `C(lyz)` is -/
theorem heven : ∀ g ∈ Subgroup.centralizer ({lyz} : Set J), lyz ∈ Subgroup.zpowers g →
    g ∈ commutatorSet J := fun g hg _ => LyEven.heven_all g hg

end CFSG.LeanEval.Ore.LyR3
