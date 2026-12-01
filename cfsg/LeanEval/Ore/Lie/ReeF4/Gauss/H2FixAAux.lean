module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Defs

/-!
# Auxiliary facts for `ree4_fixA` (P3): `w₀² = 1`, torus and `U_A` normalise `radA`/`negA`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee

theorem longWord_sq : (coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord *
    (coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord = 1 := by
  refine ext_single fun i => ?_
  have h := wordProd_longWord_smul ReeTag.F4 ⟨Pi.single i 1, isRoot_single _ i⟩
  have h' : (coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord •
      (Pi.single i 1 : Fin ReeTag.F4.tag.rank → ℤ) = -Pi.single i 1 := congrArg Subtype.val h
  rw [mul_smul, h', smul_neg, h', neg_neg, one_smul]

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem reeLongRep_mul_self :
    reeLongRep ReeTag.F4 K m * reeLongRep ReeTag.F4 K m = 1 := by
  haveI : CharP K 2 := ‹CharP K ReeTag.F4.prime›
  refine Subtype.ext ?_
  change nrep ReeTag.F4.tag K _ * nrep ReeTag.F4.tag K _ = 1
  rw [← nrep_mul_charTwo, longWord_sq, nrep_one]

theorem reeLongRep_inv : (reeLongRep ReeTag.F4 K m)⁻¹ = reeLongRep ReeTag.F4 K m :=
  inv_eq_of_mul_eq_one_right reeLongRep_mul_self

theorem reeLongRep_conj_torus {h : reeFixed ReeTag.F4 K m} (hh : h ∈ reeTorusPart ReeTag.F4 K m) :
    reeLongRep ReeTag.F4 K m * h * reeLongRep ReeTag.F4 K m = h⁻¹ := by
  have hw : ∀ α : Root ReeTag.F4.tag,
      ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord • α).1 = -α.1 := fun α =>
    congrArg Subtype.val (wordProd_longWord_smul ReeTag.F4 α)
  have h1 := nrep_conj_of_mem_H hw hh
  have e : ((reeLongRep ReeTag.F4 K m : adjointGroup ReeTag.F4.tag K))⁻¹ =
      reeLongRep ReeTag.F4 K m := congrArg Subtype.val (reeLongRep_inv (m := m) (K := K))
  have h2 : nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) =
      (reeLongRep ReeTag.F4 K m : adjointGroup ReeTag.F4.tag K) := rfl
  rw [h2, e] at h1
  exact Subtype.ext h1

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem torus_conj_radA {h q : reeFixed ReeTag.F4 K m} (hh : h ∈ reeTorusPart ReeTag.F4 K m)
    (hq : q ∈ radA hK) : h * q * h⁻¹ ∈ radA hK := by
  obtain ⟨e, he, -⟩ := uc_conj_torus (m := m) (K := K) hK
  obtain ⟨u, v, huv⟩ := he h hh
  obtain ⟨x, rfl, hx⟩ := hq
  exact ⟨_, huv x, by simp [hx]⟩

theorem negA_le_V : negA hK (m := m) ≤ reeF4V m K :=
  Subgroup.map_mono (radA_le_unip hK)

theorem mem_negA_iff {n : reeFixed ReeTag.F4 K m} :
    n ∈ negA hK (m := m) ↔ ∃ q ∈ radA hK, n = reeLongRep ReeTag.F4 K m * q *
      (reeLongRep ReeTag.F4 K m)⁻¹ := by
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩

theorem torus_conj_negA {h n : reeFixed ReeTag.F4 K m} (hh : h ∈ reeTorusPart ReeTag.F4 K m)
    (hn : n ∈ negA hK (m := m)) : h * n * h⁻¹ ∈ negA hK (m := m) := by
  obtain ⟨q, hq, rfl⟩ := (mem_negA_iff hK).1 hn
  have hw := reeLongRep_conj_torus hh
  have hwi : (reeLongRep ReeTag.F4 K m)⁻¹ = reeLongRep ReeTag.F4 K m := reeLongRep_inv
  refine (mem_negA_iff hK).2 ⟨h⁻¹ * q * h, ?_, ?_⟩
  · simpa using torus_conj_radA hK (inv_mem hh) hq
  · generalize reeLongRep ReeTag.F4 K m = w at hw hwi ⊢
    have h1 : h * w = w * h⁻¹ := by
      have : h * w = w⁻¹ * (w * h * w) := by group
      rw [this, hw, hwi]
    have h2 : w⁻¹ * h⁻¹ = h * w⁻¹ := by
      rw [← mul_inv_rev, h1, mul_inv_rev, inv_inv]
    calc h * (w * q * w⁻¹) * h⁻¹ = (h * w) * q * (w⁻¹ * h⁻¹) := by group
      _ = _ := by rw [h1, h2]; group

theorem reeUA_eq_conj (a : K) : reeUA hK a = reeLongRep ReeTag.F4 K m * reeF4Y hK a *
    (reeLongRep ReeTag.F4 K m)⁻¹ := by
  have hw : reeLongRep ReeTag.F4 K m * reeLongRep ReeTag.F4 K m = 1 := reeLongRep_mul_self
  have hwi : (reeLongRep ReeTag.F4 K m)⁻¹ = reeLongRep ReeTag.F4 K m := reeLongRep_inv
  unfold reeF4Y reeUA
  rw [hwi]
  calc _ = (reeLongRep ReeTag.F4 K m * reeLongRep ReeTag.F4 K m) * ucElt hK (Pi.single 0 a) *
        (reeLongRep ReeTag.F4 K m * reeLongRep ReeTag.F4 K m) := by rw [hw]; group
    _ = _ := by group

theorem UA_conj_negA {n : reeFixed ReeTag.F4 K m} (a : K) (hn : n ∈ negA hK (m := m)) :
    reeUA hK a * n * (reeUA hK a)⁻¹ ∈ negA hK (m := m) := by
  obtain ⟨q, hq, rfl⟩ := (mem_negA_iff hK).1 hn
  refine (mem_negA_iff hK).2 ⟨_, radA_conj_Y hK a hq, ?_⟩
  rw [reeUA_eq_conj hK a]
  group

theorem hasC0_mul_UA {q : reeFixed ReeTag.F4 K m} (hq : q ∈ radA hK) (a b c : K) :
    HasC0 hK (q * reeUA hK a * reeUA hK b * (reeUA hK c)⁻¹) (a + b + c) := by
  obtain ⟨z, rfl, hz⟩ := hq
  obtain ⟨w, hw, hcw⟩ := exists_inv_coord hK (Pi.single 0 c : Fin 12 → K)
  have hw0 : w 0 = c := by
    have := congrFun hcw 0
    rw [ree4_c0_mul] at this
    simp at this
    exact (char2_eq_of_add_zero hK this).symm
  refine ⟨mulCoord m (mulCoord m (mulCoord m z (Pi.single 0 a)) (Pi.single 0 b)) w, ?_, ?_⟩
  · unfold reeUA; rw [← hw, ucElt_mul, ucElt_mul, ucElt_mul]
  · rw [ree4_c0_mul, ree4_c0_mul, ree4_c0_mul, hz, hw0]; simp

end CFSG.LeanEval.Ore
