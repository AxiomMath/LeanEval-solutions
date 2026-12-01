module

public import LeanEval.Ore.Sporadic.HNCls.Interface
public import LeanEval.Ore.Sporadic.HND.Transport

/-!
# HN: generic glue for the scan-based centraliser bounds (`hcent_25a`, `hcent_25b`)

* `cent_le_of_ncard`: a bound `#{x ∈ PH | x σ = σ x} ≤ c` for `σ = h⁻¹ g h` bounds `|C_PH(g)|`;
* `cent_pow_le`: `|C(g^k)| ≤ |C(g)|` when `g ∈ ⟨g^k⟩` (twin classes `g^k`, `k` coprime to `ord g`).
-/

public section

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls CFSG.LeanEval.Ore.HND

theorem ncard_cent_eq (g' : PH) :
    ({x : Equiv.Perm X | x ∈ PH ∧ x * (g' : Equiv.Perm X) = (g' : Equiv.Perm X) * x}).ncard
      = Nat.card (Subgroup.centralizer ({g'} : Set PH)) := by
  have hinj : Function.Injective (fun y : PH => (y : Equiv.Perm X)) := Subtype.val_injective
  have himg : ({x : Equiv.Perm X | x ∈ PH ∧ x * (g' : Equiv.Perm X) = (g' : Equiv.Perm X) * x})
      = (fun y : PH => (y : Equiv.Perm X)) '' ((Subgroup.centralizer ({g'} : Set PH) : Set PH)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      exact Subtype.ext (by simpa using h.symm)
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      have := congrArg Subtype.val hy
      simpa using this.symm
  rw [himg, Set.ncard_image_of_injective _ hinj]
  exact (Nat.card_coe_set_eq _).symm

theorem cent_le_of_ncard {g h : PH} {c : ℕ}
    (hs : ({x : Equiv.Perm X | x ∈ PH ∧ x * ((h⁻¹ * g * h : PH) : Equiv.Perm X)
      = ((h⁻¹ * g * h : PH) : Equiv.Perm X) * x}).ncard ≤ c) :
    Nat.card (Subgroup.centralizer ({g} : Set PH)) ≤ c := by
  rw [ncard_cent_eq] at hs
  have h2 := card_centralizer_equiv' (MulAut.conj h⁻¹) g
  have e2 : (MulAut.conj h⁻¹) g = h⁻¹ * g * h := by simp [MulAut.conj_apply]
  rw [e2] at h2
  rw [h2]; exact hs

theorem cent_pow_le {G : Type*} [Group G] [Finite G] (g : G) (n k m : ℕ) (hn : g ^ n = 1)
    (hkm : n ∣ k * m - 1) (hk : 1 ≤ k * m) :
    Nat.card (Subgroup.centralizer ({g ^ k} : Set G)) ≤ Nat.card (Subgroup.centralizer ({g} : Set G)) := by
  apply Nat.card_mono (Set.toFinite _)
  intro x hx
  have hx' : x * g ^ k = g ^ k * x := by
    simpa [Subgroup.mem_centralizer_iff, eq_comm] using hx
  have hg : g = (g ^ k) ^ m := by
    obtain ⟨t, ht⟩ := hkm
    have : k * m = 1 + n * t := by omega
    rw [← pow_mul, this, pow_add, pow_one, pow_mul, hn, one_pow, mul_one]
  have hc : x * (g ^ k) ^ m = (g ^ k) ^ m * x := by
    have := (Commute.pow_right (show Commute x (g ^ k) from hx') m)
    exact this
  rw [← hg] at hc
  simpa [Subgroup.mem_centralizer_iff, eq_comm] using hc

theorem wordPH_rep_pow (i : Fin 54) : wordPH (repW i) = wordPH (rwBase i) ^ rwK i := by
  apply Subtype.ext
  rw [coe_wordPH, repW, wordPerm_replicate]
  rfl

theorem rwBase_46 : rwBase ⟨46, by decide⟩ = rwBase ⟨45, by decide⟩ := by decide +kernel
theorem rwK_45 : rwK ⟨45, by decide⟩ = 1 := by decide +kernel
theorem rwK_46 : rwK ⟨46, by decide⟩ = 2 := by decide +kernel
theorem ordTabC_45 : ordTabC ⟨45, by decide⟩ = 25 := by decide +kernel
theorem viaBase_45 : viaBase ⟨45, by decide⟩ = true := by decide +kernel
theorem cTab_46 : cTab ⟨46, by decide⟩ = 25 := by decide +kernel
theorem cTab_45 : cTab ⟨45, by decide⟩ = 25 := by decide +kernel

theorem pow25_45 : (wordPH (rwBase ⟨45, by decide⟩)) ^ 25 = 1 := by
  have h := hbaseord_all ⟨45, by decide⟩ viaBase_45
  rw [ordTabC_45] at h
  apply Subtype.ext
  simpa [coe_wordPH] using h

/-- `25b = 25a²` generates the same cyclic group: `|C(25b)| ≤ 25` from `|C(25a)| ≤ 25` -/
theorem cent_25b_of_25a
    (h : Nat.card (Subgroup.centralizer ({wordPH (repW ⟨45, by decide⟩)} : Set PH)) ≤ 25) :
    Nat.card (Subgroup.centralizer ({wordPH (repW ⟨46, by decide⟩)} : Set PH)) ≤ 25 := by
  have e45 : wordPH (repW ⟨45, by decide⟩) = wordPH (rwBase ⟨45, by decide⟩) := by
    rw [wordPH_rep_pow, rwK_45, pow_one]
  have e46 : wordPH (repW ⟨46, by decide⟩) = wordPH (rwBase ⟨45, by decide⟩) ^ 2 := by
    rw [wordPH_rep_pow, rwK_46, rwBase_46]
  rw [e46]
  rw [e45] at h
  exact (cent_pow_le (wordPH (rwBase ⟨45, by decide⟩)) 25 2 13 pow25_45 (by norm_num) (by norm_num)).trans h

end CFSG.LeanEval.Ore.HNW
