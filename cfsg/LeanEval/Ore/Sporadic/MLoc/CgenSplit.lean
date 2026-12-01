module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import CFSG.Monster.Existence.InvolutionClasses
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.MON5_7.ThreeB

/-!
# `CgenClassif` split into independent root lemmas

`CgCand g`: `g ∈ C(t)` (t = `tGmat`, 2A), no `Hmat`-conjugate, no good root, `g ≁ g t`: the
residual case of `H_Cgen'`. `cgenClassif_of_split` derives the order classification
(the body of `CgenClassif` in `MLoc/CgenDerive`) from the named pieces:

| piece | content | owner |
|---|---|---|
| `CgL0` | `|C(t)| = 2 |B|` | c5111ca2 |
| `CgL2` | no candidate has 2-power order (Sylow 2 ⊆ Hmat) | 0ed220d5 |
| `CgL3root` | order-3 elements of `C(t)` are 3A or 3B (`tbw`) | c5111ca2 |
| `CgL3B` | a candidate with a 3B root has order 27 or 54 | dbec1ebe (M-3B) |
| `CgL5B` | a candidate with a non-5A order-5 root and `3, 7, 11 ∤ o` has order 25 or 50 | a6893378 (M-5B) |
| `CgL7`, `CgL11` | no candidate has order divisible by 7, 11 | c5111ca2 |
| `CgLp p S` | `p ∣ o` forces `o ∈ S` (p = 13, 17, 19, 23, 31, 47) | c5111ca2 |

Numerics: `numerics/m3b/cgen3.g`, `cgen4.g` (branch s-M-3Bres).
-/

@[expose] public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open

/-- the residual candidates of `H_Cgen'` -/
def CgCand (g : Gmat) : Prop :=
  g ∈ Subgroup.centralizer ({tGmat} : Set Gmat) ∧ (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) ∧
    ¬ GoodRoot g ∧ ¬ IsConj g (g * tGmat)

def CgL0 : Prop := Nat.card (Subgroup.centralizer ({tGmat} : Set Gmat)) = 2 * monsterBabyOrder

def CgL2 : Prop := ∀ g, CgCand g → ∀ k : ℕ, orderOf g ≠ 2 ^ k

def CgL3root : Prop := ∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 3 →
  IsConj t3A y ∨ IsConj CFSG.AGLEmbedding.Norton.MON5_7.tbw y

def CgL3B : Prop := ∀ g, CgCand g → ∀ y ∈ Subgroup.zpowers g, orderOf y = 3 →
  IsConj CFSG.AGLEmbedding.Norton.MON5_7.tbw y → orderOf g = 27 ∨ orderOf g = 54

/-- the 5B-root case; 3B-rooted candidates (e.g. 15c, 30f) were already sent to `CgL3B`, and
7, 11 are excluded, so `3, 7, 11 ∤ o` may be assumed -/
def CgL5B : Prop := ∀ g, CgCand g → ¬ 3 ∣ orderOf g → ¬ 7 ∣ orderOf g → ¬ 11 ∣ orderOf g →
  ∀ y ∈ Subgroup.zpowers g, orderOf y = 5 → ¬ IsConj t5A y → orderOf g = 25 ∨ orderOf g = 50

def CgL7 : Prop := ∀ g, CgCand g → ¬ 7 ∣ orderOf g
def CgL11 : Prop := ∀ g, CgCand g → ¬ 11 ∣ orderOf g

/-- `p ∣ orderOf g` forces `orderOf g ∈ S` -/
def CgLp (p : ℕ) (S : Finset ℕ) : Prop := ∀ g, CgCand g → p ∣ orderOf g → orderOf g ∈ S

theorem root_spec {g : Gmat} {p : ℕ} (hp : p.Prime) (h : p ∣ orderOf g) :
    g ^ (orderOf g / p) ∈ Subgroup.zpowers g ∧ orderOf (g ^ (orderOf g / p)) = p ∧
      g ^ (orderOf g / p) ≠ 1 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have ho := orderOf_pow_orderOf_div (orderOf_pos g).ne' h
  refine ⟨Subgroup.npow_mem_zpowers _ _, ho, fun h1 => ?_⟩
  rw [h1, orderOf_one] at ho
  exact hp.one_lt.ne ho

theorem coprime_of_not_dvd {o p : ℕ} (hp : p.Prime) (h : ¬ p ∣ o) : Nat.Coprime o p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm

/-- **`CgenClassif` from the split.** -/
theorem cgenClassif_of_split (h0 : CgL0) (h2 : CgL2) (h3r : CgL3root) (h3B : CgL3B)
    (h5B : CgL5B) (h7 : CgL7) (h11 : CgL11) (h13 : CgLp 13 {13, 26, 104})
    (h17 : CgLp 17 {17, 34}) (h19 : CgLp 19 {19, 38}) (h23 : CgLp 23 ∅) (h31 : CgLp 31 {31, 62})
    (h47 : CgLp 47 {47, 94}) :
    ∀ g ∈ Subgroup.centralizer ({tGmat} : Set Gmat), (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) →
      ¬ GoodRoot g → ¬ IsConj g (g * tGmat) →
      orderOf g ∈ ({13, 17, 19, 25, 26, 27, 31, 34, 38, 47, 50, 54, 62, 94, 104} : Finset ℕ) := by
  intro g hg hn hgr hc
  have hC : CgCand g := ⟨hg, hn, hgr, hc⟩
  have hdvd : orderOf g ∣ 2 ^ 42 * (3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47) := by
    have := Subgroup.orderOf_dvd_natCard _ hg
    rw [h0] at this
    have e : 2 * monsterBabyOrder =
        2 ^ 42 * (3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47) := by
      norm_num [monsterBabyOrder]
    rwa [e] at this
  by_cases d3 : 3 ∣ orderOf g
  · obtain ⟨hm, ho, h1⟩ := root_spec Nat.prime_three d3
    rcases h3r _ (Subgroup.pow_mem _ hg _) ho with h | h
    · exact absurd ⟨_, hm, h1, Or.inl h⟩ hgr
    · rcases h3B g hC _ hm ho h with e | e <;> rw [e] <;> decide
  have d7 := h7 g hC
  have d11 := h11 g hC
  by_cases d5 : 5 ∣ orderOf g
  · obtain ⟨hm, ho, h1⟩ := root_spec (by norm_num : (5 : ℕ).Prime) d5
    by_cases h : IsConj t5A (g ^ (orderOf g / 5))
    · exact absurd ⟨_, hm, h1, Or.inr (Or.inr (Or.inl h))⟩ hgr
    · rcases h5B g hC d3 d7 d11 _ hm ho h with e | e <;> rw [e] <;> decide
  have sub : ∀ (p : ℕ) (S : Finset ℕ), S ⊆ ({13, 17, 19, 25, 26, 27, 31, 34, 38, 47, 50, 54, 62, 94,
      104} : Finset ℕ) → CgLp p S → p ∣ orderOf g → orderOf g ∈ ({13, 17, 19, 25, 26, 27, 31, 34,
      38, 47, 50, 54, 62, 94, 104} : Finset ℕ) := fun p S hS hp hd => hS (hp g hC hd)
  by_cases d13 : 13 ∣ orderOf g
  · exact sub 13 _ (by decide) h13 d13
  by_cases d17 : 17 ∣ orderOf g
  · exact sub 17 _ (by decide) h17 d17
  by_cases d19 : 19 ∣ orderOf g
  · exact sub 19 _ (by decide) h19 d19
  by_cases d23 : 23 ∣ orderOf g
  · exact sub 23 _ (by decide) h23 d23
  by_cases d31 : 31 ∣ orderOf g
  · exact sub 31 _ (by decide) h31 d31
  by_cases d47 : 47 ∣ orderOf g
  · exact sub 47 _ (by decide) h47 d47
  exfalso
  have hcop : Nat.Coprime (orderOf g) (3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47) := by
    have c := fun p (hp : p.Prime) (h : ¬ p ∣ orderOf g) => coprime_of_not_dvd hp h
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact Nat.Coprime.pow_right _ (c 3 Nat.prime_three d3)
    · exact Nat.Coprime.pow_right _ (c 5 (by norm_num) d5)
    · exact Nat.Coprime.pow_right _ (c 7 (by norm_num) d7)
    · exact c 11 (by norm_num) d11
    · exact c 13 (by norm_num) d13
    · exact c 17 (by norm_num) d17
    · exact c 19 (by norm_num) d19
    · exact c 23 (by norm_num) d23
    · exact c 31 (by norm_num) d31
    · exact c 47 (by norm_num) d47
  have h2k : orderOf g ∣ 2 ^ 42 := hcop.dvd_of_dvd_mul_right hdvd
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2k
  exact h2 g hC k hk

end CFSG.LeanEval.Ore.M
