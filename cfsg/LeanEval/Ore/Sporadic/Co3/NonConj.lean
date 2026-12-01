module

public import LeanEval.Ore.Sporadic.Co3.ClassGlue

/-!
# Co3: non-conjugacy from fixed point counts of powers
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

open CFSG.Certificates CFSG.Sporadic.Schreier.Co3

/-- Number of fixed points of the permutation coded by `x`. -/
@[expose] noncomputable def fixcnt (x : ℕ) : ℕ :=
  ((List.finRange 276).filter fun y => dg x y.val == y.val).length

/-- Fixed point counts of `g, g², …, g³⁰` for the permutation coded by `cg`. -/
@[expose] noncomputable def fixvec (cg : ℕ) : List ℕ :=
  (List.range 30).map fun k => fixcnt (pwN cg (k + 1))

theorem fixcnt_eq {x : ℕ} {σ : P} (h : PR x σ) :
    fixcnt x = (Finset.univ.filter fun y : Fin 276 => σ y = y).card := by
  unfold fixcnt
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 276).filter _)]
  congr 1
  ext y
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Finset.mem_filter,
    Finset.mem_univ, beq_iff_eq]
  rw [dg_pr h y.2]
  simp [app, Fin.ext_iff]

theorem fixcard_conj {g g2 y : P} (h : y * g * y⁻¹ = g2) (e : ℕ) :
    (Finset.univ.filter fun z : Fin 276 => (g ^ e) z = z).card =
      (Finset.univ.filter fun z : Fin 276 => (g2 ^ e) z = z).card := by
  have hy : g2 ^ e = y * g ^ e * y⁻¹ := by
    rw [← h, conj_pow]
  apply Finset.card_bij (fun a _ => y a)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [hy]
    simp [Equiv.Perm.mul_apply, ha]
  · intro a _ b _ hab
    exact y.injective hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨y⁻¹ b, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hy] at hb
    have := congrArg (fun z => y⁻¹ z) hb
    simpa [Equiv.Perm.mul_apply] using this

theorem fixvec_eq_of_conj {g g2 y : P} {cg cg2 : ℕ} (hg : PR cg g) (hg2 : PR cg2 g2)
    (h : y * g * y⁻¹ = g2) : fixvec cg = fixvec cg2 := by
  unfold fixvec
  apply List.map_congr_left
  intro k _
  rw [fixcnt_eq (pwN_pr hg (k + 1)), fixcnt_eq (pwN_pr hg2 (k + 1))]
  exact fixcard_conj h (k + 1)

theorem not_conj_of_fixvec {WA WB WA2 WB2 : List ℕ}
    (h : fixvec (repC WA WB) ≠ fixvec (repC WA2 WB2)) :
    ¬ IsConj (⟨repP WA WB, repP_mem WA WB⟩ : co3P) ⟨repP WA2 WB2, repP_mem WA2 WB2⟩ := by
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  apply h
  refine fixvec_eq_of_conj (y := (c : P)) (repC_pr WA WB) (repC_pr WA2 WB2) ?_
  have h2 := congrArg Subtype.val hc
  simpa using h2

end CFSG.LeanEval.Ore.Co3S
