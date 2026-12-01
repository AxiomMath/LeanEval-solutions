module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlue

/-!
# Fi22: non-conjugacy from fixed-point counts of powers
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000

open CFSG.Certificates CFSG.Monster.B.Fischer CFSG.KS CFSG.KS.Raw CFSG.KC.Enum
  CertificateChecks.KernelSpor

/-- Number of fixed points of a permutation. -/
@[expose] noncomputable def fixc (σ : P) : ℕ :=
  ((List.range 3510).filter fun y => app σ y == y).length

/-- Fixed point counts of the powers `1, …, 30` from the packed code. -/
@[expose] noncomputable def fvecC (cg : ℕ) : List ℕ :=
  (pwl2 cg cg 30).map fun pr => ((List.range 3510).filter fun y => dg pr.1 y == y).length

theorem pwl2_map {g : P} {cg : ℕ} (h : PR cg g) (f : ℕ → ℕ) (hf : ∀ c σ, PR c σ → f c = fixc σ) :
    ∀ n, (pwl2 cg cg n).map (fun pr => f pr.1) = (List.range' 1 n).map fun e => fixc (g ^ e) := by
  intro n
  induction n with
  | zero => simp [pwl2]
  | succ n ih =>
    have hl := (pwl2_pr h h (n + 1)).1.1
    have hlast : (pwl2 cg cg (n + 1)).getLastD (idC, idC) =
        (mc cg ((pwl2 cg cg n).getLastD (idC, idC)).1,
          mc cg ((pwl2 cg cg n).getLastD (idC, idC)).2) := by
      rw [pwl2, List.getLastD_concat]
    rw [hlast] at hl
    rw [pwl2, List.map_append, ih, List.range'_concat]
    simp only [List.map_append, List.map_cons, List.map_nil, Nat.one_mul, Nat.add_comm 1 n]
    rw [hf _ _ hl]

theorem fvecC_eq {g : P} {cg : ℕ} (h : PR cg g) :
    fvecC cg = (List.range' 1 30).map fun e => fixc (g ^ e) := by
  have := pwl2_map h (fun c => ((List.range 3510).filter fun y => dg c y == y).length) (by
    intro c σ hσ
    unfold fixc
    congr 1
    apply List.filter_congr
    intro y hy
    rw [dg_pr hσ (List.mem_range.1 hy)]) 30
  exact this

theorem fixc_conj (c σ : P) : fixc (c * σ * c⁻¹) = fixc σ := by
  unfold fixc
  have hfilt : ∀ τ : P, ((List.range 3510).filter fun y => app τ y == y).length =
      ((Finset.range 3510).filter fun y => app τ y = y).card := by
    intro τ
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1
    ext y
    simp
  rw [hfilt, hfilt]
  apply Finset.card_bij (fun y _ => app c⁻¹ y)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
    refine ⟨app_lt _ hy.1, ?_⟩
    have := hy.2
    simp only [app_mul] at this
    have h2 := congrArg (app c⁻¹) this
    rwa [app_inv_app] at h2
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    exact app_inj c⁻¹ ha.1 hb.1 hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨app c b, ?_, app_inv_app c b⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨app_lt _ hb.1, ?_⟩
    simp only [app_mul]
    rw [app_inv_app, hb.2]

theorem not_conj_of_fvec {a b : fi22P} {cga cgb : ℕ} (ha : PR cga a.1) (hb : PR cgb b.1)
    (h : fvecC cga ≠ fvecC cgb) : ¬ IsConj a b := by
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  apply h
  rw [fvecC_eq ha, fvecC_eq hb]
  have h2 := congrArg Subtype.val hc
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h2
  apply List.map_congr_left
  intro e _
  rw [← h2, show ((c : P) * a.1 * (c : P)⁻¹) ^ e = (c : P) * a.1 ^ e * (c : P)⁻¹ from by
    rw [conj_pow]]
  exact (fixc_conj _ _).symm

theorem repC_of_classOK3 {WA WB : List ℕ} {ord cg : ℕ} {GPc : List ℕ}
    {FXc : List (ℕ × List ℕ)} {A : List (List ℕ)} {bound : ℕ}
    (h : classOK3 WA WB ord cg GPc FXc A bound = true) : repC WA WB = cg := by
  unfold classOK3 classOK2 hdrB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

end CFSG.LeanEval.Ore.Fi22S
