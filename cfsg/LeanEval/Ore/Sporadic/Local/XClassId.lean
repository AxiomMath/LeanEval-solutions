module

public import LeanEval.Ore.Sporadic.Local.XClassTab
import Mathlib.Tactic.Group

/-!
# Route R3 (ii), the coset `E` itself

A pair `x, y` with `[x, y] ∈ E` (supplied by the quotient map) and rank-22 sweep gives, for every
`w ∈ E`, one of `w`, `w z` as a commutator; the `Z`-step with `c = 1` (`f` = the basis, `u` its dual)
and the witnesses `1`, `z = [s_i, s_j]` gives all of `E` (`id_covered_tab`).
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local.XCalc

variable {G : Type*} [Group G] {n m : ℕ}

theorem XData.id_covered (D : XData G n m) (x y : SW m) (pre : Fin n → (ℕ × Bool) × (ℕ × Bool))
    (hpre : ∀ j : Fin n, (D.WtN x y (pre j).1 (pre j).2).1 = 2 ^ (j : ℕ))
    (hc0 : D.eval (XData.wordC x y) ∈ D.E)
    (gi gj : Fin n) (hgij : D.g gi gj = true)
    (uN : Fin n → ℕ × Bool)
    (hdual : ∀ i j : Fin n, D.commN (2 ^ (i : ℕ), false) (uN j) = (0, decide (j = i)))
    (aRed : Fin n → Fin n → Bool)
    (hred : ∀ j : Fin n, 2 ^ (j : ℕ) = (D.uprodN uN (aRed j)).1) :
    ∀ v ∈ D.E, v ∈ commutatorSet G := by
  set Z : Subgroup G := Subgroup.zpowers D.z with hZdef
  have hzZ : D.z ∈ Z := Subgroup.mem_zpowers _
  have hZ2 : ∀ z' ∈ Z, z' = 1 ∨ z' = D.z := by
    intro z' hz'
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz'
    have h2 : D.z ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact D.hz2
    rw [zpow_eq_zpow_emod t h2]
    rcases Int.emod_two_eq_zero_or_one t with h | h
    · left; rw [h, zpow_zero]
    · right; rw [h, zpow_one]
  have hZE : Z ≤ D.E := (Subgroup.zpowers_le).2 D.hzE
  have hZc : ∀ z' ∈ Z, ∀ e ∈ D.E, z' * e = e * z' := by
    intro z' hz' e he
    obtain ⟨p, rfl⟩ := D.hnf e he
    rcases hZ2 z' hz' with rfl | rfl
    · simp
    · exact zb_comm_valN D.s D.z D.g D.q D.hz2 D.hzc D.hg D.hq true p
  have hzbZ : ∀ b, zb D.z b ∈ Z := D.zb_mem_zpowers
  have hval0 : ∀ p : ℕ × Bool, p.1 = 0 → D.val p ∈ Z := by
    intro p hp
    obtain ⟨a, b⟩ := p
    simp only at hp; subst hp
    rw [D.val_zero]; exact hzbZ b
  have hab : ∀ a ∈ D.E, ∀ b ∈ D.E, a * b * a⁻¹ * b⁻¹ ∈ Z := by
    intro a ha b hb
    obtain ⟨p, rfl⟩ := D.hnf a ha
    obtain ⟨p', rfl⟩ := D.hnf b hb
    rw [show valN D.s D.z p = D.val p from rfl, show valN D.s D.z p' = D.val p' from rfl,
      D.val_comm]
    exact hval0 _ (D.commN_fst p p')
  have hconjE : ∀ w : SW m, ∀ e ∈ D.E, D.eval w * e * (D.eval w)⁻¹ ∈ D.E := by
    intro w e he
    obtain ⟨p, rfl⟩ := D.hnf e he
    rw [show valN D.s D.z p = D.val p from rfl, D.val_actSW]; exact D.val_mem _
  set xs := D.eval x
  set ys := D.eval y
  set c := D.eval (XData.wordC x y) with hc
  have hcxy : c = xs * ys * xs⁻¹ * ys⁻¹ := D.eval_wordC x y
  let S : Set G := Set.range D.s ∪ {D.z}
  have hS : D.E = Subgroup.closure S := by
    refine le_antisymm (fun e he => ?_) ((Subgroup.closure_le _).2 ?_)
    · obtain ⟨p, rfl⟩ := D.hnf e he
      refine Subgroup.mul_mem _ (prod_mem_E _ _ fun t ht => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
        split_ifs
        · exact Subgroup.subset_closure (Or.inl ⟨j, rfl⟩)
        · exact Subgroup.one_mem _
      · cases p.2
        · exact Subgroup.one_mem _
        · exact Subgroup.subset_closure (Or.inr rfl)
    · rintro t (⟨j, rfl⟩ | ht)
      · exact D.hsE j
      · rw [Set.mem_singleton_iff.1 ht]; exact D.hzE
  have hgen : ∀ t ∈ S, ∃ e₁ ∈ D.E, ∃ e₂ ∈ D.E, ∃ zz ∈ Z, Wt xs ys e₁ e₂ = t * zz := by
    rintro t (⟨j, rfl⟩ | ht)
    · refine ⟨D.val (pre j).1, D.val_mem _, D.val (pre j).2, D.val_mem _, _, hzbZ
        (xor (D.WtN x y (pre j).1 (pre j).2).2 false), ?_⟩
      rw [D.val_Wt, D.val_eq_of_fst (p' := (2 ^ (j : ℕ), false)) (hpre j), D.val_basis]
    · rw [Set.mem_singleton_iff.1 ht]
      exact ⟨1, D.E.one_mem, 1, D.E.one_mem, D.z, hzZ, by simp [Wt, D.hz2]⟩
  have hTV := two_var D.E Z hZE hZc hab xs ys (hconjE x) (hconjE y)
    (fun e he => by simpa [D.eval_invSW] using hconjE (XData.invSW y) e he) S hS hgen
  -- `hcov` for `c = 1`
  have hcov : ∀ w ∈ D.E, (1 : G) * w ∈ commutatorSet G ∨ (1 : G) * w * D.z ∈ commutatorSet G := by
    intro w hw
    have hv : c⁻¹ * w ∈ D.E := D.E.mul_mem (D.E.inv_mem hc0) hw
    obtain ⟨e₁, -, e₂, -, zz, hzz, he⟩ := hTV _ hv
    have hcw : w * zz ∈ commutatorSet G :=
      ⟨xs * e₁, ys * e₂, by rw [commutatorElement_def, he, ← hcxy]; group⟩
    rcases hZ2 zz hzz with rfl | rfl
    · left; simpa using hcw
    · right; simpa using hcw
  let f : Fin n → G := D.s
  let u : Fin n → G := fun j => D.val (uN j)
  have hdual' : ∀ i j, f i * u j * (f i)⁻¹ * (u j)⁻¹ = if j = i then D.z else 1 := by
    intro i j
    simp only [f, u]
    rw [← D.val_basis, D.val_comm, hdual, D.val_zero]
    by_cases h : j = i
    · subst h; simp [zb]
    · rw [if_neg h]; simp [zb, h]
  have hred' := red_of_gen D.E Z hZE hZc hab (c := 1) (fun e he => by simpa using he)
    (fun j => D.val_mem (uN j)) (fun j => by
      rw [show u j * u j = D.val (uN j) * D.val (uN j) from rfl, D.val_mul]
      exact hval0 _ (by simp [mulN])) S hS (by
      rintro t (⟨j, rfl⟩ | ht)
      · refine ⟨1, D.E.one_mem, aRed j, zb D.z (xor false (D.uprodN uN (aRed j)).2), hzbZ _, ?_⟩
        rw [← D.val_uprodN, ← D.val_basis,
          ← D.val_eq_of_fst (p := (2 ^ (j : ℕ), false)) (hred j)]
        group
      · rw [Set.mem_singleton_iff.1 ht]
        refine ⟨1, D.E.one_mem, fun _ => false, D.z, hzZ, ?_⟩
        have : uprod u (fun _ => false) = 1 := by simp [uprod]
        rw [this]; group)
  have hzcomm : D.z ∈ commutatorSet G := by
    refine ⟨D.s gi, D.s gj, ?_⟩
    rw [commutatorElement_def, D.hg gi gj, hgij]
    simp only [zb, if_true]
    have hc := D.hzc gi
    calc D.s gj * D.s gi * D.z * (D.s gi)⁻¹ * (D.s gj)⁻¹
        = D.s gj * (D.s gi * D.z * (D.s gi)⁻¹) * (D.s gj)⁻¹ := by group
      _ = D.z := by
        rw [← hc]; have hc' := D.hzc gj
        calc D.s gj * (D.z * D.s gi * (D.s gi)⁻¹) * (D.s gj)⁻¹ = D.s gj * D.z * (D.s gj)⁻¹ := by group
          _ = D.z := by rw [← hc']; group
  have hwit : (1 : G) * uprod u (fun _ => false) ∈ commutatorSet G ∧
      (1 : G) * uprod u (fun _ => false) * D.z ∈ commutatorSet G := by
    have : uprod u (fun _ => false) = 1 := by simp [uprod]
    rw [this, one_mul, one_mul]
    exact ⟨⟨1, 1, by simp⟩, hzcomm⟩
  intro v hv
  have := zstep D.E Z hZE hZc hab hzZ hZ2 D.hz1 (c := 1) (by group) (f := f) (u := u)
    D.hsE (fun j => D.val_mem _) hdual' (fun i => by rw [show f i * 1 * (f i)⁻¹ * 1⁻¹ = 1 by group]; exact Z.one_mem)
    hred' hcov (fun _ => false) (fun i => by
      simp only [f, Bool.false_eq_true, false_iff]
      intro h; apply D.hz1; rw [← h]; group) hwit v hv
  simpa using this

theorem id_covered_tab (D : XData G n m) (gT : Fin n → Fin n → Bool) (qT : Fin n → Bool)
    (iT iiT : Fin m → Fin n → ℕ × Bool) (hgT : D.g = gT) (hqT : D.q = qT) (hiT : D.img = iT)
    (hiiT : D.imgInv = iiT)
    (x y : SW m) (pre : Fin n → (ℕ × Bool) × (ℕ × Bool))
    (hpre : ∀ j : Fin n, (XData.WtT gT qT iT iiT x y (pre j).1 (pre j).2).1 = 2 ^ (j : ℕ))
    (hc0 : D.eval (XData.wordC x y) ∈ D.E)
    (gi gj : Fin n) (hgij : gT gi gj = true)
    (uN : Fin n → ℕ × Bool)
    (hdual : ∀ i j : Fin n, commT gT qT (2 ^ (i : ℕ), false) (uN j) = (0, decide (j = i)))
    (aRed : Fin n → Fin n → Bool)
    (hred : ∀ j : Fin n, 2 ^ (j : ℕ) = (XData.uprodT gT qT uN (aRed j)).1) :
    ∀ v ∈ D.E, v ∈ commutatorSet G := by
  obtain ⟨E, z, s, gH, g, q, img, imgInv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := D
  simp only at hgT hqT hiT hiiT
  subst hgT hqT hiT hiiT
  exact XData.id_covered _ x y pre hpre hc0 gi gj hgij uN hdual aRed hred

end CFSG.LeanEval.Ore.Sporadic.Local.XCalc
