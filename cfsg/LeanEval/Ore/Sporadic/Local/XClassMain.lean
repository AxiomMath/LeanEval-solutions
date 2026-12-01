module

public import LeanEval.Ore.Sporadic.Local.XClass
import Mathlib.Tactic.Group

/-!
# Route R3 (ii), one class: `class_covered`

All hypotheses are equalities of model elements (`ℕ × Bool`), to be discharged by `decide +kernel`.
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local.XCalc

variable {G : Type*} [Group G] {n m : ℕ} (D : XData G n m)

namespace XData

/-- the `Z`-bits `[f_i, c]` -/
@[expose] def bvecN (x y : SW m) {k : ℕ} (fN : Fin k → ℕ × Bool) (i : Fin k) : Bool :=
  (mulN D.g D.q (fN i) (D.actSW (wordC x y) (invN D.g D.q (fN i)))).2

theorem eval_comm_z (w : SW m) : D.eval w * D.z = D.z * D.eval w := by
  induction w with
  | nil => simp [eval]
  | cons x w ih =>
    simp only [eval, List.map_cons, List.prod_cons] at ih ⊢
    have hl : letter D x * D.z = D.z * letter D x := by
      simp only [letter]
      split_ifs
      · have := D.hgz x.1
        calc (D.gH x.1)⁻¹ * D.z = (D.gH x.1)⁻¹ * (D.z * D.gH x.1) * (D.gH x.1)⁻¹ := by group
          _ = D.z * (D.gH x.1)⁻¹ := by rw [← this]; group
      · exact D.hgz x.1
    rw [mul_assoc, ih, ← mul_assoc, hl, mul_assoc]

theorem val_eq_of_fst {p p' : ℕ × Bool} (h : p.1 = p'.1) :
    D.val p = D.val p' * zb D.z (xor p.2 p'.2) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := p'
  simp only at h
  subst h
  rw [D.val_split a b, D.val_split a b', mul_assoc, ← zb_xor D.s D.z D.g D.q D.hz2 D.hzc D.hg D.hq]
  congr 2
  cases b <;> cases b' <;> rfl

theorem zb_mem_zpowers (b : Bool) : zb D.z b ∈ Subgroup.zpowers D.z := by
  cases b
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _

/-- **One class.** -/
theorem class_covered (x y : SW m) (pre : Fin n → (ℕ × Bool) × (ℕ × Bool))
    (hpre : ∀ j : Fin n, (D.WtN x y (pre j).1 (pre j).2).1 = 2 ^ (j : ℕ))
    {k : ℕ} (fN uN : Fin k → ℕ × Bool)
    (hfix : ∀ i, (mulN D.g D.q (fN i) (D.actSW (wordC x y) (invN D.g D.q (fN i)))).1 = 0)
    (hdual : ∀ i j, D.commN (fN i) (uN j) = (0, decide (j = i)))
    (hu2 : ∀ j, (mulN D.g D.q (uN j) (uN j)).1 = 0)
    (eRed : Fin n → ℕ × Bool) (aRed : Fin n → Fin k → Bool)
    (hred : ∀ j : Fin n, (mulN D.g D.q (mulN D.g D.q (D.actSW (invSW (wordC x y)) (eRed j))
      (2 ^ (j : ℕ), false)) (invN D.g D.q (eRed j))).1 = (D.uprodN uN (aRed j)).1)
    (w₁ w₂ : (ℕ × Bool) × (ℕ × Bool))
    (hw₁ : D.WtN x y w₁.1 w₁.2 = D.uprodN uN (D.bvecN x y fN))
    (hw₂ : D.WtN x y w₂.1 w₂.2 = mulN D.g D.q (D.uprodN uN (D.bvecN x y fN)) (0, true)) :
    ∀ v ∈ D.E, D.eval (wordC x y) * v ∈ commutatorSet G := by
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
  set c := D.eval (wordC x y) with hc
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
  -- two_var
  have hgen : ∀ t ∈ S, ∃ e₁ ∈ D.E, ∃ e₂ ∈ D.E, ∃ zz ∈ Z, Wt xs ys e₁ e₂ = t * zz := by
    rintro t (⟨j, rfl⟩ | ht)
    · refine ⟨D.val (pre j).1, D.val_mem _, D.val (pre j).2, D.val_mem _, _, hzbZ
        (xor (D.WtN x y (pre j).1 (pre j).2).2 false), ?_⟩
      rw [D.val_Wt, D.val_eq_of_fst (p' := (2 ^ (j : ℕ), false)) (hpre j), D.val_basis]
    · rw [Set.mem_singleton_iff.1 ht]
      exact ⟨1, D.E.one_mem, 1, D.E.one_mem, D.z, hzZ, by simp [Wt, D.hz2]⟩
  have hTV := two_var D.E Z hZE hZc hab xs ys (hconjE x) (hconjE y)
    (fun e he => by simpa [D.eval_invSW] using hconjE (invSW y) e he) S hS hgen
  have hcov := cov_of_two_var D.E Z hZ2 hTV
  rw [← hcxy] at hcov
  -- the `Z`-step
  have hcz : c * D.z = D.z * c := D.eval_comm_z _
  have hcinv : D.eval (invSW (wordC x y)) = c⁻¹ := D.eval_invSW _
  let f : Fin k → G := fun i => D.val (fN i)
  let u : Fin k → G := fun j => D.val (uN j)
  have hdual' : ∀ i j, f i * u j * (f i)⁻¹ * (u j)⁻¹ = if j = i then D.z else 1 := by
    intro i j
    simp only [f, u]
    rw [D.val_comm, hdual, D.val_zero]
    by_cases h : j = i <;> simp [h, zb]
  have hfc : ∀ i, f i * c * (f i)⁻¹ * c⁻¹ = zb D.z (D.bvecN x y fN i) := by
    intro i
    have e : f i * c * (f i)⁻¹ * c⁻¹ = D.val (fN i) * (c * D.val (invN D.g D.q (fN i)) * c⁻¹) := by
      simp only [f, ← D.val_inv]; group
    rw [e, hc, D.val_actSW, D.val_mul,
      D.val_eq_of_fst (p' := (0, false)) (hfix i), D.val_zero_false, one_mul, Bool.xor_false]
    rfl
  have hfix' : ∀ i, f i * c * (f i)⁻¹ * c⁻¹ ∈ Z := fun i => by rw [hfc]; exact hzbZ _
  have hb : ∀ i, D.bvecN x y fN i = true ↔ f i * c * (f i)⁻¹ * c⁻¹ = D.z := by
    intro i
    rw [hfc]
    cases D.bvecN x y fN i
    · simp only [zb, Bool.false_eq_true, ↓reduceIte, false_iff]; exact fun h => D.hz1 h.symm
    · simp [zb]
  have hu2' : ∀ j, u j * u j ∈ Z := fun j => by
    simp only [u]; rw [D.val_mul]; exact hval0 _ (hu2 j)
  have hgenR : ∀ t ∈ S, ∃ e ∈ D.E, ∃ a : Fin k → Bool, ∃ zz ∈ Z,
      (c⁻¹ * e * c) * t * e⁻¹ = uprod u a * zz := by
    rintro t (⟨j, rfl⟩ | ht)
    · set M := mulN D.g D.q (mulN D.g D.q (D.actSW (invSW (wordC x y)) (eRed j))
            (2 ^ (j : ℕ), false)) (invN D.g D.q (eRed j)) with hM
      refine ⟨D.val (eRed j), D.val_mem _, aRed j, zb D.z (xor M.2 (D.uprodN uN (aRed j)).2),
        hzbZ _, ?_⟩
      have e1 : (c⁻¹ * D.val (eRed j) * c) * D.s j * (D.val (eRed j))⁻¹ =
          D.val (mulN D.g D.q (mulN D.g D.q (D.actSW (invSW (wordC x y)) (eRed j))
            (2 ^ (j : ℕ), false)) (invN D.g D.q (eRed j))) := by
        rw [← D.val_mul, ← D.val_mul, ← D.val_actSW, hcinv, D.val_basis, ← D.val_inv, inv_inv]
      rw [e1, D.val_eq_of_fst (hred j), D.val_uprodN]
    · rw [Set.mem_singleton_iff.1 ht]
      refine ⟨1, D.E.one_mem, fun _ => false, D.z, hzZ, ?_⟩
      have : uprod u (fun _ => false) = 1 := by simp [uprod]
      rw [this]; group
  have hred' := red_of_gen D.E Z hZE hZc hab (c := c)
    (fun e he => by simpa [hcinv] using hconjE (invSW (wordC x y)) e he)
    (fun j => D.val_mem (uN j)) hu2' S hS hgenR
  have hwit : c * uprod u (D.bvecN x y fN) ∈ commutatorSet G ∧
      c * uprod u (D.bvecN x y fN) * D.z ∈ commutatorSet G := by
    constructor
    · refine ⟨xs * D.val w₁.1, ys * D.val w₁.2, ?_⟩
      rw [commutatorElement_def, comm_mul_eq, D.val_Wt, hw₁, D.val_uprodN, hcxy]
    · refine ⟨xs * D.val w₂.1, ys * D.val w₂.2, ?_⟩
      rw [commutatorElement_def, comm_mul_eq, D.val_Wt, hw₂, ← D.val_mul, D.val_uprodN, hcxy,
        D.val_zero]
      simp only [zb, if_true, mul_assoc]
      rfl
  exact zstep D.E Z hZE hZc hab hzZ hZ2 D.hz1 hcz (f := f) (u := u)
    (fun i => D.val_mem _) (fun j => D.val_mem _) hdual' hfix' hred' hcov
    (D.bvecN x y fN) hb hwit

end XData

end CFSG.LeanEval.Ore.Sporadic.Local.XCalc
