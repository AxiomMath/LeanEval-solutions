module

public import LeanEval.FiveTransitive.LeviRadData

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

namespace LeviRadData

variable {τ : Tag} (D : LeviRadData τ)

theorem comb_l (v w : Fin τ.rank → ℤ) (hv : v D.k = 0) (hw : w D.k = 0) (a b : ℕ) :
    (a • v + b • w) D.k = 0 := by
  simp [hv, hw]

theorem rad_ne_neg (i j : Fin D.n) : D.rad i ≠ -D.rad j := by
  intro h
  have := congrFun h D.m
  simp [D.rad_m] at this

theorem rad_ne_rho (i : Fin D.n) : D.rad i ≠ D.rho := by
  intro h
  have := congrFun h D.m
  rw [D.rad_m, D.rho_m] at this
  omega

theorem rad_ne_neg_rho (i : Fin D.n) : D.rad i ≠ -D.rho := by
  intro h
  have := congrFun h D.m
  simp [D.rad_m, D.rho_m] at this

theorem rho_ne_neg_rad (i : Fin D.n) : D.rho ≠ -D.rad i := by
  intro h
  have := congrFun h D.m
  simp [D.rad_m, D.rho_m] at this

theorem mem_commPairs {α β : Fin τ.rank → ℤ} (hα : IsRoot τ α) (hβ : IsRoot τ β) (hne : α ≠ β)
    (hne' : α ≠ -β) (p : ℕ × ℕ) :
    p ∈ commPairs τ α β ↔ 0 < p.1 ∧ 0 < p.2 ∧ IsRoot τ (p.1 • α + p.2 • β) :=
  (root_commutator_formula.{0} τ hα hβ hne hne').2.1 p

theorem comb_k (v w : Fin τ.rank → ℤ) (a b : ℕ) :
    (a • v + b • w) D.m = a * v D.m + b * w D.m := by
  simp [nsmul_eq_mul]

theorem comb_root {i j : Fin D.n} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot τ (a • D.rad i + b • D.rad j)) : a = 1 ∧ b = 1 ∧ j = D.par i := by
  have hb := D.bound _ h (D.comb_l _ _ (D.rad_k i) (D.rad_k j) a b)
  have h1 := hb.1
  rw [comb_k, D.rad_m, D.rad_m] at h1
  have hab : a = 1 ∧ b = 1 := by push_cast at h1; omega
  obtain ⟨rfl, rfl⟩ := hab
  refine ⟨rfl, rfl, ?_⟩
  have h2 := hb.2 (by rw [comb_k, D.rad_m, D.rad_m]; norm_num)
  simp only [one_smul] at h2
  rw [← D.rad_add_par i] at h2
  exact D.rad_injective (add_left_cancel h2)

theorem comb_rho {i : Fin D.n} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot τ (a • D.rad i + b • D.rho)) : False := by
  have h1 := (D.bound _ h (D.comb_l _ _ (D.rad_k i) D.rho_k a b)).1
  rw [comb_k, D.rad_m, D.rho_m] at h1
  push_cast at h1; omega

theorem comb_rho' {i : Fin D.n} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot τ (a • D.rho + b • D.rad i)) : False := by
  have h1 := (D.bound _ h (D.comb_l _ _ D.rho_k (D.rad_k i) a b)).1
  rw [comb_k, D.rad_m, D.rho_m] at h1
  push_cast at h1; omega

theorem comb_rho_rho {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot τ (a • D.rho + b • D.rho)) : False := by
  have h1 := (D.bound _ h (D.comb_l _ _ D.rho_k D.rho_k a b)).1
  rw [comb_k, D.rho_m] at h1
  push_cast at h1; omega

theorem commPairs_partner (i : Fin D.n) :
    commPairs τ (D.rad i) (D.rad (D.par i)) = [(1, 1)] := by
  have hne : D.rad i ≠ D.rad (D.par i) := fun h => D.par_ne i (D.rad_injective h).symm
  have hmem := mem_commPairs (D.isRoot_rad i) (D.isRoot_rad _) hne (D.rad_ne_neg _ _)
  refine list_eq_singleton_of_forall_eq (a := (1, 1)) (fun p hp => ?_)
    (commPairs_nodup _ _) ((hmem _).2 ⟨by norm_num, by norm_num, ?_⟩)
  · obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
    obtain ⟨h4, h5, -⟩ := D.comb_root h1 h2 h3
    exact Prod.ext h4 h5
  · simpa [D.rad_add_par] using D.isRoot_rho

theorem commPairs_nonpartner {i j : Fin D.n} (hij : i ≠ j) (hj : j ≠ D.par i) :
    commPairs τ (D.rad i) (D.rad j) = [] := by
  have hmem := mem_commPairs (D.isRoot_rad i) (D.isRoot_rad j)
    (fun h => hij (D.rad_injective h)) (D.rad_ne_neg _ _)
  refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
  obtain ⟨-, -, h4⟩ := D.comb_root h1 h2 h3
  exact hj h4

theorem commPairs_rho (i : Fin D.n) : commPairs τ (D.rad i) D.rho = [] := by
  have hmem := mem_commPairs (D.isRoot_rad i) D.isRoot_rho (D.rad_ne_rho i)
    (D.rad_ne_neg_rho i)
  refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
  exact D.comb_rho h1 h2 h3

/-- The root set of the radical: `ρ` together with the roots `rad i`. -/
@[expose] def radSet : Set (Fin τ.rank → ℤ) := insert D.rho (Set.range D.rad)

theorem radSet_closed : ∀ α ∈ D.radSet, ∀ β ∈ D.radSet, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    IsRoot τ (a • α + b • β) → a • α + b • β ∈ D.radSet := by
  intro α hα β hβ a b ha hb h
  rcases hα with rfl | ⟨i, rfl⟩ <;> rcases hβ with rfl | ⟨j, rfl⟩
  · exact (D.comb_rho_rho ha hb h).elim
  · exact (D.comb_rho' ha hb h).elim
  · exact (D.comb_rho ha hb h).elim
  · obtain ⟨rfl, rfl, rfl⟩ := D.comb_root ha hb h
    simp only [one_smul]
    rw [D.rad_add_par]
    exact Or.inl rfl

theorem radSet_pos : ∀ α ∈ D.radSet, IsRoot τ α ∧ 0 < height α := by
  have hpos : ∀ v : Fin τ.rank → ℤ, (∀ j, 0 ≤ v j) → 0 < v D.m → 0 < height v := by
    intro v h0 hk
    change 0 < ∑ j, v j
    exact lt_of_lt_of_le hk (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ D.m))
  rintro α (rfl | ⟨i, rfl⟩)
  · exact ⟨D.isRoot_rho, hpos _ D.rho_nonneg (by rw [D.rho_m]; norm_num)⟩
  · exact ⟨D.isRoot_rad i, hpos _ (D.rad_nonneg i) (by rw [D.rad_m]; norm_num)⟩

theorem radSet_ncard : D.radSet.ncard = D.n + 1 := by
  have h1 : D.rho ∉ Set.range D.rad := by
    rintro ⟨i, hi⟩
    exact D.rad_ne_rho i hi
  rw [radSet, Set.ncard_insert_of_notMem h1 (Set.finite_range _),
    ← Nat.card_coe_set_eq, Nat.card_range_of_injective D.rad_injective]
  simp

end LeviRadData

end CFSG.Applications.LeanEval.FiveTransitive
