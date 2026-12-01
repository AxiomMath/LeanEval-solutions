module

public import CFSG.LieType.Chevalley.RootCommutator
public import CFSG.LieType.Chevalley.F4FieldTwoEuclid

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Aux

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

/-- The `k`-th root of the certificate, with plain `Fin 4` index type. -/
@[expose] def rt (k : Fin 48) : Fin 4 → ℤ := fun j => Tag.F4.rootCertificate.root k j

theorem isRoot_F4_iff {v : Fin 4 → ℤ} : IsRoot .F4 v ↔ ∃ k : Fin 48, rt k = v := isRoot_f4_iff

theorem F4_root_first_le {v : Fin 4 → ℤ} (h : IsRoot .F4 v) :
    v 0 ≤ 2 ∧ (v 0 = 2 → v = ![2, 3, 4, 2]) := by
  obtain ⟨k, rfl⟩ := isRoot_F4_iff.1 h
  clear h
  revert k
  decide +kernel

/-- The 14 roots with `α₁`-coefficient `1` (coordinates in the simple roots of `Tag.F4`). -/
@[expose] def f4Rad : Fin 14 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 1, 1, 0], ![1, 1, 1, 1], ![1, 1, 2, 0], ![1, 1, 2, 1],
    ![1, 1, 2, 2], ![1, 2, 2, 0], ![1, 2, 2, 1], ![1, 2, 2, 2], ![1, 2, 3, 1], ![1, 2, 3, 2],
    ![1, 2, 4, 2], ![1, 3, 4, 2]]

/-- The highest root. -/
@[expose] def f4Rho : Fin 4 → ℤ := ![2, 3, 4, 2]

/-- The involution `β ↦ ρ - β`. -/
@[expose] def f4Par (i : Fin 14) : Fin 14 := Fin.rev i

theorem f4Par_involutive (i : Fin 14) : f4Par (f4Par i) = i := Fin.rev_rev i

theorem f4Par_ne (i : Fin 14) : f4Par i ≠ i := by
  revert i; decide

theorem isRoot_f4Rad (i : Fin 14) : IsRoot .F4 (f4Rad i) := by
  refine isRoot_F4_iff.2 ?_
  revert i
  decide +kernel

theorem isRoot_f4Rho : IsRoot .F4 f4Rho := by
  refine isRoot_F4_iff.2 ?_
  decide +kernel

theorem f4Rad_add_par (i : Fin 14) : f4Rad i + f4Rad (f4Par i) = f4Rho := by
  revert i; decide

theorem f4Rad_injective : Function.Injective f4Rad := by
  have : ∀ i j : Fin 14, f4Rad i = f4Rad j → i = j := by decide
  exact fun i j h => this i j h

theorem f4Rad_zero (i : Fin 14) : f4Rad i 0 = 1 := by
  revert i; decide

theorem f4Rad_nonneg (i : Fin 14) (j : Fin 4) : 0 ≤ f4Rad i j := by
  revert i j; decide

theorem f4Rad_ne_neg (i j : Fin 14) : f4Rad i ≠ -f4Rad j := by
  intro h
  have := congrFun h 0
  simp [f4Rad_zero] at this

theorem f4Rad_ne_rho (i : Fin 14) : f4Rad i ≠ f4Rho := by
  intro h
  have := congrFun h 0
  simp [f4Rad_zero, f4Rho] at this

theorem f4Rad_ne_neg_rho (i : Fin 14) : f4Rad i ≠ -f4Rho := by
  intro h
  have := congrFun h 0
  simp [f4Rad_zero, f4Rho] at this

theorem f4Rho_ne_neg_rad (i : Fin 14) : f4Rho ≠ -f4Rad i := by
  intro h
  have := congrFun h 0
  simp [f4Rad_zero, f4Rho] at this

theorem mem_commPairs_F4 {α β : Fin 4 → ℤ} (hα : IsRoot .F4 α) (hβ : IsRoot .F4 β) (hne : α ≠ β)
    (hne' : α ≠ -β) (p : ℕ × ℕ) :
    p ∈ commPairs .F4 α β ↔ 0 < p.1 ∧ 0 < p.2 ∧ IsRoot .F4 (p.1 • α + p.2 • β) :=
  (root_commutator_formula.{0} .F4 hα hβ hne hne').2.1 p

theorem comb0 (a b : ℕ) (u w : Fin 4 → ℤ) : (a • u + b • w) 0 = a * u 0 + b * w 0 := by
  simp

theorem f4Rho_zero : f4Rho 0 = 2 := rfl

theorem f4_comb_root {i j : Fin 14} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .F4 (a • f4Rad i + b • f4Rad j)) : a = 1 ∧ b = 1 ∧ j = f4Par i := by
  have h1 := F4_root_first_le h
  rw [comb0, f4Rad_zero i, f4Rad_zero j] at h1
  have hab : a = 1 ∧ b = 1 := by omega
  obtain ⟨rfl, rfl⟩ := hab
  refine ⟨rfl, rfl, ?_⟩
  have h2 := h1.2 (by simp)
  simp only [one_smul] at h2
  have h3 : f4Rad i + f4Rad j = f4Rad i + f4Rad (f4Par i) := by rw [h2, f4Rad_add_par]; rfl
  exact f4Rad_injective (add_left_cancel h3)

theorem f4_comb_rho {i : Fin 14} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .F4 (a • f4Rad i + b • f4Rho)) : False := by
  have h1 := F4_root_first_le h
  rw [comb0, f4Rad_zero i, f4Rho_zero] at h1
  omega

theorem f4_comb_rho' {i : Fin 14} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .F4 (a • f4Rho + b • f4Rad i)) : False := by
  have h1 := F4_root_first_le h
  rw [comb0, f4Rad_zero i, f4Rho_zero] at h1
  omega

theorem f4_comb_rho_rho {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRoot .F4 (a • f4Rho + b • f4Rho)) : False := by
  have h1 := F4_root_first_le h
  rw [comb0, f4Rho_zero] at h1
  omega

theorem commPairs_f4_partner (i : Fin 14) :
    commPairs .F4 (f4Rad i) (f4Rad (f4Par i)) = [(1, 1)] := by
  have hne : f4Rad i ≠ f4Rad (f4Par i) := fun h => f4Par_ne i (f4Rad_injective h).symm
  have hmem := mem_commPairs_F4 (isRoot_f4Rad i) (isRoot_f4Rad _) hne (f4Rad_ne_neg _ _)
  refine list_eq_singleton_of_forall_eq (a := (1, 1)) (fun p hp => ?_)
    (commPairs_nodup _ _) ((hmem _).2 ⟨by norm_num, by norm_num, ?_⟩)
  · obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
    obtain ⟨h4, h5, -⟩ := f4_comb_root h1 h2 h3
    exact Prod.ext h4 h5
  · simpa [f4Rad_add_par] using isRoot_f4Rho

theorem commPairs_f4_nonpartner {i j : Fin 14} (hij : i ≠ j) (hj : j ≠ f4Par i) :
    commPairs .F4 (f4Rad i) (f4Rad j) = [] := by
  have hmem := mem_commPairs_F4 (isRoot_f4Rad i) (isRoot_f4Rad j)
    (fun h => hij (f4Rad_injective h)) (f4Rad_ne_neg _ _)
  refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
  obtain ⟨-, -, h4⟩ := f4_comb_root h1 h2 h3
  exact hj h4

theorem commPairs_f4_rho (i : Fin 14) : commPairs .F4 (f4Rad i) f4Rho = [] := by
  have hmem := mem_commPairs_F4 (isRoot_f4Rad i) isRoot_f4Rho (f4Rad_ne_rho i)
    (f4Rad_ne_neg_rho i)
  refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
  exact f4_comb_rho h1 h2 h3

end CFSG.Applications.LeanEval.FiveTransitive.F4Aux
