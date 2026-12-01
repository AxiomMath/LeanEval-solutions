module

public import LeanEval.FiveTransitive.LieDXW

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.DX

open Matrix CFSG.LieType.Universal.Spin CFSG.Applications.LeanEval.FiveTransitive.BX
  CFSG.Applications.LeanEval.FiveTransitive.SL2

variable {K : Type} [Field K] {k : ℕ}

/-- The hyperbolic space of rank `k` (plus type). -/
abbrev WP (K : Type) [Field K] (k : ℕ) := Fin k ⊕ Fin k → K

/-- The `primary` coordinate of index `l` for flag `ε`. -/
@[expose] def prC (l : Fin k) (ε : Bool) : Fin k ⊕ Fin k := if ε then Sum.inr l else Sum.inl l

/-- The `dual` coordinate. -/
@[expose] def duC (l : Fin k) (ε : Bool) : Fin k ⊕ Fin k := if ε then Sum.inl l else Sum.inr l

theorem dist4_flags {i j : Fin k} (hij : i ≠ j) (εi εj : Bool) :
    Dist4 (prC i εi) (prC j εj) (duC i εi) (duC j εj) := by
  cases εi <;> cases εj <;>
    exact ⟨by simp [prC, hij], by simp [prC, duC], by simp [prC, duC, hij], by simp [prC, duC, hij.symm],
      by simp [prC, duC, hij.symm], by simp [duC, hij]⟩

theorem quadPlus_split {i j : Fin k} (hij : i ≠ j) (εi εj : Bool) (w : WP K k) :
    quadPlus k K w = w (prC i εi) * w (duC i εi) + w (prC j εj) * w (duC j εj) +
      ∑ l, (if l = i ∨ l = j then 0 else w (Sum.inl l) * w (Sum.inr l)) := by
  rw [quadPlus_apply]
  have h : ∀ l : Fin k, w (Sum.inl l) * w (Sum.inr l) =
      (if l = i then w (Sum.inl l) * w (Sum.inr l) else 0) +
      (if l = j then w (Sum.inl l) * w (Sum.inr l) else 0) +
      (if l = i ∨ l = j then 0 else w (Sum.inl l) * w (Sum.inr l)) := by
    intro l
    by_cases h1 : l = i
    · subst h1; simp [hij]
    · by_cases h2 : l = j
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e1 : w (Sum.inl i) * w (Sum.inr i) = w (prC i εi) * w (duC i εi) := by
    cases εi <;> simp [prC, duC, mul_comm]
  have e2 : w (Sum.inl j) * w (Sum.inr j) = w (prC j εj) * w (duC j εj) := by
    cases εj <;> simp [prC, duC, mul_comm]
  rw [e1, e2]

theorem quadPlus_local {i j : Fin k} (w w' : WP K k)
    (h : ∀ x, x ≠ Sum.inl i → x ≠ Sum.inl j → x ≠ Sum.inr i → x ≠ Sum.inr j → w x = w' x) :
    ∑ l, (if l = i ∨ l = j then 0 else w (Sum.inl l) * w (Sum.inr l)) =
      ∑ l, (if l = i ∨ l = j then 0 else w' (Sum.inl l) * w' (Sum.inr l)) := by
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l = i ∨ l = j
  · simp [hl]
  · push Not at hl
    simp only [hl.1, hl.2, or_self, if_false]
    rw [h (Sum.inl l) (by simp [hl.1]) (by simp [hl.2]) (by simp) (by simp),
      h (Sum.inr l) (by simp) (by simp) (by simp [hl.1]) (by simp [hl.2])]

/-- The index set of the Levi family. -/
abbrev JP (k : ℕ) := {x : Fin k × Fin k × Bool × Bool // x.1 ≠ x.2.1}

/-- The rank-one `SL₂`'s. -/
@[expose] noncomputable def psiPl (x : JP k) :
    Matrix.SpecialLinearGroup (Fin 2) K →* (WP K k ≃ₗ[K] WP K k) :=
  quad4Hom (dist4_flags x.2 x.1.2.2.1 x.1.2.2.2)

theorem psiPl_apply (x : JP k) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : WP K k) :
    psiPl x γ w = quad4Map (prC x.1.1 x.1.2.2.1) (prC x.1.2.1 x.1.2.2.2) (duC x.1.1 x.1.2.2.1)
      (duC x.1.2.1 x.1.2.2.2) γ w := rfl

theorem psiPl_iso (x : JP k) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : WP K k) :
    quadPlus k K (psiPl x γ w) = quadPlus k K w := by
  rw [psiPl_apply]
  exact quad4_preserves (dist4_flags x.2 x.1.2.2.1 x.1.2.2.2) γ (fun v => quadPlus k K v)
    (fun v => ∑ l, (if l = x.1.1 ∨ l = x.1.2.1 then 0 else v (Sum.inl l) * v (Sum.inr l)))
    (fun v => quadPlus_split x.2 x.1.2.2.1 x.1.2.2.2 v)
    (fun v v' h => quadPlus_local v v' (fun y h1 h2 h3 h4 => h y (by
      cases hε : x.1.2.2.1 <;> simp_all [prC, duC]) (by
      cases hε : x.1.2.2.2 <;> simp_all [prC, duC]) (by
      cases hε : x.1.2.2.1 <;> simp_all [prC, duC]) (by
      cases hε : x.1.2.2.2 <;> simp_all [prC, duC]))) w

section Irr

variable (S : Submodule K (WP K k))
  (hS : ∀ (x : JP k) (γ : Matrix.SpecialLinearGroup (Fin 2) K), ∀ w ∈ S, psiPl x γ w ∈ S)

include hS in
theorem famL {i j : Fin k} (h : i ≠ j) (εi εj : Bool) {w : WP K k} (hw : w ∈ S) :
    w (prC i εi) • (Pi.single (prC j εj) 1 : WP K k) - w (duC j εj) • (Pi.single (duC i εi) 1 : WP K k) ∈ S := by
  have := S.sub_mem (hS ⟨(i, j, εi, εj), h⟩ (tL 1) w hw) hw
  rw [psiPl_apply, quad4_tL_sub (dist4_flags h εi εj) 1 w] at this
  simpa using this

include hS in
theorem famU {i j : Fin k} (h : i ≠ j) (εi εj : Bool) {w : WP K k} (hw : w ∈ S) :
    w (prC j εj) • (Pi.single (prC i εi) 1 : WP K k) - w (duC i εi) • (Pi.single (duC j εj) 1 : WP K k) ∈ S := by
  have := S.sub_mem (hS ⟨(i, j, εi, εj), h⟩ (tU 1) w hw) hw
  rw [psiPl_apply, quad4_tU_sub (dist4_flags h εi εj) 1 w] at this
  simpa using this

include hS in
theorem stepA {i j : Fin k} (h : i ≠ j) (εi : Bool) {s : WP K k} (hs : s ∈ S) (hα : s (prC i εi) ≠ 0) :
    (Pi.single (prC i εi) 1 : WP K k) ∈ S := by
  have hv := famL S hS h εi true hs
  set v := s (prC i εi) • (Pi.single (prC j true) 1 : WP K k) - s (duC j true) • (Pi.single (duC i εi) 1 : WP K k)
    with hvdef
  have hv' := famL S hS h.symm true εi hv
  set v' := v (prC j true) • (Pi.single (prC i εi) 1 : WP K k) - v (duC i εi) • (Pi.single (duC j true) 1 : WP K k)
    with hv'def
  have hw := famU S hS h εi false hv'
  have e1 : v (prC j true) = s (prC i εi) := by
    cases εi <;> simp [hvdef, prC, duC, Pi.single_apply, h, h.symm]
  have e2 : v (duC i εi) = - s (duC j true) := by
    cases εi <;> simp [hvdef, prC, duC, Pi.single_apply, h, h.symm]
  have e3 : v' (prC j false) = s (duC j true) := by
    rw [hv'def, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, e1, e2]
    cases εi <;> simp [prC, duC, Pi.single_apply, h, h.symm]
  have e4 : v' (duC i εi) = 0 := by
    rw [hv'def, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, e1, e2]
    cases εi <;> simp [prC, duC, Pi.single_apply, h, h.symm]
  rw [e3, e4, zero_smul, sub_zero] at hw
  by_cases hd : s (duC j true) = 0
  · have : v' = s (prC i εi) • (Pi.single (prC i εi) 1 : WP K k) := by
      rw [hv'def, e1, e2, hd]
      simp
    rw [this] at hv'
    exact (Submodule.smul_mem_iff S hα).mp hv'
  · exact (Submodule.smul_mem_iff S hd).mp hw

include hS in
theorem stepB1 {i j : Fin k} (h : i ≠ j) (εi εj : Bool)
    (hδ : (Pi.single (prC i εi) 1 : WP K k) ∈ S) : (Pi.single (prC j εj) 1 : WP K k) ∈ S := by
  have := famL S hS h εi εj hδ
  have e1 : (Pi.single (prC i εi) 1 : WP K k) (prC i εi) = 1 := by simp
  have e2 : (Pi.single (prC i εi) 1 : WP K k) (duC j εj) = 0 := by
    cases εi <;> cases εj <;> simp [prC, duC, Pi.single_apply, h]
  rwa [e1, e2, one_smul, zero_smul, sub_zero] at this

include hS in
theorem allDelta (hk : 2 ≤ k) {i : Fin k} (εi : Bool) (hδ : (Pi.single (prC i εi) 1 : WP K k) ∈ S) :
    ∀ y : Fin k ⊕ Fin k, (Pi.single y 1 : WP K k) ∈ S := by
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
    haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
    exact exists_ne i
  have hj' : i ≠ j := hj.symm
  have hall : ∀ (l : Fin k) (ε : Bool), l ≠ i → (Pi.single (prC l ε) 1 : WP K k) ∈ S :=
    fun l ε hl => stepB1 S hS hj'.symm.symm εi ε hδ |> fun _ => stepB1 S hS (Ne.symm hl) εi ε hδ
  intro y
  rcases y with l | l
  · by_cases hl : l = i
    · subst hl
      cases εi
      · simpa [prC] using hδ
      · -- `Sum.inl l = duC l true`
        have h1 := hall j true hj
        have := stepB1 S hS hj true false h1
        simpa [prC] using this
    · simpa [prC] using hall l false hl
  · by_cases hl : l = i
    · subst hl
      cases εi
      · have h1 := hall j true hj
        have := stepB1 S hS hj true true h1
        simpa [prC] using this
      · simpa [prC] using hδ
    · simpa [prC] using hall l true hl

include hS in
theorem irrPlus (hk : 2 ≤ k) (hne : S ≠ ⊥) : S = ⊤ := by
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hs0
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ (match y with | Sum.inl l => l | Sum.inr l => l) := exists_ne _
  have hall : ∀ z : Fin k ⊕ Fin k, (Pi.single z 1 : WP K k) ∈ S := by
    rcases y with l | l
    · exact allDelta S hS hk (i := l) false (stepA S hS hj.symm false hs (by simpa [prC] using hy))
    · exact allDelta S hS hk (i := l) true (stepA S hS hj.symm true hs (by simpa [prC] using hy))
  rw [eq_top_iff]
  intro w _
  rw [pi_eq_sum_univ w]
  refine S.sum_mem fun x _ => S.smul_mem _ ?_
  have : (fun j => if x = j then (1 : K) else 0) = Pi.single x 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [this]; exact hall x

end Irr

end CFSG.Applications.LeanEval.FiveTransitive.DX
