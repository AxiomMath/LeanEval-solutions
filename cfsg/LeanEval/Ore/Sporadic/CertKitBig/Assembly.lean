module

public import LeanEval.Ore.Sporadic.CertKitBig.Cent
public import LeanEval.Ore.Sporadic.CertKitBig.ClassSum

/-!
# CertKitBig: the generic end of the pipeline

`ore_of_big_classes`: representatives that are commutators, pairwise non-conjugate (search finds
no transporter), with centraliser bounds from `Cset_bound`, whose class sizes cover `|Gp|`.
All hypotheses are the kernel-checkable facts of the data generator (search `Cfg`s, `Setup`s,
orbit lists `A`).
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {X : Type}

/-- Centraliser bound: for `τ ∈ Gp` with a valid search `Setup`, the centraliser of `τ` in `Gp` has at most `∏ |A i|` elements. -/
theorem cent_card_le {Gp : Subgroup (P n)} {τ : P n} (hτG : τ ∈ Gp) {c : Cfg n m X}
    (S : Setup Gp τ τ c) (A : ℕ → List ℕ)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0) :
    Nat.card (Subgroup.centralizer ({(⟨τ, hτG⟩ : Gp)} : Set Gp)) ≤ Nprod A 0 m := by
  classical
  have hb : (Cset Gp τ 0).card ≤ Nprod A 0 m := Cset_bound S A hA
  refine le_trans ?_ hb
  let f : Subgroup.centralizer ({(⟨τ, hτG⟩ : Gp)} : Set Gp) → (Cset Gp τ 0 : Set (P n)) :=
    fun c => ⟨c.1.1, by
      rw [Finset.mem_coe, mem_Cset]
      refine ⟨c.1.2, ?_, fun j hj => absurd hj (by omega)⟩
      have := Subgroup.mem_centralizer_iff.1 c.2 ⟨τ, hτG⟩ (Set.mem_singleton _)
      exact (congrArg Subtype.val this).symm⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : a.1.1 = b.1.1 := congrArg (fun z : (Cset Gp τ 0 : Set (P n)) => z.1) hab
    exact Subtype.ext (Subtype.ext h1)
  have := Nat.card_le_card_of_injective f hinj
  simpa using this

/-- If the search count at the root vanishes, `τj` and `τk` are not conjugate in `Gp`. -/
theorem not_conj_of_sub {Gp : Subgroup (P n)} {τj τk : P n} (hjG : τj ∈ Gp) (hkG : τk ∈ Gp)
    {c : Cfg n m X} (S : Setup Gp τj τk c) (h : c.sub m 0 c.E.idC = 0) :
    ¬ IsConj (⟨τj, hjG⟩ : Gp) ⟨τk, hkG⟩ := by
  intro hconj
  obtain ⟨c', hc⟩ := isConj_iff.1 hconj
  refine no_transporter S h ⟨c'.1, c'.2, ?_⟩
  have := congrArg Subtype.val hc
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
  calc c'.1 * τj = c'.1 * τj * c'.1⁻¹ * c'.1 := by group
    _ = τk * c'.1 := by rw [this]

/-- If there is no `y ∈ Gp` with `y τj = τk y`, then `τj` and `τk` are not conjugate in `Gp`. -/
theorem not_conj_of_no_transporter {Gp : Subgroup (P n)} {τj τk : P n} (hjG : τj ∈ Gp)
    (hkG : τk ∈ Gp) (h : ¬ ∃ y ∈ Gp, y * τj = τk * y) : ¬ IsConj (⟨τj, hjG⟩ : Gp) ⟨τk, hkG⟩ := by
  intro hconj
  obtain ⟨c', hc⟩ := isConj_iff.1 hconj
  refine h ⟨c'.1, c'.2, ?_⟩
  have := congrArg Subtype.val hc
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
  calc c'.1 * τj = c'.1 * τj * c'.1⁻¹ * c'.1 := by group
    _ = τk * c'.1 := by rw [this]

/-- **Generic end of the pipeline, with arbitrary non-conjugacy certificates** (`hnc`: no
transporter, from any of: the search (`no_transporter`), orders, label counts). -/
theorem ore_of_big_classes_nc {Gp : Subgroup (P n)} {K order : ℕ} (hcard : Nat.card Gp = order)
    (τ : Fin K → P n) (hτG : ∀ k, τ k ∈ Gp) (hτne : ∀ k, τ k ≠ 1)
    (hτcomm : ∀ k, ∃ x ∈ Gp, ∃ y ∈ Gp, τ k = x * y * x⁻¹ * y⁻¹)
    (cfg : Fin K → Fin K → Cfg n m X) (S : ∀ j k, Setup Gp (τ j) (τ k) (cfg j k))
    (A : Fin K → ℕ → List ℕ)
    (hcls : ∀ k, ∀ i < m, ∀ t ∈ (cfg k k).Ts i (cfg k k).E.idC, (cfg k k).E.dg t i ∈ A k i ∨
      (cfg k k).condK i (cfg k k).E.idC t = false ∨
      (cfg k k).sub (m - 1 - i) (i + 1) t = 0)
    (hnc : ∀ j k : Fin K, j < k → ¬ ∃ y ∈ Gp, y * τ j = τ k * y)
    (hsum : order ≤ 1 + ∑ k : Fin K, order / Nprod (A k) 0 m) :
    commutatorSet Gp = Set.univ := by
  classical
  haveI : Fintype Gp := Fintype.ofFinite _
  let g : Fin K → Gp := fun k => ⟨τ k, hτG k⟩
  have hsumF : Fintype.card Gp ≤ 1 + ∑ k : Fin K, Fintype.card Gp / Nprod (A k) 0 m := by
    rw [← Nat.card_eq_fintype_card, hcard]; exact hsum
  have hnc' : ∀ j k, j ≠ k → ¬ IsConj (g j) (g k) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact not_conj_of_no_transporter (hτG j) (hτG k) (hnc j k h)
    · intro hc
      exact not_conj_of_no_transporter (hτG k) (hτG j) (hnc k j h) hc.symm
  have hcov := class_cover g (fun k => Nprod (A k) 0 m)
    (fun k h => hτne k (congrArg Subtype.val h))
    (fun k => cent_card_le (hτG k) (S k k) (A k) (hcls k)) hnc' hsumF
  refine ore_of_class_cover g hcov fun k => ?_
  obtain ⟨x, hx, y, hy, h⟩ := hτcomm k
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext ?_⟩
  simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, g]
  exact h.symm

/-- **Generic end of the pipeline** (non-conjugacy through the search only). -/
theorem ore_of_big_classes {Gp : Subgroup (P n)} {K order : ℕ} (hcard : Nat.card Gp = order)
    (τ : Fin K → P n) (hτG : ∀ k, τ k ∈ Gp) (hτne : ∀ k, τ k ≠ 1)
    (hτcomm : ∀ k, ∃ x ∈ Gp, ∃ y ∈ Gp, τ k = x * y * x⁻¹ * y⁻¹)
    (cfg : Fin K → Fin K → Cfg n m X) (S : ∀ j k, Setup Gp (τ j) (τ k) (cfg j k))
    (A : Fin K → ℕ → List ℕ)
    (hcls : ∀ k, ∀ i < m, ∀ t ∈ (cfg k k).Ts i (cfg k k).E.idC, (cfg k k).E.dg t i ∈ A k i ∨
      (cfg k k).condK i (cfg k k).E.idC t = false ∨
      (cfg k k).sub (m - 1 - i) (i + 1) t = 0)
    (hpair : ∀ j k, j < k → (cfg j k).sub m 0 (cfg j k).E.idC = 0)
    (hsum : order ≤ 1 + ∑ k : Fin K, order / Nprod (A k) 0 m) :
    commutatorSet Gp = Set.univ :=
  ore_of_big_classes_nc hcard τ hτG hτne hτcomm cfg S A hcls
    (fun j k h => no_transporter (S j k) (hpair j k h)) hsum

end CFSG.LeanEval.Ore.CertKitBig
