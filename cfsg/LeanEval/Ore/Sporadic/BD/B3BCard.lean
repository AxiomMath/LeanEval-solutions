module

public import LeanEval.Ore.Sporadic.BD.B3B

/-!
# B-3B transport: the order `|C_B(3B)| = 65303470080` from the M-3B data

From `c · tGmat · c⁻¹ = u0`, `C_Gmat(tbw) = H0`, `u0 ∈ H0` and `|H0 ⊓ C(u0)| = 2^14·3^13·5`
(named M-3B outputs), the element `t0 := c⁻¹ tbw c ∈ C_Gmat(tGmat)` has
`|C_B(πB t0)| = 65303470080`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 4000

namespace CFSG.LeanEval.Ore.BD.B3B

/-- conjugating the pair of centralisers preserves the order of the intersection -/
theorem card_cent_inf_conj {G : Type*} [Group G] (c a b : G) :
    Nat.card ↥(Subgroup.centralizer ({c⁻¹ * a * c} : Set G) ⊓
      Subgroup.centralizer ({c⁻¹ * b * c} : Set G)) =
    Nat.card ↥(Subgroup.centralizer ({a} : Set G) ⊓ Subgroup.centralizer ({b} : Set G)) := by
  have key : ∀ (a x : G), x * (c⁻¹ * a * c) = (c⁻¹ * a * c) * x → (c * x * c⁻¹) * a = a * (c * x * c⁻¹) := by
    intro a x hx
    calc c * x * c⁻¹ * a = c * (x * (c⁻¹ * a * c)) * c⁻¹ := by group
      _ = c * ((c⁻¹ * a * c) * x) * c⁻¹ := by rw [hx]
      _ = a * (c * x * c⁻¹) := by group
  have key' : ∀ (a y : G), y * a = a * y → (c⁻¹ * y * c) * (c⁻¹ * a * c) = (c⁻¹ * a * c) * (c⁻¹ * y * c) := by
    intro a y hy
    calc c⁻¹ * y * c * (c⁻¹ * a * c) = c⁻¹ * (y * a) * c := by group
      _ = c⁻¹ * (a * y) * c := by rw [hy]
      _ = (c⁻¹ * a * c) * (c⁻¹ * y * c) := by group
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨c * x.1 * c⁻¹, ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 x.2
    exact Subgroup.mem_inf.2
      ⟨Subgroup.mem_centralizer_singleton_iff.2 (key a x.1 (Subgroup.mem_centralizer_singleton_iff.1 h1)),
       Subgroup.mem_centralizer_singleton_iff.2 (key b x.1 (Subgroup.mem_centralizer_singleton_iff.1 h2))⟩
  · intro x y hxy
    have := congrArg Subtype.val hxy
    apply Subtype.ext
    simpa using this
  · rintro ⟨y, hy⟩
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hy
    refine ⟨⟨c⁻¹ * y * c, Subgroup.mem_inf.2
      ⟨Subgroup.mem_centralizer_singleton_iff.2 (key' a y (Subgroup.mem_centralizer_singleton_iff.1 h1)),
       Subgroup.mem_centralizer_singleton_iff.2 (key' b y (Subgroup.mem_centralizer_singleton_iff.1 h2))⟩⟩, ?_⟩
    apply Subtype.ext; show c * (c⁻¹ * y * c) * c⁻¹ = y; group

/-- the centraliser of an element inside a centraliser subgroup -/
theorem card_cent_in_cent {G : Type*} [Group G] (x : G) (t : ↥(Subgroup.centralizer ({x} : Set G))) :
    Nat.card ↥(Subgroup.centralizer ({t} : Set ↥(Subgroup.centralizer ({x} : Set G)))) =
    Nat.card ↥(Subgroup.centralizer ({t.1} : Set G) ⊓ Subgroup.centralizer ({x} : Set G)) := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun y => ⟨y.1.1, Subgroup.mem_inf.2
      ⟨Subgroup.mem_centralizer_singleton_iff.2
        (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 y.2)), y.1.2⟩⟩) ⟨?_, ?_⟩)
  · intro y z hyz
    have h := congrArg Subtype.val hyz
    apply Subtype.ext; apply Subtype.ext
    exact h
  · rintro ⟨y, hy⟩
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hy
    refine ⟨⟨⟨y, h2⟩, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩, rfl⟩
    apply Subtype.ext
    exact Subgroup.mem_centralizer_singleton_iff.1 h1

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore.BM in
/-- The involution `uC` is nontrivial. -/
theorem uC_ne_one : uC ≠ 1 := by
  intro h
  have := (CFSG.HardMathSupport.Dickson.Sec6.I1431.involution_of_isConj_tGmat (t := tGmat)
    (IsConj.refl tGmat)).2
  exact this (congrArg Subtype.val h)

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore.BM in
/-- **`hcard` from the M-3B data.** -/
theorem exists_t0 (c u0 tbw : Gmat) (H0 : Subgroup Gmat)
    (hH0 : Subgroup.centralizer ({tbw} : Set Gmat) = H0) (hu0H : u0 ∈ H0)
    (hc : c * tGmat * c⁻¹ = u0) (ht3 : tbw ^ 3 = 1) (ht1 : tbw ≠ 1)
    (hcardu : Nat.card ↥(H0 ⊓ Subgroup.centralizer ({u0} : Set Gmat)) = 2 ^ 14 * 3 ^ 13 * 5) :
    ∃ t0 : ↥(cent tGmat), t0 ^ 3 = 1 ∧ t0 ≠ 1 ∧ (t0 : Gmat) = c⁻¹ * tbw * c ∧
      Nat.card ↥(Subgroup.centralizer ({πB t0} : Set CFSG.Blueprint.NativeSporadic.B)) = 65303470080 := by
  have hu0 : tGmat = c⁻¹ * u0 * c := by rw [← hc]; group
  have hcomm : u0 * tbw = tbw * u0 := by
    rw [← hH0] at hu0H
    exact Subgroup.mem_centralizer_singleton_iff.1 hu0H
  have hmem : c⁻¹ * tbw * c ∈ cent tGmat := by
    rw [Subgroup.mem_centralizer_singleton_iff, hu0]
    calc c⁻¹ * tbw * c * (c⁻¹ * u0 * c) = c⁻¹ * (tbw * u0) * c := by group
      _ = c⁻¹ * (u0 * tbw) * c := by rw [hcomm]
      _ = (c⁻¹ * u0 * c) * (c⁻¹ * tbw * c) := by group
  refine ⟨⟨c⁻¹ * tbw * c, hmem⟩, ?_, ?_, rfl, ?_⟩
  · apply Subtype.ext
    show (c⁻¹ * tbw * c) ^ 3 = 1
    have := conj_pow (a := c⁻¹) (b := tbw) (i := 3)
    simp only [inv_inv] at this
    rw [this, ht3]; group
  · intro h
    apply ht1
    have h' := congrArg Subtype.val h
    have : c⁻¹ * tbw * c = 1 := h'
    calc tbw = c * (c⁻¹ * tbw * c) * c⁻¹ := by group
      _ = 1 := by rw [this]; group
  · set t0 : ↥(cent tGmat) := ⟨c⁻¹ * tbw * c, hmem⟩ with ht0
    have ht03 : t0 ^ 3 = 1 := by
      apply Subtype.ext
      show (c⁻¹ * tbw * c) ^ 3 = 1
      have := conj_pow (a := c⁻¹) (b := tbw) (i := 3)
      simp only [inv_inv] at this
      rw [this, ht3]; group
    have hq := card_cent_quot πB πB_surj πB_ker uC_sq uC_ne_one uC_central ht03
    have h1 := card_cent_in_cent tGmat t0
    have h2 : Nat.card ↥(Subgroup.centralizer ({t0.1} : Set Gmat) ⊓ Subgroup.centralizer ({tGmat} : Set Gmat)) =
        2 ^ 14 * 3 ^ 13 * 5 := by
      have e1 : (t0.1 : Gmat) = c⁻¹ * tbw * c := rfl
      rw [e1, hu0, card_cent_inf_conj c tbw u0, hH0]
      exact hcardu
    have h3 : Nat.card ↥(Subgroup.centralizer ({t0} : Set ↥(cent tGmat))) = 2 ^ 14 * 3 ^ 13 * 5 :=
      h1.trans h2
    rw [h3] at hq
    omega

end CFSG.LeanEval.Ore.BD.B3B
