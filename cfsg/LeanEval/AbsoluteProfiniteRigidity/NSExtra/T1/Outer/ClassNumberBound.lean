module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Lie.ClassNumberDef
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.ClassNumberExt
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.CenterBound
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.QuasirandomSub

/-!
# T1, outer route: `LieClassNumberBound` from the weak Landazuri–Seitz bound and the class number
bound `k(S/Z) ≤ C q^(c(r+1))`.

Blueprint node: `LCN` (`lieClassNumberBound_of_poly`) in `BLUEPRINT.md`; see also
`BLUEPRINT-ClassNumber.md` and `BLUEPRINT-LSClassNumber.md`.
Main result: `lieClassNumberBound_of_poly`, class number `k(S) ≤ C m^s` in terms of the
quasirandomness degree `m`, from `LieQuasirandomWeak` and `LieClassNumberPoly`.
References: Landazuri–Seitz (minimal degrees of projective representations), Liebeck–Shalev and
Fulman–Guralnick (class number bounds); Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv:1102.3037).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

open NikolovSegal.T1 (untwistedRank)

/-- Every group is `1`-quasirandom (representations of dimension `0` are trivial). -/
theorem isQuasirandom_one_poly (G : Type*) [Group G] : IsQuasirandom G 1 := by
  intro n hn ρ
  obtain rfl : n = 0 := by omega
  exact MonoidHom.ext fun x => Units.ext (Subsingleton.elim _ _)

/-- A quasirandomness degree can always be taken to be at least `1`. -/
theorem IsQuasirandom.max_one {G : Type*} [Group G] {m : ℕ} (h : IsQuasirandom G m) :
    IsQuasirandom G (max m 1) := by
  rcases le_total m 1 with hm | hm
  · rw [max_eq_right hm]; exact isQuasirandom_one_poly G
  · rwa [max_eq_left hm]

/-- `LieClassNumberBound` from the weak Landazuri–Seitz bound and polynomial class numbers. -/
theorem lieClassNumberBound_of_poly (hLS : LieQuasirandomWeak.{u}) (hk : LieClassNumberPoly) :
    LieClassNumberBound.{u} := by
  obtain ⟨C, c, hC⟩ := hk
  obtain ⟨C0, hC0⟩ := card_center_le_of_lie.{u}
  refine ⟨C0 * C * 10 ^ (10 * c + 10), 10 * c + 10, fun d S _ _ hS e => ?_⟩
  obtain ⟨m, hq, hm⟩ := hLS d S hS e
  set r := untwistedRank d.1
  set q := d.fieldOrder
  refine ⟨max m 1, le_max_right _ _, IsQuasirandom.max_one hq, ?_⟩
  have hq2 : 2 ≤ q := d.1.one_lt_fieldOrder
  set M := 10 * max m 1 with hM
  -- `q^(r+1) ≤ M^10`
  have hQ : q ^ (r + 1) ≤ M ^ 10 := by
    have h1 : ((q : ℝ) ^ (((r : ℝ) + 1) / 10)) ^ 10 = ((q ^ (r + 1) : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have : (((r : ℝ) + 1) / 10) * ((10 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [this, Real.rpow_natCast]; push_cast; rfl
    have h2 : (10 * (m : ℝ)) ≤ M := by
      have : 10 * m ≤ M := by rw [hM]; exact Nat.mul_le_mul_left _ (le_max_left _ _)
      exact_mod_cast this
    have h3 : ((q ^ (r + 1) : ℕ) : ℝ) ≤ (M : ℝ) ^ 10 := by
      rw [← h1]
      exact pow_le_pow_left₀ (by positivity) (hm.trans h2) 10
    exact_mod_cast h3
  have hr : r + 1 ≤ q ^ (r + 1) :=
    ((Nat.lt_pow_self (by omega : 1 < q)).le)
  have hZ := hC0 d S hS e
  have h1 := card_conjClasses_le_center_mul (G := S)
  rw [card_conjClasses_congr e] at h1
  have hk := hC d
  rw [mul_comm c, pow_mul] at hk
  have hk2 : Nat.card (ConjClasses d.Group) ≤ C * (M ^ 10) ^ c :=
    hk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ c))
  have hz : Nat.card (Subgroup.center S) ≤ C0 * M ^ 10 :=
    hZ.trans (Nat.mul_le_mul_left _ (hr.trans hQ))
  calc Nat.card (ConjClasses S)
      ≤ (C0 * M ^ 10) * (C * (M ^ 10) ^ c) := h1.trans (Nat.mul_le_mul hz hk2)
    _ = C0 * C * M ^ (10 * c + 10) := by ring_nf
    _ = C0 * C * 10 ^ (10 * c + 10) * max m 1 ^ (10 * c + 10) := by
        rw [hM, mul_pow]; ring

end NikolovSegal.KeyThm.T1
