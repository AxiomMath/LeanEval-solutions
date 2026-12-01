module

public import LeanEval.Ore.Sporadic.Th3B.Blocks81

/-!
# Th, 3B: the 72-element class of the block permutation of `g = rep27b`

`CLT` is closed under conjugation by the block permutations of the letters (`cls_gen`), contains `PGL`
(`pg_in`) and does not contain `PHL` (`ph_out`).  `Good c`: `c` acts on `X` with a block permutation `σ`
(inverse `σ'`) such that conjugation by `σ`, `σ'` preserves `CLT`; `Good` holds for all of `⟨c1,c2⟩`.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.Th3B

open CFSG.Sporadic.Th

/-- `CLT` is closed under conjugation by the letters -/
theorem cls_gen : ((List.range 4).all fun l => CLT.all fun π =>
    CLT.contains ((List.range 81).map fun b => sg (INV l) (π.getD (sg l b) 0))) = true := by
  decide +kernel

theorem cls_lt : (CLT.all fun π => (List.range 81).all fun b => Nat.blt (π.getD b 0) 81) = true := by
  decide +kernel

theorem cls_len : (CLT.all fun π => Nat.beq π.length 81) = true := by decide +kernel

theorem pg_in : CLT.contains PGL = true := by decide +kernel
theorem ph_out : CLT.contains PHL = false := by decide +kernel
theorem pg_len : PGL.length = 81 := by decide +kernel
theorem ph_len : PHL.length = 81 := by decide +kernel

theorem cls_gen' {l : ℕ} (hl : l < 4) {π : List ℕ} (hπ : π ∈ CLT) :
    ∃ π' ∈ CLT, ∀ b < 81, sg (INV l) (π.getD (sg l b) 0) = π'.getD b 0 := by
  have h1 := List.all_eq_true.1 cls_gen l (List.mem_range.2 hl)
  have h2 := List.all_eq_true.1 h1 π hπ
  refine ⟨_, List.contains_iff_mem.1 h2, fun b hb => ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]

theorem cls_lt' {π : List ℕ} (hπ : π ∈ CLT) {b : ℕ} (hb : b < 81) : π.getD b 0 < 81 := by
  have h1 := List.all_eq_true.1 cls_lt π hπ
  have h2 := List.all_eq_true.1 h1 b (List.mem_range.2 hb)
  simpa using h2

/-- `c` acts on the points with a block permutation `σ` (inverse `σ'`), and `CLT` is stable under conjugation -/
@[expose] def Good (c : J) : Prop :=
  ∃ σ σ' : ℕ → ℕ,
    (∀ b < 81, σ b < 81 ∧ σ' b < 81 ∧ σ' (σ b) = b ∧ σ (σ' b) = b) ∧
    (∀ p, JA.dom p → ∃ q, JA.rel c p q) ∧ (∀ q, JA.dom q → ∃ p, JA.rel c p q) ∧
    (∀ p q, JA.rel c p q → bt q = σ (bt p)) ∧
    (∀ π ∈ CLT, ∃ π' ∈ CLT, ∀ b < 81, σ' (π.getD (σ b) 0) = π'.getD b 0) ∧
    (∀ π ∈ CLT, ∃ π' ∈ CLT, ∀ b < 81, σ (π.getD (σ' b) 0) = π'.getD b 0)

theorem good_one : Good 1 := by
  refine ⟨id, id, fun b hb => ⟨hb, hb, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; exact ⟨p, JA.one hp⟩
  · intro q hq; exact ⟨q, JA.one hq⟩
  · intro p q h
    have h1 := JA.one (JA.dom_l h)
    rw [JA.func h h1]
    rfl
  · intro π hπ; exact ⟨π, hπ, fun b hb => rfl⟩
  · intro π hπ; exact ⟨π, hπ, fun b hb => rfl⟩

theorem good_inv {c : J} (h : Good c) : Good c⁻¹ := by
  obtain ⟨σ, σ', hσ, ht, hs, hb, hc1, hc2⟩ := h
  refine ⟨σ', σ, fun b hb' => ?_, ?_, ?_, ?_, hc2, hc1⟩
  · obtain ⟨a, b, c', d⟩ := hσ b hb'
    exact ⟨b, a, d, c'⟩
  · intro p hp
    obtain ⟨q, hq⟩ := hs p hp
    exact ⟨q, JA.inv hq⟩
  · intro q hq
    obtain ⟨p, hp⟩ := ht q hq
    exact ⟨p, by simpa using JA.inv hp⟩
  · intro p q hpq
    have h1 : JA.rel c q p := by simpa using JA.inv hpq
    have hq : q < 729 := by have := JA.dom_l h1; simpa [JA, JAct, len_VL] using this
    have e := hb q p h1
    obtain ⟨-, -, e1, -⟩ := hσ (bt q) (bt_lt' hq)
    rw [e, e1]

theorem good_mul {a b : J} (ha : Good a) (hb : Good b) : Good (a * b) := by
  obtain ⟨σa, σa', hσa, ta, sa, ba, ca1, ca2⟩ := ha
  obtain ⟨σb, σb', hσb, tb, sb, bb, cb1, cb2⟩ := hb
  refine ⟨fun x => σb (σa x), fun x => σa' (σb' x), fun x hx => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hσa x hx
    obtain ⟨b1, b2, b3, b4⟩ := hσb x hx
    obtain ⟨c1, c2, c3, c4⟩ := hσa (σb' x) b2
    obtain ⟨d1, d2, d3, d4⟩ := hσb (σa x) a1
    refine ⟨d1, c2, ?_, ?_⟩
    · show σa' (σb' (σb (σa x))) = x
      rw [d3, a3]
    · show σb (σa (σa' (σb' x))) = x
      rw [c4, b4]
  · intro p hp
    obtain ⟨q, hq⟩ := ta p hp
    obtain ⟨r, hr⟩ := tb q (JA.dom_r hq)
    exact ⟨r, JA.mul hq hr⟩
  · intro r hr
    obtain ⟨q, hq⟩ := sb r hr
    obtain ⟨p, hp⟩ := sa q (JA.dom_l hq)
    exact ⟨p, JA.mul hp hq⟩
  · intro p r hpr
    obtain ⟨q, hq⟩ := ta p (JA.dom_l hpr)
    obtain ⟨r', hr'⟩ := tb q (JA.dom_r hq)
    rw [JA.func hpr (JA.mul hq hr')]
    show bt r' = σb (σa (bt p))
    rw [bb q r' hr', ba p q hq]
  · intro π hπ
    obtain ⟨π2, h2, e2⟩ := cb1 π hπ
    obtain ⟨π3, h3, e3⟩ := ca1 π2 h2
    refine ⟨π3, h3, fun x hx => ?_⟩
    show σa' (σb' (π.getD (σb (σa x)) 0)) = _
    rw [e2 (σa x) (hσa x hx).1, e3 x hx]
  · intro π hπ
    obtain ⟨π2, h2, e2⟩ := ca2 π hπ
    obtain ⟨π3, h3, e3⟩ := cb2 π2 h2
    refine ⟨π3, h3, fun x hx => ?_⟩
    show σb (σa (π.getD (σa' (σb' x)) 0)) = _
    rw [e2 (σb' x) (hσb x hx).2.1, e3 x hx]

theorem good_gen {l : ℕ} (hl : l < 4) : Good (cL l) := by
  have hl' : INV l < 4 := by unfold INV; omega
  have hll : INV (INV l) = l := by unfold INV; omega
  refine ⟨sg l, sg (INV l), fun b hb => ⟨sg_lt hl hb, sg_lt hl' hb, sg_inv hl hb, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := sg_inv hl' hb
    rwa [hll] at this
  · intro p hp; exact ⟨_, hTL l hl p hp⟩
  · intro q hq
    exact ⟨QL l q, by simpa using JA.inv (hQL l hl q hq)⟩
  · intro p q h
    have hp : p < 729 := by have := JA.dom_l h; simpa [JA, JAct, len_VL] using this
    rw [JA.func h (hTL l hl p (JA.dom_l h))]
    exact blk_gen' hl hp
  · intro π hπ
    obtain ⟨π', h', e⟩ := cls_gen' hl hπ
    exact ⟨π', h', e⟩
  · intro π hπ
    obtain ⟨π', h', e⟩ := cls_gen' hl' hπ
    refine ⟨π', h', fun b hb => ?_⟩
    rw [← e b hb, hll]

theorem good_Hc {c : J} (hc : c ∈ Hc) : Good c := by
  refine Subgroup.closure_induction (p := fun x _ => Good x) ?_ good_one (fun x y _ _ hx hy => good_mul hx hy)
    (fun x _ hx => good_inv hx) hc
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · have := good_gen (l := 0) (by omega); simpa [cL] using this
  · have := good_gen (l := 1) (by omega); simpa [cL] using this

end CFSG.LeanEval.Ore.Th3B
