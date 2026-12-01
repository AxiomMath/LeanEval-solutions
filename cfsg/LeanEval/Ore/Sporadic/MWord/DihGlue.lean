module

public import LeanEval.Ore.Sporadic.Local.DihCover
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat

public section

/-! # Dihedral-type cover of order-`2p` elements of `Gmat`

`Gmat` is the Monster-type group with distinguished involution `tGmat` (centraliser of order
`2 · |Baby|`).  From word identities in its generators one gets that every element `h` of order `2p`
with `h ^ p` conjugate to `tGmat` is a commutator: `dih_cover` for primes `p ≠ 2` (with
`p² ∤ 2 |Baby|`) and `dih_single_cover` for a single class of order `2q`, `q` odd (e.g. class `50A`),
given a cover of the order-`q` elements of `C(tGmat)`.  The word identities are supplied by the
generated `Dih*` data modules.
-/

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MWord.DihGlue

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open CFSG.LeanEval.Ore
  CFSG.AGLEmbedding.Norton.MON5_7 CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat CFSG.YGroups.Y443 CFSG.YGroups.Y443Native

theorem gw_flatten_replicate (w : List Native.Gen) (n : ℕ) :
    gw (List.replicate n w).flatten = gw w ^ n := by
  induction n with
  | zero => simp [gw_nil]
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, gw_append, ih, pow_succ]

/-- Order-`2p` elements of `Gmat` with `2A` `p`-th power are commutators, from word identities for
`g = wG`, `b = wB`, `c = wC` (`b` inverts `g`, `c b c⁻¹ = g b`, `g ^ p = tStar`, `g ^ 2 ≠ 1`). -/
theorem dih_cover {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (wB wG wC wGi : List Native.Gen)
    (e0 : gw (wG ++ wGi) = gw []) (e1 : gw (wB ++ wB) = gw [])
    (e2 : gw (wB ++ wG ++ wB) = gw wGi) (e3 : gw (wB ++ wC) = gw (wC ++ wB ++ wG))
    (e4 : gw (List.replicate p wG).flatten = gw tStarW) (e5 : gw (tStarW ++ tStarW) = gw [])
    (hne : gw (wG ++ wG) ≠ gw []) (hnd : ¬ p ^ 2 ∣ 2 * monsterBabyOrder)
    (h : Gmat) (hh : orderOf h = 2 * p) (hc : IsConj (h ^ p) tGmat) :
    h ∈ commutatorSet Gmat := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hGi : gw wGi = (gw wG)⁻¹ := by
    rw [gw_append, gw_nil] at e0; exact eq_inv_of_mul_eq_one_left e0
  have hB : gw wB * gw wB = 1 := by simpa [gw_append, gw_nil] using e1
  have hBi : (gw wB)⁻¹ = gw wB := inv_eq_of_mul_eq_one_right hB
  have hinv : gw wB * gw wG * (gw wB)⁻¹ = (gw wG)⁻¹ := by
    rw [hBi, ← hGi, ← e2]; simp [gw_append, mul_assoc]
  have hc' : gw wC * gw wB * (gw wC)⁻¹ = gw wG * gw wB := by
    rw [mul_inv_eq_iff_eq_mul]; simp only [gw_append, mul_assoc] at e3 ⊢; exact e3
  have hGp : gw wG ^ p = tGmat := by
    rw [← gw_flatten_replicate, e4, gw_tStarW]
  have htt : tGmat * tGmat = 1 := by
    have := e5; rw [gw_append, gw_tStarW, gw_nil] at this; exact this
  have g2p : gw wG ^ (2 * p) = 1 := by rw [mul_comm, pow_mul, hGp, sq]; exact htt
  have hg2 : gw wG ^ 2 ≠ 1 := by
    intro h0; apply hne; rw [gw_append, gw_nil, ← sq]; exact h0
  have hh2 : h ^ 2 ≠ 1 := by
    intro h0
    have := orderOf_dvd_of_pow_eq_one h0
    rw [hh] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := hp.two_le
    omega
  have hnd' : ¬ p ^ 2 ∣ Nat.card (Subgroup.centralizer ({gw wG ^ p} : Set Gmat)) := by
    rw [hGp, natCard_centralizer_tGmat]; exact hnd
  exact mem_commutatorSet_of_dih_sylow hp hp2 (gw wG) (gw wB) (gw wC) hinv hc' g2p hg2 hnd' h hh2
    (by rw [hGp]; exact hc)

/-- Single-class variant (order `2q`, `q` odd, e.g. 50a with `q = 25`): the cover of order-`q`
elements of `C(g^q)` is the hypothesis `hcov`. -/
theorem dih_single_cover {q : ℕ} (hq : q % 2 = 1) (wB wG wC wGi : List Native.Gen)
    (e0 : gw (wG ++ wGi) = gw []) (e1 : gw (wB ++ wB) = gw [])
    (e2 : gw (wB ++ wG ++ wB) = gw wGi) (e3 : gw (wB ++ wC) = gw (wC ++ wB ++ wG))
    (e4 : gw (List.replicate q wG).flatten = gw tStarW) (e5 : gw (tStarW ++ tStarW) = gw [])
    (hcov : ∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = q →
      ∃ x ∈ Subgroup.centralizer ({tGmat} : Set Gmat), x * y * x⁻¹ = gw wG ^ (q + 1))
    (h : Gmat) (hh : orderOf h = 2 * q) (hc : IsConj (h ^ q) tGmat) :
    h ∈ commutatorSet Gmat := by
  have hGi : gw wGi = (gw wG)⁻¹ := by
    rw [gw_append, gw_nil] at e0; exact eq_inv_of_mul_eq_one_left e0
  have hB : gw wB * gw wB = 1 := by simpa [gw_append, gw_nil] using e1
  have hBi : (gw wB)⁻¹ = gw wB := inv_eq_of_mul_eq_one_right hB
  have hinv : gw wB * gw wG * (gw wB)⁻¹ = (gw wG)⁻¹ := by
    rw [hBi, ← hGi, ← e2]; simp [gw_append, mul_assoc]
  have hc' : gw wC * gw wB * (gw wC)⁻¹ = gw wG * gw wB := by
    rw [mul_inv_eq_iff_eq_mul]; simp only [gw_append, mul_assoc] at e3 ⊢; exact e3
  have hGp : gw wG ^ q = tGmat := by
    rw [← gw_flatten_replicate, e4, gw_tStarW]
  have htt : tGmat * tGmat = 1 := by
    have := e5; rw [gw_append, gw_tStarW, gw_nil] at this; exact this
  have g2p : gw wG ^ (2 * q) = 1 := by rw [mul_comm, pow_mul, hGp, sq]; exact htt
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  refine mem_commutatorSet_of_dih_single hq (gw wG) (gw wB) (gw wC) hinv hc' g2p ?_ h hh
    (by rw [hGp]; exact hc)
  rw [hGp]; exact hcov

end CFSG.Applications.LeanEval.Ore.Sporadic.MWord.DihGlue
