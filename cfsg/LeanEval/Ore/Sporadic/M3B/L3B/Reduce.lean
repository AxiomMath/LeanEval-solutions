module

public import LeanEval.Ore.Sporadic.M3B.FixZW
public import LeanEval.Ore.Sporadic.M3B.Main
public import LeanEval.Ore.Sporadic.M3B.SylowFus
public import LeanEval.Ore.Sporadic.MLoc.CgenSplit
public import CFSG.Monster.Existence.TwoB

/-!
# L3B, piece 1: reduction to `H0` and the 2B mechanism

* `cgL3B_of_core`: `CgL3B` from `L3Bcore`, the statement for pairs `(g, t')` both in `H0 = C(tbw)`.
* `twoB_of_mfix`: an involution of `H0` whose `ρ`-fixed space is not 8-dimensional is
  `M`-conjugate to `xGmat` (2B); the M-3B analogue of P14.
* `noHmat_false`: such an involution commuting with `g` gives an `HmatG`-conjugate of `g`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7

/-- The core of `CgL3B`: both `g` and `t'` (a 2A conjugate of `tGmat`) lie in `H0 = C(tbw)`. -/
def L3Bcore : Prop := ∀ g t' : Gmat, g ∈ M3B.H0 → t' ∈ M3B.H0 → IsConj tGmat t' → g * t' = t' * g →
  tbw ∈ Subgroup.zpowers g → (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) → ¬ GoodRoot g →
    ¬ IsConj g (g * t') → orderOf g = 27 ∨ orderOf g = 54

/-- `GoodRoot` is stable under conjugation. -/
theorem goodRoot_conj {g c : Gmat} (h : GoodRoot (c⁻¹ * g * c)) : GoodRoot g := by
  obtain ⟨t, ht, h1, hc⟩ := h
  refine ⟨c * t * c⁻¹, ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    have := map_zpow (MulAut.conj c) (c⁻¹ * g * c) k
    simpa [MulAut.conj_apply, mul_assoc] using this.symm
  · intro h; apply h1
    have : t = c⁻¹ * (c * t * c⁻¹) * c := by group
    rw [this, h]; group
  · have key : ∀ s : Gmat, IsConj s t → IsConj s (c * t * c⁻¹) := fun s hs =>
      hs.trans (isConj_iff.2 ⟨c, rfl⟩)
    rcases hc with h | h | h | h | h <;> [exact Or.inl (key _ h); exact Or.inr (Or.inl (key _ h));
      exact Or.inr (Or.inr (Or.inl (key _ h))); exact Or.inr (Or.inr (Or.inr (Or.inl (key _ h))));
      exact Or.inr (Or.inr (Or.inr (Or.inr (key _ h))))]

/-- **L3B (a).** `CgL3B` from the core statement and `C(tbw) = H0` (P18). -/
theorem cgL3B_of_core (hC : Subgroup.centralizer ({tbw} : Set Gmat) = M3B.H0) (hcore : L3Bcore) :
    CgL3B := by
  intro g hg y hy hy3 hconj
  obtain ⟨hgC, hnH, hgr, hnc⟩ := hg
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  -- g' = c⁻¹ g c, t' = c⁻¹ tGmat c
  have hgt : g * tGmat = tGmat * g := by
    have := Subgroup.mem_centralizer_iff.mp hgC tGmat (Set.mem_singleton _)
    exact this.symm
  have hcomm' : (c⁻¹ * g * c) * (c⁻¹ * tGmat * c) = (c⁻¹ * tGmat * c) * (c⁻¹ * g * c) := by
    calc (c⁻¹ * g * c) * (c⁻¹ * tGmat * c) = c⁻¹ * (g * tGmat) * c := by group
      _ = c⁻¹ * (tGmat * g) * c := by rw [hgt]
      _ = _ := by group
  have htb : tbw ∈ Subgroup.zpowers (c⁻¹ * g * c) := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    have h1 := map_zpow (MulAut.conj c⁻¹) g k
    have h2 : tbw = c⁻¹ * (c * tbw * c⁻¹) * c := by group
    rw [h2, hc]
    simpa [MulAut.conj_apply, mul_assoc] using h1.symm
  have hg'H : c⁻¹ * g * c ∈ M3B.H0 := by
    rw [← hC, Subgroup.mem_centralizer_iff]
    intro m hm
    rw [Set.mem_singleton_iff.mp hm]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp htb
    rw [← hk]
    exact ((Commute.refl _).zpow_left k).symm.eq.symm
  have ht'H : c⁻¹ * tGmat * c ∈ M3B.H0 := by
    rw [← hC, Subgroup.mem_centralizer_iff]
    intro m hm
    rw [Set.mem_singleton_iff.mp hm]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp htb
    rw [← hk]
    exact (Commute.zpow_left (show Commute (c⁻¹ * g * c) (c⁻¹ * tGmat * c) from hcomm') k).eq
  have hconjt : IsConj tGmat (c⁻¹ * tGmat * c) := isConj_iff.2 ⟨c⁻¹, by group⟩
  have hnH' : ∀ d : Gmat, d * (c⁻¹ * g * c) * d⁻¹ ∉ HmatG := by
    intro d hd
    apply hnH (d * c⁻¹)
    have : d * c⁻¹ * g * (d * c⁻¹)⁻¹ = d * (c⁻¹ * g * c) * d⁻¹ := by group
    rwa [mul_assoc d c⁻¹ g, this] at *
  have hnc' : ¬ IsConj (c⁻¹ * g * c) (c⁻¹ * g * c * (c⁻¹ * tGmat * c)) := by
    intro h
    apply hnc
    obtain ⟨d, hd⟩ := isConj_iff.mp h
    refine isConj_iff.2 ⟨c * d * c⁻¹, ?_⟩
    have : c⁻¹ * g * c * (c⁻¹ * tGmat * c) = c⁻¹ * (g * tGmat) * c := by group
    rw [this] at hd
    calc c * d * c⁻¹ * g * (c * d * c⁻¹)⁻¹ = c * (d * (c⁻¹ * g * c) * d⁻¹) * c⁻¹ := by group
      _ = c * (c⁻¹ * (g * tGmat) * c) * c⁻¹ := by rw [hd]
      _ = g * tGmat := by group
  have := hcore _ _ hg'H ht'H hconjt hcomm' htb hnH' (fun h => hgr (goodRoot_conj h)) hnc'
  rwa [M3B.orderOf_conj_eq] at this

end CFSG.LeanEval.Ore.M
