module

public import LeanEval.FiveTransitive.Hyp
public import LeanEval.FiveTransitive.SporadicExtra
public import LeanEval.FiveTransitive.SporadicCert
public import CFSG.Permutation.FiveTransitive.Reduction
public import CFSG.HardMathSupport.Timmesfeld.Proving.SporadicOuterLeTwo
public import CFSG.HardMathSupport.Solomon.Coordinator.SporOrders
public import CFSG.HardMathSupport.Timmesfeld.Tables.Multiplier.Fields

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

open CFSG.AGLEmbedding (sporOrd)

/-- Search bound: past `sporBnd s`, `(n)_5 > 2|N|`. -/
def sporBnd : TauCeti.SporadicName → ℕ
  | .J4 => 11168 | .He => 98 | .Ru => 199 | .Suz => 248 | .ONan => 250 | .Co1 => 6084
  | .Co2 => 613 | .Co3 => 253 | .Fi22 => 667 | .Fi23 => 6063 | .Fi24Prime => 75851
  | .HN => 889 | .Ly => 2532 | .Th => 2832 | .B => 0 | .M => 0 | _ => 81

def sporCheck (s : TauCeti.SporadicName) : Bool :=
  decide (2 * sporOrd s < (sporBnd s).descFactorial 5) &&
    (List.range (sporBnd s)).all fun n => decide (n < 81) || 2 * sporOrd s % n.descFactorial 5 != 0

theorem sporCheck_all : ∀ s : TauCeti.SporadicName, s = .B ∨ s = .M ∨ sporCheck s = true := by
  decide +kernel

theorem not_dvd_of_ne_BM {s : TauCeti.SporadicName} (hB : s ≠ .B) (hM : s ≠ .M) {n : ℕ}
    (hn : 81 ≤ n) : ¬ n.descFactorial 5 ∣ 2 * sporOrd s := by
  intro hd
  rcases sporCheck_all s with h | h | h
  · exact hB h
  · exact hM h
  simp only [sporCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  have hpos : 0 < 2 * sporOrd s := by cases s <;> simp [sporOrd]
  have hle := Nat.le_of_dvd hpos hd
  by_cases hlt : n < sporBnd s
  · have := h2 n hlt
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
    rcases this with h | h
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hd)
  · have := Nat.descFactorial_le 5 (not_lt.mp hlt)
    omega

theorem SocleSetup.descFactorial_dvd_sporadic {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (s : TauCeti.SporadicName) (e : N ≃* (TauCeti.CFSGIndex.sporadic s).Group) :
    (Fintype.card X).descFactorial 5 ∣ 2 * sporOrd s := by
  haveI := h.normal
  haveI := h.simple
  have hnc : ∃ a b : N, a * b ≠ b * a := by
    by_contra hc
    push Not at hc
    exact h.nonabelian ⟨⟨fun a b => hc a b⟩⟩
  have hout := CFSG.HardMathSupport.Timmesfeld.Proving.sporadicOuterLeTwo_holds N h.simple
    hnc s ⟨e⟩
  have hcard : Nat.card N = sporOrd s :=
    (Nat.card_congr e.toEquiv).trans
      (CFSG.HardMathSupport.Solomon.Coordinator.sporadicOrdersTable_holds s)
  have hmul := CFSG.HardMathSupport.Timmesfeld.Tables.Multiplier.card_mulAut_of_simple hnc
  have hP : (Fintype.card X).descFactorial 5 ∣ Nat.card P :=
    CFSG.FiveTransitive.descFactorial_dvd_card_of_isMultiplyPretransitive P X 5
      (by have := h.card_ge; omega) h.five
  have hPA : Nat.card P ∣ Nat.card (MulAut N) := by
    have hinj := h.conj_injective
    rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  have hOpos : 0 < Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer N) :=
    Nat.card_pos
  have hO : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer N) ∣ 2 := by
    interval_cases hk : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer N) <;> simp
  refine hP.trans (hPA.trans ?_)
  rw [hmul, hcard]
  exact Nat.mul_dvd_mul_right hO _

/-- **Node SPOR.** The 4-transitive simple socle of a 5-transitive group of degree `≥ 81` not
containing `Alt(X)` is not a sporadic group. `ih` is the classification in smaller degrees (available by strong
induction in node LD). -/
theorem SocleSetup.not_sporadic (hCFSG : TauCeti.ClassificationStatement.{0})
    {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (ih : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Q : Subgroup (Perm Y)),
      5 ≤ Fintype.card Y → Fintype.card Y < Fintype.card X → IsMultiplyPretransitive Q Y 5 →
      alternatingGroup Y ≤ Q ∨ (Fintype.card Y = 12 ∧ Nat.card Q = 95040) ∨
        (Fintype.card Y = 24 ∧ Nat.card Q = 244823040))
    (s : TauCeti.SporadicName) (e : N ≃* (TauCeti.CFSGIndex.sporadic s).Group) : False := by
  have hd := h.descFactorial_dvd_sporadic s e
  by_cases hB : s = .B
  · subst hB
    have h12 := h.two_pow_twelve_le_baby e
    exact not_dvd_B (n := Fintype.card X) (by omega) (by simpa [sporOrd] using hd)
  by_cases hM : s = .M
  · subst hM
    have h13 := h.two_pow_thirteen_le_monster e
    exact not_dvd_M (n := Fintype.card X) (by omega) (by simpa [sporOrd] using hd)
  exact not_dvd_of_ne_BM hB hM h.card_ge hd

end CFSG.Applications.LeanEval.FiveTransitive
