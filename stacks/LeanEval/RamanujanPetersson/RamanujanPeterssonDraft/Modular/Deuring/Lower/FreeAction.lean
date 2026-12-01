module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Bridge.EndIndex
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.LocalTate
public import Mathlib.RingTheory.ClassGroup.Basic
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Defs
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Reps
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Torsion
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Quotient
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.EndRing
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Iso

set_option maxSynthPendingDepth 3

/-!
# `Pic(O)` acts freely (node L-P)

For `E` ordinary with `O = End_F(E)` and an invertible ideal `𝔞 ⊆ O` prime to `p` (every class
has one), `E[𝔞] = ⋂_{α ∈ 𝔞} ker α` is a Frobenius-stable finite subgroup of order `N(𝔞)`
(L10′); the Vélu quotient `E_𝔞 = E/E[𝔞]` is over `F`, has the same trace (isogenous: TauCeti
`Isogeny.pointCount_eq`) and `End_F(E_𝔞) = O` (`𝔞` proper); `E_𝔞 ≅ E_𝔟` (over `F`) iff
`[𝔞] = [𝔟]` (an isomorphism gives `λ ∈ K` with `𝔟 = λ𝔞`; Waterhouse 1969 Thm 3.11, 3.15, 5.3).
Hence the curves of trace `t` with index `f_x` number at least `#Cl(O)`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Finset

/-- **Node L-P.** `X` a complete set of representatives of the `F`-isomorphism classes of
nonsingular short curves of trace `t = a_{E_x}`: at least `#Cl(End_F(E_x))` of them have the
index of `x`. -/
theorem card_classGroup_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (x : GaloisField p n × GaloisField p n) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p)
    (X : Finset (GaloisField p n × GaloisField p n))
    (hcomplete : ∀ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 →
      traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) →
      ∃ z ∈ X, ∃ u : (GaloisField p n)ˣ, scaleAB u z = y)
    (hX : ∀ z ∈ X, 4 * z.1 ^ 3 + 27 * z.2 ^ 2 ≠ 0 ∧
      traceFrob (shortW z.1 z.2) = traceFrob (shortW x.1 x.2))
    (hdist : ∀ z ∈ X, ∀ w ∈ X, ∀ u : (GaloisField p n)ˣ, scaleAB u z = w → z = w) :
    Nat.card (ClassGroup (TauCeti.OrdinaryEnd hW)) ≤ #{z ∈ X | endIndex z = endIndex x} := by
  classical
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hp2 : 2 < p := by omega
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2)
    omega
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((3 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 h2)
    omega
  -- an invertible integral representative prime to `p` of every class
  choose 𝔞 h𝔞 hcl hcop using fun c => exists_rep_coprime x hW c
  have hcard : ∀ c, Nat.card (torsionIdeal x hW (𝔞 c)) = Nat.card (TauCeti.OrdinaryEnd hW ⧸ 𝔞 c) :=
    fun c => card_torsionIdeal hp5 x hW (𝔞 c) (h𝔞 c) (hcop c)
  have hfin : ∀ c, Finite (torsionIdeal x hW (𝔞 c)) := fun c => by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard c]
    intro h0
    have := hcop c
    rw [h0, Nat.coprime_zero_left] at this
    exact (Fact.out : p.Prime).one_lt.ne' this
  -- the quotient curves
  choose y hy φ hker using fun c =>
    exists_quotient hp5 h2 x hx (torsionIdeal x hW (𝔞 c)) (hfin c)
      (by rw [hcard c]; exact hcop c)
      (fun P hP => act_mem_torsionIdeal x hW (𝔞 c) _ hP)
  haveI hell : ∀ c, (shortW (y c).1 (y c).2).IsElliptic := fun c =>
    shortW_isElliptic h2 _ _ (hy c)
  -- representatives
  have hrep : ∀ c, ∃ z ∈ X, ∃ u : (GaloisField p n)ˣ, scaleAB u z = y c := fun c =>
    hcomplete (y c) (hy c) (traceFrob_eq_of_isogeny x (y c) (φ c))
  choose z hzX u hu using hrep
  have hidx : ∀ c, endIndex (z c) = endIndex x := fun c =>
    (endIndex_eq_of_scaleAB (z c) (y c) (u c) (hu c) (hX _ (hzX c)).1).trans
      (endIndex_quotient hp5 x (y c) hW (𝔞 c) (h𝔞 c) (hcop c) (φ c) (hker c).1
        (by rw [(hker c).2, hcard c]; exact hcop c))
  let Φ : ClassGroup (TauCeti.OrdinaryEnd hW) → {w // w ∈ X.filter fun w => endIndex w = endIndex x} :=
    fun c => ⟨z c, Finset.mem_filter.2 ⟨hzX c, hidx c⟩⟩
  have hinj : Function.Injective Φ := by
    intro c₁ c₂ h
    have hz : z c₁ = z c₂ := congrArg Subtype.val h
    -- `y c₂ = scaleAB (u c₂ * (u c₁)⁻¹) (y c₁)`
    have hs : scaleAB (u c₂ * (u c₁)⁻¹) (y c₁) = y c₂ := by
      rw [← hu c₁, ← hu c₂, hz]
      simp only [scaleAB, Units.val_mul, Units.val_inv_eq_inv_val, Prod.mk.injEq]
      have h1 : ((u c₁ : GaloisField p n)) ≠ 0 := (u c₁).ne_zero
      constructor <;> field_simp
    obtain ⟨θ, hθ⟩ := exists_degree_one_of_scaleAB (y c₁) (y c₂) _ hs
    have := invClass_eq_of_iso hp5 h2 x (y c₁) (y c₂) hW (𝔞 c₁) (𝔞 c₂) (h𝔞 c₁) (h𝔞 c₂)
      (hcop c₁) (hcop c₂) (φ c₁) (φ c₂) (hker c₁).1 (hker c₂).1
      ((hker c₁).2.trans (hcard c₁)) ((hker c₂).2.trans (hcard c₂)) θ hθ
    rw [hcl c₁, hcl c₂] at this
    exact this
  calc Nat.card (ClassGroup (TauCeti.OrdinaryEnd hW))
      ≤ Nat.card {w // w ∈ X.filter fun w => endIndex w = endIndex x} :=
        Nat.card_le_card_of_injective Φ hinj
    _ = #{z ∈ X | endIndex z = endIndex x} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end RamanujanPetersson
