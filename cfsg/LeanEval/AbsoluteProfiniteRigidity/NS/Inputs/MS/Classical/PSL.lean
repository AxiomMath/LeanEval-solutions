module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.SchemeCount
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.PSLComm
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.PSLSoc
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.PSLMinIndex
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismGeneration
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherLinearOuterOrder
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Mann–Shalev count for `PSL_n(q)`, `n ≥ 3` (Aschbacher-lite via natural schemes)

`BLUEPRINT-MSClassical.md`.  `S = PSL_n(K)` (corpus `LinearFlag.projectiveSL n K`), `V = K^n`.
For `L ≤ S` let `Ĺ = lift L ≤ SL_n(K)` be its preimage.  Three natural schemes cover all
characteristically simple `1 < L < S`:
* `scheme_nonSemisimple`: `V|Ĺ` not semisimple; `X L = Stab(soc V) ∩ Stab(rad V)` (soc / rad of
  `V` as `Ĺ`-module; the pair is natural under `GL`, field and inverse-transpose automorphisms,
  the latter swapping `soc(V*) = rad(V)^⊥`); orbits = `GL`-orbits on pairs of subspaces, given by
  `(dim W₁, dim W₂, dim W₁ ∩ W₂)`: `≤ (n+1)^3`.
* `scheme_commutant`: `V|Ĺ` semisimple with non-scalar commutant `C`; `X L = N_S(C)`; orbits:
  conjugacy classes of semisimple subalgebras `K ⊆ C ⊊ M_n(K)`, determined by the data
  `(m_i, e_i, μ_i)` of `C ≅ ∏ M_{m_i}(F_{q^{e_i}})` and the multiplicities in `V`: `≤ 6^n`.
* `scheme_absIrred`: `V|Ĺ` absolutely irreducible; `X L = N_S(L)`; orbits `≤ |K|^{c n}` (the deep
  leaf: absolutely irreducible subgroups of `SL_n(K)` with `Ĺ / Z` characteristically simple fall
  into `≤ |K|^{cn}` `GL`-classes: iso types via the CFSG catalogue, modules `≤ k(Ĺ)`, class
  numbers).
Automorphisms: `LinearFlag.automorphism_generation` (every automorphism is `conjAut A ∘ fieldAut σ ∘
dualAut^ε`).
-/

@[expose] public section

namespace NikolovSegal.MS.PSL

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag Matrix

universe u

variable {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The commutant of `H` in `M_n(K)` consists of scalars. -/
def IsScalarCommutant (H : Subgroup (SpecialLinearGroup (Fin n) K)) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) K, (∀ h ∈ H, X * (h : Matrix (Fin n) (Fin n) K) =
    (h : Matrix (Fin n) (Fin n) K) * X) → ∃ c : K, X = c • 1

/-- **Scheme 1** (C1 and the `p`-local case). -/
theorem scheme_nonSemisimple (hn : 3 ≤ n) :
    HasScheme {L : Subgroup (projectiveSL n K) | L ≠ ⊥ ∧ ¬ IsSemisimpleRep (lift L)}
      ((n + 1) ^ 3) := by
  classical
  refine ⟨XL, fun L hL => ⟨le_XL L, XL_ne_top hn L hL.2⟩,
    fun α L _ hα => XL_fixed hn α L hα, ?_⟩
  let D : Set (Subgroup (projectiveSL n K)) := {L | L ≠ ⊥ ∧ ¬ IsSemisimpleRep (lift L)}
  let f : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → Subgroup (projectiveSL n K) := fun t =>
    if h : ∃ L ∈ D, typ L = t then XL (Classical.choose h) else ⊥
  refine ⟨Set.range f, ?_, ?_⟩
  · have := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := f))
    simpa [Nat.card_prod, pow_succ, pow_zero, mul_assoc] using this
  · intro L hL
    have h : ∃ L' ∈ D, typ L' = typ L := ⟨L, hL, rfl⟩
    refine ⟨f (typ L), ⟨_, rfl⟩, ?_⟩
    simp only [f, dif_pos h]
    exact exists_conj_XL L _ (Classical.choose_spec h).2.symm

/-- **Scheme 2** (C2, C3, C4: the commutant). -/
theorem scheme_commutant (hn : 3 ≤ n) :
    HasScheme {L : Subgroup (projectiveSL n K) | L ≠ ⊥ ∧ IsSemisimpleRep (lift L) ∧
      ¬ IsScalarCommutant (lift L)} (6 ^ n) := by
  classical
  refine ⟨Comm.XC, ?_, ?_, ?_⟩
  · rintro L ⟨hL0, -, hnsc⟩
    exact ⟨Comm.le_XC L, Comm.XC_ne_top hn L hL0 hnsc⟩
  · intro α L _ hα
    obtain ⟨φ, hφ, rfl⟩ := Comm.exists_natural_descend hn α
    have := Comm.XC_map_natural hφ L
    rw [hα] at this
    exact this.symm
  · obtain ⟨R, hR, hcl⟩ := Comm.commutant_classes n K
    haveI := Comm.finite_subalgebra (n := n) (K := K)
    refine ⟨(fun C₀ => (Comm.normC C₀).map (proj n K)) '' R, ?_, ?_⟩
    · exact (Nat.card_image_le (Set.toFinite R)).trans hR
    · rintro L ⟨-, hss, -⟩
      obtain ⟨C₀, hC₀, A, hA⟩ := hcl (lift L) hss
      refine ⟨_, ⟨C₀, hC₀, rfl⟩, conjAut n K A, ?_⟩
      rw [← Comm.XC_conj, hA]
      rfl

/- **Scheme 3** (`scheme_absIrred`, C6, C7, C5, C8, S) lives in `AbsIrred.lean` (it imports this file). -/

/-- **Min index** of `PSL_n(K)`, `n ≥ 3` (true minimal index `(q^n-1)/(q-1)`, except `PSL_4(2) ≅
A_8` with `8`; any polynomial bound suffices).  Route: Landazuri–Seitz (`T1`, type `A`) and
`LieC.le_index_of_isQuasirandom` for large `q`; or the elementary orbit argument on the
transvection / root subgroups. -/
theorem minIndex (hn : 3 ≤ n) (H : Subgroup (projectiveSL n K)) (hH : H ≠ ⊤) :
    Fintype.card K ^ (n - 1) ≤ 4 * H.index ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := MinIndex.card_pow_le_index (by omega) H hH
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  simp only [Nat.add_sub_cancel]
  nlinarith

end NikolovSegal.MS.PSL
