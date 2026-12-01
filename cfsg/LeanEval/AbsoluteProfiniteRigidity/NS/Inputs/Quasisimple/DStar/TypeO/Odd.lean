module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.Clifford
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeC.Reduce
public import CFSG.LieType.Steinberg.CentralExt.POmegaOddMultiplier
public import CFSG.LieType.Steinberg.CentralExt.SpinOddThree
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeC.Catalog

/-!
# `δ*`, type B (`PΩ_{2n+1}(K)`, `K` odd): node `qs-dstar-typeO-odd`
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeO

open CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.Spin CFSG.ClassicalGroups.Orthogonal
  NikolovSegal.Quasisimple.DStar NikolovSegal.Quasisimple.DStar.TypeU CFSG.Open
open scoped commutatorElement

variable {K : Type} [Field K] [Finite K] {n : ℕ}

theorem typeBO_leaf0 (h2 : (2 : K) ≠ 0) (hn : 3 ≤ n)
    (hK : 5 ≤ Nat.card K ∨ (Nat.card K = 3 ∧ 4 ≤ n))
    {S : Type} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* StatedProj (StatedOmega (StatedQuadOdd n K))) :
    CentralGen S := by
  set q := spinToStatedProj (quadOdd n K) (range_spinMatrix_quadOdd h2 hn)
  obtain ⟨hq, -, hker⟩ := spinToStatedProj_quadOdd h2 hn
  have hQ : quadOdd n K ≠ 0 := (nondegenerate_quadOdd n K).ne_zero
  haveI : Invertible (2 : K) := invertibleOfNonzero h2
  haveI : Finite (spinGroup (quadOdd n K)) :=
    CFSG.LieType.Steinberg.finite_spinGroup_of_ker _ (coe_ker_spinMatrix_quadOdd h2)
  obtain ⟨x, y, hxy⟩ := negOne_commutator_pairs (P1 := oddPair K (⟨0, by omega⟩ : Fin n))
    (P2 := oddPair K ⟨1, by omega⟩) (P3 := oddPair K ⟨2, by omega⟩)
    (oddPair_orth (by simp [Fin.ext_iff])) (oddPair_orth (by simp [Fin.ext_iff]))
    (oddPair_orth (by simp [Fin.ext_iff])) hQ
  have hcard := CFSG.LieType.Steinberg.CentralExt.SpinOddClosed.card_ker_spinToStatedProj_quadOdd
    (K := K) (n := n) h2 hn
  have hnegker : CliffordAlgebra.spinGroup.negOne (quadOdd n K) hQ ∈ q.ker := hker ▸ negOne_mem_center hQ
  have hne : CliffordAlgebra.spinGroup.negOne (quadOdd n K) hQ ≠ 1 :=
    CliffordAlgebra.spinGroup.negOne_ne_one _ _
  have hsq : CliffordAlgebra.spinGroup.negOne (quadOdd n K) hQ *
      CliffordAlgebra.spinGroup.negOne (quadOdd n K) hQ = 1 := CliffordAlgebra.spinGroup.negOne_mul_self _ _
  have hgen : q.ker ≤ Subgroup.zpowers (CliffordAlgebra.spinGroup.negOne (quadOdd n K) hQ) := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact le_zpowers_of_card_two hcard hnegker hne hsq
  have hsec : ∀ (E : Type) [Group E] [Finite E] (π : E →* spinGroup (quadOdd n K)),
      Function.Surjective π → π.ker ≤ Subgroup.center E →
        ∃ s : spinGroup (quadOdd n K) →* E, ∀ g, π (s g) = g := by
    intro E _ _ π hπ hcen
    rcases hK with h5 | ⟨h3, hn4⟩
    · exact CFSG.LieType.Steinberg.CentralExt.SpinOddClosed.spinOdd_exists_section_of_central h2 hn h5 hπ hcen
    · exact CFSG.LieType.Steinberg.CentralExt.SpinOddClosed.spinOdd_three_exists_section_of_central h3 hn4 hπ hcen
  exact exists_gen_of_cover hperf q hq hker.le hsec e x y (hxy ▸ negOne_mem_center hQ) (hxy ▸ hgen)

theorem typeBO_leaf (h2 : (2 : K) ≠ 0) (hn : 3 ≤ n)
    (hK : 5 ≤ Nat.card K ∨ (Nat.card K = 3 ∧ 4 ≤ n))
    {S : Type*} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* StatedProj (StatedOmega (StatedQuadOdd n K))) :
    CentralGen S :=
  centralGen_reduce hperf e fun T _ _ hT eT => typeBO_leaf0 h2 hn hK hT eT

/-- the range of `(n, q)` for `PΩ_{2n+1}(q)`, `q` odd -/
@[expose] def BGood (n q : ℕ) : Prop := 3 ≤ n ∧ (5 ≤ q ∨ (q = 3 ∧ 4 ≤ n))

theorem typeB_leaf_catalog (r : ℕ) (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.B r q).Valid)
    (hgC : TypeC.CGood r (q.p ^ q.exponent))
    (hgB : q.p ≠ 2 → BGood r (q.p ^ q.exponent))
    {S : Type*} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* TauCeti.ValidLieTypeIndex.Group ⟨.B r q, hv⟩) :
    CentralGen S := by
  have hr2 : 2 ≤ r := hgC.1
  rcases CFSG.Models.lieModel_B r q hv (MulEquiv.refl _) with hm | hm
  · rcases hm.2 with ⟨-, K, _, _, hK, ⟨φ⟩⟩ | ⟨h0, -⟩
    · have hg := hgC
      rw [← hK] at hg
      exact TypeC.typeC_leaf hg hperf (e.trans φ)
    · omega
  · rcases hm.2 with ⟨⟨hp, hf, hn, hp2⟩, K, _, _, hK, ⟨φ⟩⟩ | ⟨h0, -⟩
    · have h2 : (2 : K) ≠ 0 := fun h0 => by
        have hev := (CFSG.LieType.Steinberg.CentralExt.SpinTorus.two_eq_zero_iff_even_card).1 h0
        rw [hK] at hev
        exact Nat.not_even_iff_odd.2 (Odd.pow (hp.odd_of_ne_two hp2)) hev
      have hg := hgB hp2
      rw [← hK] at hg
      exact typeBO_leaf h2 hg.1 hg.2 hperf (e.trans φ)
    · omega

end NikolovSegal.Quasisimple.DStar.TypeO
