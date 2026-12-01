module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MFive.Glue
public import LeanEval.Ore.Sporadic.MWord.Dih26.Final
public import LeanEval.Ore.Sporadic.MWord.Dih34.Final
public import LeanEval.Ore.Sporadic.MWord.Dih38.Final
public import LeanEval.Ore.Sporadic.MWord.Dih50.Final
public import LeanEval.Ore.Sporadic.MWord.Dih50.Facts
public import LeanEval.Ore.Sporadic.BFive.Lift50
public import LeanEval.Ore.Sporadic.MLoc.NonReal.I62
public import LeanEval.Ore.Sporadic.MLoc.NonReal.I94
public import LeanEval.Ore.Sporadic.MLoc.NonReal.I104
public import CFSG.Monster.Existence.Census.TwoClasses
public import CFSG.Monster.Existence.TwoB
public import CFSG.YGroups.Y443.Tri.Finiteness

/-!
# `H_Cgen_11`: the 11 non-trivial even classes of `Cgen`

For `g : Gmat` with no `Hmat`-conjugate and order in `{25, 26, 34, 38, 50, 62, 94, 104}`:
* 25: `M_five_elements` (dc11a2f2);
* 26, 34, 38: `Dih{26,34,38}.dih_cover` (dihedral trick, kernel witnesses);
* 50: `Dih50.dih50_cover`, modulo the named order-25 cover `Cover25` (owner dc11a2f2);
* 62, 94, 104: the non-real classes, the named hypothesis `NonReal` (open).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Open CFSG.Monster.Existence

/-- no conjugate of `g` lies in `Hmat = C(2B)` -/
@[expose] def NoHmatConj (g : Gmat) : Prop := ∀ c : Gmat, c * g * c⁻¹ ∉ HmatG

theorem cent_xGmat_le_HmatG' : Subgroup.centralizer ({xGmat} : Set Gmat) ≤ HmatG := by
  intro g hg
  have : g.1 ∈ (cent xGmat).map Gmat.subtype := ⟨g, hg, rfl⟩
  rw [map_cent_xGmat] at this
  exact Subgroup.mem_subgroupOf.2 this

/-- an element of order `2q` (`q` odd) with no `Hmat`-conjugate has a `2A` `q`-th power -/
theorem pow_isConj_tGmat {g : Gmat} {q : ℕ} (hq : q % 2 = 1) (hg : orderOf g = 2 * q)
    (hn : NoHmatConj g) : IsConj (g ^ q) tGmat := by
  have hq0 : 0 < q := by omega
  have hu : orderOf (g ^ q) = 2 := by
    rw [orderOf_pow' _ hq0.ne', hg, Nat.gcd_eq_right (dvd_mul_left q 2), Nat.mul_div_cancel 2 hq0]
  rcases Census.generated_group_two_involution_classes _ hu with h | h
  · exfalso
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    -- c * xGmat * c⁻¹ = g^q, so c⁻¹ g c commutes with xGmat
    apply hn c⁻¹
    apply cent_xGmat_le_HmatG'
    rw [Subgroup.mem_centralizer_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    have hcomm : g * g ^ q = g ^ q * g := (Commute.self_pow g q).eq
    have : c⁻¹ * g * c * xGmat = xGmat * (c⁻¹ * g * c) := by
      have e : xGmat = c⁻¹ * g ^ q * c := by rw [← hc]; group
      rw [e]; calc c⁻¹ * g * c * (c⁻¹ * g ^ q * c) = c⁻¹ * (g * g ^ q) * c := by group
        _ = c⁻¹ * (g ^ q * g) * c := by rw [hcomm]
        _ = c⁻¹ * g ^ q * c * (c⁻¹ * g * c) := by group
    simpa [mul_assoc] using this.symm
  · exact h.symm

/-- the order-25 cover in `Cgen = C(tGmat)` -/
@[expose] def Cover25 : Prop :=
  ∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 25 →
    ∃ x ∈ Subgroup.centralizer ({tGmat} : Set Gmat), x * y * x⁻¹ =
      CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih50.g50 ^ 26

/-- `Cover25` holds: dc11a2f2's `cgen_cover25` with `y0 = g50 ^ 26`. -/
theorem cover25_holds : Cover25 := by
  intro y hy hord
  have h25 := CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih50.g50_pow25
  have h50 := CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih50.g50_order
  refine CFSG.LeanEval.Ore.BM.cgen_cover25
    (y0 := CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih50.g50 ^ 26) ?_ ?_ y hy hord
  · rw [Subgroup.mem_centralizer_singleton_iff, ← h25, ← pow_add, ← pow_add, add_comm]
  · rw [orderOf_pow' _ (by norm_num), h50]; norm_num

/-- **H_Cgen_11**: sharp form of the residual `Cgen` rows. -/
theorem H_Cgen_11_of (hc : Cover25) : ∀ g : Gmat,
    orderOf g ∈ ({25, 26, 34, 38, 50, 62, 94, 104} : Finset ℕ) → NoHmatConj g →
    g ∈ commutatorSet Gmat := by
  intro g hg hnh
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with h | h | h | h | h | h | h | h
  · exact CFSG.LeanEval.Ore.MFive.M_five_elements g ⟨2, by rw [h]; norm_num⟩
  · exact CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih26.dih_cover g
      (by rw [h]) (pow_isConj_tGmat (q := 13) (by norm_num) (by rw [h]) hnh)
  · exact CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih34.dih_cover g
      (by rw [h]) (pow_isConj_tGmat (q := 17) (by norm_num) (by rw [h]) hnh)
  · exact CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih38.dih_cover g
      (by rw [h]) (pow_isConj_tGmat (q := 19) (by norm_num) (by rw [h]) hnh)
  · exact CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih50.dih50_cover hc g h
      (pow_isConj_tGmat (q := 25) (by norm_num) h hnh)
  · exact NonReal.I62.nonreal_62 g h hnh
  · exact NonReal.I94.nonreal_94 g h hnh
  · exact NonReal.I104.nonreal_104 g h hnh

/-- **H_Cgen_11**, unconditional (`Cover25` and all NonReal rows are proved). -/
theorem H_Cgen_11 : ∀ g : Gmat,
    orderOf g ∈ ({25, 26, 34, 38, 50, 62, 94, 104} : Finset ℕ) → NoHmatConj g →
    g ∈ commutatorSet Gmat :=
  H_Cgen_11_of cover25_holds

end CFSG.LeanEval.Ore.M
