module

public import LeanEval.FiveTransitive.F4R1
public import LeanEval.FiveTransitive.F4A

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Ree

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open scoped commutatorElement
open CFSG.Applications.LeanEval.FiveTransitive.F4C (commList rp)

variable {K : Type} [Field K] [CharP K 2]

/-- Root element at position `p ∈ [24,47]` of the positive roots of `F4`. -/
@[expose] noncomputable def Xr (p : ℕ) (s : K) : ModGL Tag.F4 K :=
  pinnedX Tag.F4 K (orbitCertRoot .F4 p) s

theorem Xr_add (p : ℕ) (s t : K) : Xr p (s + t) = Xr p s * Xr p t := pinnedX_add _ _ _ _ _
theorem Xr_zero (p : ℕ) : Xr p (0 : K) = 1 := pinnedX_zero _ _ _
theorem Xr_comm_self (p : ℕ) (s t : K) : Xr p s * Xr p t = Xr p t * Xr p s := by
  rw [← Xr_add, ← Xr_add, add_comm]

/-- The char-2 commutator table. -/
theorem tabX {i j : ℕ} (hi : 24 ≤ i) (hi' : i ≤ 47) (hj : 24 ≤ j) (hj' : j ≤ 47) (hij : i ≠ j)
    (s t : K) :
    ⁅Xr i s, Xr j t⁆ = ((commList i j).map fun f => Xr f.2.2 (s ^ f.1 * t ^ f.2.1)).prod :=
  (f4_even_positive_root_commutator_table.{0}.2.2.2.2) K i j hi hi' hj hj' hij s t

theorem commute_of_nil {i j : ℕ} (hi : 24 ≤ i) (hi' : i ≤ 47) (hj : 24 ≤ j) (hj' : j ≤ 47)
    (hnil : commList i j = []) (s t : K) : Commute (Xr i s) (Xr j t) := by
  by_cases hij : i = j
  · subst hij; exact Xr_comm_self _ _ _
  · have := tabX hi hi' hj hj' hij s t
    rw [hnil] at this
    simpa using (commutatorElement_eq_one_iff_commute.1 (by simpa using this))

theorem conj_of_single {i j k : ℕ} (hi : 24 ≤ i) (hi' : i ≤ 47) (hj : 24 ≤ j) (hj' : j ≤ 47)
    (hij : i ≠ j) (hl : commList i j = [(1, 1, k)]) (s t : K) :
    ⁅Xr i s, Xr j t⁆ = Xr k (s * t) := by
  have := tabX hi hi' hj hj' hij s t
  rw [hl] at this
  simpa using this

end CFSG.Applications.LeanEval.FiveTransitive.F4Ree
