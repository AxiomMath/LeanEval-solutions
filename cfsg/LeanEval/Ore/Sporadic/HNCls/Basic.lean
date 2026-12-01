module

public import LeanEval.Ore.Sporadic.HNFix.Word
public import LeanEval.Ore.Sporadic.Fusion.Cert
public import LeanEval.Ore.Sporadic.HN.A12.Main
public import LeanEval.Ore.Alternating

/-!
# HN: fusion glue through `K = Stab_{PH}(x₀) ≅ A₁₂`

`PH = ⟨a0, a1⟩ ≤ Perm X` is the corpus faithful model of `HN` on `X = Fin 1140000` (letters
`0 = a0, 1 = a0⁻¹, 2 = a1, 3 = a1⁻¹`; `wordPerm` as in `HNFix/Word.lean`).  `Bridge kW` records that
the point stabiliser is `A₁₂` with `repA j ↦ wordPH (kW j)`; the only non-glue input.
-/

public section

namespace CFSG.LeanEval.Ore.HNCls

open CFSG.Sporadic.HNSchreier _root_.Ore.HNFix CFSG.LeanEval.Ore.HNA12

theorem letter_mem (n : Nat) : letter n ∈ PH := by
  unfold letter
  split
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · exact Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  · exact Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  · exact PH.one_mem

theorem wordPerm_mem (w : List Nat) : wordPerm w ∈ PH := by
  unfold wordPerm
  induction w with
  | nil => exact PH.one_mem
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons]
    exact PH.mul_mem (letter_mem l) ih

/-- A word as an element of `PH`. -/
@[expose] noncomputable def wordPH (w : List Nat) : PH := ⟨wordPerm w, wordPerm_mem w⟩

theorem coe_wordPH (w : List Nat) : ((wordPH w : PH) : Equiv.Perm X) = wordPerm w := rfl

theorem ph_smul (g : PH) (x : X) : g • x = (g : Equiv.Perm X) x := rfl

theorem ph_pretransitive : MulAction.IsPretransitive PH X := by
  have := hns_pretransitive
  refine ⟨fun x y => ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq JH x y
  refine ⟨jEquivP g, ?_⟩
  rw [ph_smul, jEquivP_apply]
  exact hg

/-- The point stabiliser. -/
@[expose] noncomputable def Kst : Subgroup PH := MulAction.stabilizer PH x0

/-- The point stabiliser is `A₁₂`, with the class representatives `repA j` mapped to `kW j`. -/
@[expose] noncomputable def Bridge (kW : Fin 43 → List Nat) : Prop :=
  ∃ θ : alternatingGroup (Fin 12) ≃* Kst, ∀ j, ((θ (repA j) : Kst) : PH) = wordPH (kW j)

theorem card_centralizer_equiv' {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (a : G) :
    Nat.card (Subgroup.centralizer {a}) = Nat.card (Subgroup.centralizer {e a}) :=
  Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun g => by
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    constructor
    · intro h
      simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
      rw [← map_mul, ← map_mul, h]
    · intro h
      simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe] at h
      rw [← map_mul, ← map_mul] at h
      exact e.injective h)

theorem isConj_equiv_iff' {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (a b : G) :
    IsConj (e a) (e b) ↔ IsConj a b :=
  ⟨fun h => by simpa using e.symm.toMonoidHom.map_isConj h, fun h => e.toMonoidHom.map_isConj h⟩

theorem card_Kst {kW} (hB : Bridge kW) : Nat.card Kst = Nat.factorial 12 / 2 := by
  obtain ⟨θ, -⟩ := hB
  rw [← Nat.card_congr θ.toEquiv]
  exact HNA12.card_alt

/-- **Exact centraliser bound from the fusion count.**  If the `K`-classes `J` fuse to the class of
`r` (witnessed by `IsConj`), `r` has at most `F` fixed points on `X`, and `F · |K| ≤ C · Σ_J |K|/c_j`,
then `|C_{PH}(r)| ≤ C`. -/
theorem cent_le_of_fusion {kW : Fin 43 → List Nat} (hB : Bridge kW) (r : PH) (J : Finset (Fin 43))
    (hconj : ∀ j ∈ J, IsConj (wordPH (kW j)) r) (F C : ℕ)
    (hfix : Nat.card {x : X // r • x = x} ≤ F)
    (hpos : 0 < ∑ j ∈ J, (Nat.factorial 12 / 2) / cAj j)
    (hnum : F * (Nat.factorial 12 / 2) ≤ C * ∑ j ∈ J, (Nat.factorial 12 / 2) / cAj j) :
    Nat.card (Subgroup.centralizer {r}) ≤ C := by
  have hcard := card_Kst hB
  obtain ⟨θ, hθ⟩ := hB
  have := ph_pretransitive
  refine card_centralizer_le (K := Kst) r (ι := J) (fun j => θ (repA j.1)) (fun j => cAj j.1)
    ?_ ?_ ?_ (X := X) x0 rfl F C hfix ?_ ?_
  · intro j
    simpa [hθ] using hconj j.1 j.2
  · intro i j hij h
    exact repA_not_isConj (fun e => hij (Subtype.ext e)) ((isConj_equiv_iff' θ _ _).1 h)
  · intro j
    rw [← card_centralizer_equiv' θ (repA j.1)]
    exact (card_centralizer_repA j.1).le
  · rw [hcard, Finset.sum_coe_sort J (fun j => (Nat.factorial 12 / 2) / cAj j)]
    exact hpos
  · rw [hcard, Finset.sum_coe_sort J (fun j => (Nat.factorial 12 / 2) / cAj j)]
    exact hnum

/-- Every class meeting `K` is a commutator class: `r ∼ wordPH (kW j)` and `A₁₂` is Ore. -/
theorem mem_commutatorSet_of_fusion {kW : Fin 43 → List Nat} (hB : Bridge kW) (r : PH) (j : Fin 43)
    (h : IsConj (wordPH (kW j)) r) : r ∈ commutatorSet PH := by
  obtain ⟨θ, hθ⟩ := hB
  have h1 : θ (repA j) ∈ commutatorSet Kst :=
    map_mem_commutatorSet θ.toMonoidHom
      (by rw [ore_alternating 12 (by norm_num)]; trivial)
  have h2 := mem_commutatorSet_of_subgroup h1
  rw [hθ] at h2
  exact mem_commutatorSet_of_isConj h h2

end CFSG.LeanEval.Ore.HNCls
