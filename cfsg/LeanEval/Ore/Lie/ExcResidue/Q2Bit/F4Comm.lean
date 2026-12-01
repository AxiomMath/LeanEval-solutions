module

public import CFSG.LieType.Chevalley.RootCommutatorCertificate
public import CFSG.LieType.Chevalley.EvenRootCommutatorRows
public import CFSG.LieType.Chevalley.BraidWalk

/-!
# Characteristic-2 root commutators by pair label (any type)

For roots `γ α` (not `±`-related) with certificate indices `m n`, the commutator
`⁅x_γ(s), x_α(t)⁆` in a ring with `2 = 0` is the product over the factors of the pair-table row
`(pairTable τ)[pairLab τ m n]`.  Everything is computable from the certificate.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Chevalley.RootWalk
open scoped commutatorElement

variable {τ : Tag}

/-- certificate index of a root vector (garbage `len` if not a root). -/
@[expose] def rIdx (τ : Tag) (v : Fin τ.rank → ℤ) : ℕ :=
  (List.range τ.rootCertificate.roots.length).findIdx fun k => decide (τ.rootCertificate.root k = v)

theorem rIdx_spec {v : Fin τ.rank → ℤ} (hv : IsRoot τ v) :
    rIdx τ v < τ.rootCertificate.roots.length ∧ τ.rootCertificate.root (rIdx τ v) = v := by
  obtain ⟨k, hk, hkv⟩ := RootCertificate.exists_root_eq τ.rootCertificate_check hv
  have hex : ∃ x ∈ List.range τ.rootCertificate.roots.length,
      decide (τ.rootCertificate.root x = v) = true :=
    ⟨k, List.mem_range.2 hk, decide_eq_true hkv⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  rw [List.length_range] at hlt
  refine ⟨hlt, ?_⟩
  have := List.findIdx_getElem (w := by rw [List.length_range]; exact hlt)
    (xs := List.range τ.rootCertificate.roots.length)
    (p := fun k => decide (τ.rootCertificate.root k = v))
  simpa [rIdx] using this

/-- The factor list of the row for `(γ, α)`. -/
@[expose] def commRow (τ : Tag) (γ α : Fin τ.rank → ℤ) : List (ℕ × ℕ × ℕ × ℤ) :=
  ((pairTable τ).getD (pairLab τ (rIdx τ γ) (rIdx τ α)) (0, 0, 0, [])).2.2.2

theorem comm_by_label {γ α : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) (hα : IsRoot τ α) (hne : γ ≠ α)
    (hne' : γ ≠ -α) :
    (∀ f ∈ commRow τ γ α, IsRoot τ (f.1 • γ + f.2.1 • α) ∧ 1 ≤ f.1 ∧ 1 ≤ f.2.1) ∧
    ∀ (R : Type) [CommRing R], (2 : R) = 0 → ∀ s t : R,
    ⁅pinnedX τ R γ s, pinnedX τ R α t⁆ =
      ((commRow τ γ α).map fun f => pinnedX τ R (f.1 • γ + f.2.1 • α)
        ((f.2.2.2 : R) * s ^ f.1 * t ^ f.2.1)).prod := by
  obtain ⟨r, hr, w, hw1, hw2, hroots, hform⟩ :=
    exists_pairTable_commutatorElement_of_two_eq_zero hγ hα hne hne'
  -- identify the row
  obtain ⟨hm, hm'⟩ := rIdx_spec hγ
  obtain ⟨hn, hn'⟩ := rIdx_spec hα
  obtain ⟨huniq, hcert⟩ := rank_two_pair_certificate τ
  obtain ⟨r0, ⟨hr0, horb0⟩, huniq0⟩ := huniq γ α hγ hα hne hne'
  have hrr0 : r = r0 := huniq0 r ⟨hr, MulAction.mem_orbit_iff.2 ⟨w, by rw [Prod.smul_mk, hw1, hw2]⟩⟩
  -- r0 is the row of label `pairLab m n`
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr0
  have hi' : i < (repsOf τ).length := length_pairTable (τ := τ) ▸ hi
  obtain ⟨e1, e2, -⟩ := pairTable_getElem_eq hi
  have hx := lt_length_of_mem_repsOf (List.getElem_mem hi')
  rw [e1, e2, orbitCertRoot_certWitnessPos hx.1, orbitCertRoot_certWitnessPos hx.2,
    orbit_rep_eq hi'] at horb0
  obtain ⟨⟨m', n'⟩, hmn, hmn'⟩ := horb0
  rw [Set.mem_ofPred_eq, mem_labPairs] at hmn
  simp only [Prod.mk.injEq] at hmn'
  have em := rootCertificate_root_injOn hmn.1 hm (hmn'.1.trans hm'.symm)
  have en := rootCertificate_root_injOn hmn.2.1 hn (hmn'.2.trans hn'.symm)
  subst em en
  have hlab : pairLab τ (rIdx τ γ) (rIdx τ α) = i := hmn.2.2
  have hrow : commRow τ γ α = ((pairTable τ)[i]).2.2.2 := by
    simp only [commRow, hlab, List.getD_eq_getElem _ _ hi]
  rw [hrow, ← hrr0]
  refine ⟨fun f hf => ⟨hroots f hf, ?_, ?_⟩, fun R _ h2 s t => hform R h2 s t⟩
  · have := ((hcert r hr).2.2.2.2.2.2.2.2.1 f.1 f.2.1 f.2.2.1).1 ⟨f.2.2.2, hf⟩
    exact this.1
  · have := ((hcert r hr).2.2.2.2.2.2.2.2.1 f.1 f.2.1 f.2.2.1).1 ⟨f.2.2.2, hf⟩
    exact this.2.1

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
