module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.Core
public import LeanEval.Ore.Lie.ExcResidue.F4Four.AdElt
public import LeanEval.Ore.Lie.ExcResidue.Q4Fpf
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.FpfF4
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfGen

/-!
# F4(4): fixed-point-freeness of `π (elt w ((A₃, A₂), n))` from layer certificates (piece (c))

For a source given by transvection words `l3` (for `SL₃`) and `l2` (for `SL₂`) with coefficients in `K`
and a power `n` of `z`: its image is `pinnedWordC ds * torusElt α₃ (w ^ n)`, and on each layer of the
`A₂×A₁` Levi of F4 the conjugation matrix is `eltMat`.  Left inverses of `eltMat - 1` on the layers
`±1..±4` give fixed-point-freeness on both radicals.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue.F4Three
  CFSG.LeanEval.Ore.ExcResidue

theorem pr2_nd : ∀ i k : Fin 3, pathRoot nodeF4A2 i k nd4 = 0 := by decide +kernel
theorem pr1_nd : ∀ i k : Fin 2, pathRoot nodeF4A1 i k nd4 = 0 := by decide +kernel

theorem F4_deg_le_four : ∀ α ∈ parabolicRadicalRoots Tag.F4 J4, parabolicDegree Tag.F4 J4 α ≤ (4 : ℕ) := by
  intro α hα
  have hroot : IsRoot Tag.F4 α := hα.1.1
  rw [pdeg4]
  have : ∀ β ∈ rootFinset Tag.F4, β nd4 ≤ 4 := by
    intro β hβ
    rw [rootFinset, List.mem_toFinset, List.mem_map] at hβ
    obtain ⟨k, hk, rfl⟩ := hβ
    rw [List.mem_range] at hk
    revert k
    decide +kernel
  exact_mod_cast this α (mem_rootFinset.2 hroot)

/-- the root word of the two components -/
@[expose] def dsElt {K : Type} (l3 : List (Fin 3 × Fin 3 × K)) (l2 : List (Fin 2 × Fin 2 × K)) :
    List ((Fin Tag.F4.rank → ℤ) × K) :=
  rootWord nodeF4A2 l3 ++ rootWord nodeF4A1 l2

variable {K : Type} [Field K] [Finite K] [CharP K 2] (w : Kˣ) {π : LSub w →* ModGL Tag.F4 K}

theorem pi_elt {ε₁ : Fin 3 → Fin 3 → ℤ} {ε₂ : Fin 2 → Fin 2 → ℤ}
    {π₁ : Matrix.SpecialLinearGroup (Fin 3) K →* ModGL Tag.F4 K}
    {π₂ : Matrix.SpecialLinearGroup (Fin 2) K →* ModGL Tag.F4 K}
    (h₁ : PathHomSpec nodeF4A2 ε₁ π₁) (h₂ : PathHomSpec nodeF4A1 ε₂ π₂)
    (hπ' : ∀ A₁ A₂, (π.comp (incG1L w)) (A₁, A₂) = π₁ A₁ * π₂ A₂)
    (hz : π ⟨zD w, Subgroup.subset_closure (Or.inr rfl)⟩ = torusElt Tag.F4 K 2 w)
    (l3 : List (Fin 3 × Fin 3 × K)) (l2 : List (Fin 2 × Fin 2 × K))
    (hl3 : ∀ p ∈ l3, p.1 ≠ p.2.1) (hl2 : ∀ p ∈ l2, p.1 ≠ p.2.1) (n : ℕ) :
    π ⟨elt w ((twProdC K 2 l3, twProdC K 1 l2), n), elt_mem w _⟩ =
      pinnedWordC Tag.F4 K (dsElt l3 l2) * torusElt Tag.F4 K 2 (w ^ n) := by
  have e1 : (⟨elt w ((twProdC K 2 l3, twProdC K 1 l2), n), elt_mem w _⟩ : LSub w) =
      incG1L w (twProdC K 2 l3, twProdC K 1 l2) *
        (⟨zD w, Subgroup.subset_closure (Or.inr rfl)⟩ : LSub w) ^ n := by
    apply Subtype.ext
    rfl
  rw [e1, map_mul, map_pow, hz, ← torusElt_pow']
  have := hπ' (twProdC K 2 l3) (twProdC K 1 l2)
  simp only [MonoidHom.comp_apply] at this
  rw [this, pi_twProdC h₁ l3 hl3, pi_twProdC h₂ l2 hl2]
  simp [dsElt, pinnedWordC, List.map_append, List.prod_append]

theorem dsElt_ok {K : Type} (l3 : List (Fin 3 × Fin 3 × K)) (l2 : List (Fin 2 × Fin 2 × K))
    (hl3 : ∀ p ∈ l3, p.1 ≠ p.2.1) (hl2 : ∀ p ∈ l2, p.1 ≠ p.2.1) :
    ∀ p ∈ dsElt l3 l2, IsRoot Tag.F4 p.1 ∧ parabolicDegree Tag.F4 J4 p.1 = 0 := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact ⟨pathRoot_isRoot isPath_F4A2 (hl3 q hq), by rw [pdeg4]; exact pr2_nd _ _⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact ⟨pathRoot_isRoot isPath_F4A1 (hl2 q hq), by rw [pdeg4]; exact pr1_nd _ _⟩

/-- **Fixed-point-freeness of a source** from layer certificates. -/
theorem fpf_elt_layers (c : ModGL Tag.F4 K) (hc : c ∈ parabolicLevi Tag.F4 K J4)
    (l3 : List (Fin 3 × Fin 3 × K)) (l2 : List (Fin 2 × Fin 2 × K))
    (hl3 : ∀ p ∈ l3, p.1 ≠ p.2.1) (hl2 : ∀ p ∈ l2, p.1 ≠ p.2.1) (v : Kˣ)
    (hcv : c = pinnedWordC Tag.F4 K (dsElt l3 l2) * torusElt Tag.F4 K 2 v)
    (certR : ∀ d : ℤ, 1 ≤ d → d ≤ 4 → ∃ L : List (Fin Tag.F4.rank → ℤ), L.Nodup ∧
      (∀ α, (IsRoot Tag.F4 α ∧ α nd4 = d) ↔ α ∈ L) ∧
      ∃ Lft : Matrix (Fin L.length) (Fin L.length) K,
        Lft * (eltMat Tag.F4 K L (dsElt l3 l2) 2 v - 1) = 1)
    (certO : ∀ d : ℤ, 1 ≤ d → d ≤ 4 → ∃ L : List (Fin Tag.F4.rank → ℤ), L.Nodup ∧
      (∀ α, (IsRoot Tag.F4 α ∧ α nd4 = -d) ↔ α ∈ L) ∧
      ∃ Lft : Matrix (Fin L.length) (Fin L.length) K,
        Lft * (eltMat Tag.F4 K L (dsElt l3 l2) 2 v - 1) = 1) :
    (∀ y ∈ parabolicRadical Tag.F4 K J4, c * y = y * c → y = 1) ∧
    (∀ y ∈ oppRadical Tag.F4 K J4, c * y = y * c → y = 1) := by
  have hds := dsElt_ok l3 l2 hl3 hl2
  have hρ1 : ∀ u v : Fin Tag.F4.rank → ℤ, parabolicDegree Tag.F4 J4 (u + v) =
      parabolicDegree Tag.F4 J4 u + parabolicDegree Tag.F4 J4 v :=
    fun u v => parabolicDegree_add _ u v
  have hρ2 : ∀ u v : Fin Tag.F4.rank → ℤ, -parabolicDegree Tag.F4 J4 (u + v) =
      -parabolicDegree Tag.F4 J4 u + -parabolicDegree Tag.F4 J4 v := by
    intro u v; rw [hρ1]; ring
  constructor
  · refine radical_fpf_of_graded J4 4 F4_deg_le_four c hc ?_
    intro d hd1 hd4 A hA hcomm
    obtain ⟨L, hnd, hLay, Lft, hLft⟩ := certR d hd1 (by exact_mod_cast hd4)
    have hLay' : ∀ α, (IsRoot Tag.F4 α ∧ parabolicDegree Tag.F4 J4 α = d) ↔ α ∈ L := by
      intro α; rw [pdeg4]; exact hLay α
    refine hgr_of_conj J4 d L hnd hLay' c (eltMat Tag.F4 K L (dsElt l3 l2) 2 v) Lft ?_ hLft A hA hcomm
    intro j
    rw [hcv]
    exact conj_elt (fun w => parabolicDegree Tag.F4 J4 w) hρ1 d hd1 L hnd hLay' _ hds 2 v j
  · refine oppRadical_fpf_of_graded J4 4 F4_deg_le_four c hc ?_
    intro d hd1 hd4 A hA hcomm
    obtain ⟨L, hnd, hLay, Lft, hLft⟩ := certO d hd1 (by exact_mod_cast hd4)
    have hLay' : ∀ α, (IsRoot Tag.F4 α ∧ parabolicDegree Tag.F4 J4 α = -d) ↔ α ∈ L := by
      intro α; rw [pdeg4]; exact hLay α
    refine hgr_of_conj J4 (-d) L hnd hLay' c (eltMat Tag.F4 K L (dsElt l3 l2) 2 v) Lft ?_ hLft A hA hcomm
    intro j
    rw [hcv]
    refine conj_elt (fun w => -parabolicDegree Tag.F4 J4 w) hρ2 d hd1 L hnd
      (fun β => by rw [← hLay' β]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩)
      _ (fun p hp => ⟨(hds p hp).1, by simp [(hds p hp).2]⟩) 2 v j

end CFSG.LeanEval.Ore.ExcResidue.F4Four
