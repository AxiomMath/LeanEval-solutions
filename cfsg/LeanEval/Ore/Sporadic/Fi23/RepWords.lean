module

public import LeanEval.Ore.Sporadic.Fi23.AMatch
public import LeanEval.Ore.Sporadic.Fi23.BigLabD
public import LeanEval.Ore.Sporadic.Fi23.BigPath

/-!
# Fi23: explicit words for the frozen class representatives (S2 of the Fi24' `fusion_hk` route)

`repJ a` is the frozen representative of the ATLAS class `a` (`a = 0` is the identity, `a = sigma k` is
`tauK k = fast.path.perm (cs k)` transported to `J`).  A word `w` over `{0 = a, 1 = b}` with a conjugator word `c`
satisfying the pointwise identity on the six base points `0..5`,
`wordEv c (wordEv w j) = fast.path.ev (cs k) (wordEv c j)`, gives `IsConj (wordJ w) (repJ (sigma k))`.
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi23 Asm Wit

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- `sigma` hits every nonzero class -/
theorem sigma_surj : ∀ j : Fin 98, j ≠ 0 → ∃ k, sigma k = j := by
  classical
  intro j hj
  have hsub : Finset.image sigma Finset.univ ⊆ Finset.univ.erase (0 : Fin 98) := by
    intro j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    simp [sigma_ne k]
  have hcard : (Finset.image sigma Finset.univ).card = (Finset.univ.erase (0 : Fin 98)).card := by
    rw [Finset.card_image_of_injective _ sigma_inj]; simp
  have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
  have : j ∈ Finset.image sigma Finset.univ := by rw [hEq]; simp [hj]
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 this
  exact ⟨k, hk⟩

/-- the frozen representative of the Fi23 class `k` (non-identity), as an element of `J` -/
@[expose] def tauJ (k : Fin 97) : J := Classical.choose ((mem_Gp_iff _).1 (tauK_mem k))

/-- The permutation representation of the class representative `tauJ k` is `tauK k`. -/
theorem ρ_tauJ (k : Fin 97) : ρ (tauJ k) = tauK k := Classical.choose_spec ((mem_Gp_iff _).1 (tauK_mem k))

/-- the frozen representative of the ATLAS class `a` -/
@[expose] def repJ (a : Fin 98) : J := if h : ∃ k, sigma k = a then tauJ h.choose else 1

/-- The representative of index `0` is the identity. -/
theorem repJ_zero : repJ 0 = 1 := by
  have h : ¬ ∃ k, sigma k = 0 := fun ⟨k, hk⟩ => sigma_ne k hk
  simp only [repJ, dif_neg h]

/-- The representative of ATLAS index `sigma k` is `tauJ k`. -/
theorem repJ_sigma (k : Fin 97) : repJ (sigma k) = tauJ k := by
  have h : ∃ k', sigma k' = sigma k := ⟨k, rfl⟩
  simp only [repJ, dif_pos h]
  rw [sigma_inj h.choose_spec]

/-! ### conjugacy from the six base points -/

/-- The permutation `ρ (wordJ w)` acts on points below `31671` as the word evaluation `wordEv w`. -/
theorem ρ_wordJ_app (w : List ℕ) {q : ℕ} (hq : q < 31671) : app (ρ (wordJ w)) q = wordEv w q :=
  (wordEv_eq w q hq).symm

/-- If a conjugating word `c` carries the image of the base under `w` to the image under the class code `cs k`, then `wordJ w` is conjugate to `tauJ k`. -/
theorem conj_of_base (k : Fin 97) (w c : List ℕ)
    (h : ∀ j < 6, wordEv c (wordEv w j) = Fi23Tab.fast.path.ev (cs k) (wordEv c j)) :
    IsConj (wordJ w) (tauJ k) := by
  set u : Perm (Fin 31671) := ρ (wordJ c) * ρ (wordJ w) with hu
  set v : Perm (Fin 31671) := tauK k * ρ (wordJ c) with hv
  have hmem : u⁻¹ * v ∈ Gp := Gp.mul_mem (Gp.inv_mem (Gp.mul_mem (ρ_mem_Gp _) (ρ_mem_Gp _)))
    (Gp.mul_mem (tauK_mem k) (ρ_mem_Gp _))
  have hfix : ∀ j < 6, app (u⁻¹ * v) j = j := by
    intro j hj
    have hj' : j < 31671 := by omega
    have e1 : app u j = app v j := by
      rw [hu, hv, app_mul, app_mul, ρ_wordJ_app w hj', ρ_wordJ_app c (wordEv_lt w hj'),
        ρ_wordJ_app c hj', h j hj]
      unfold tauK
      rw [Fi23Tab.fast.path.ev_eq _ (hvc k) _ (wordEv_lt c hj')]
    rw [app_mul, ← e1, ← app_mul, inv_mul_cancel, app_one]
  have h1 : u⁻¹ * v = 1 := fi23_base _ hmem hfix
  have huv : u = v := inv_mul_eq_one.1 h1
  have hJ : wordJ c * wordJ w = tauJ k * wordJ c := by
    apply ρ_injective
    rw [map_mul, map_mul, ρ_tauJ]
    exact huv
  refine isConj_iff.2 ⟨wordJ c, ?_⟩
  calc wordJ c * wordJ w * (wordJ c)⁻¹ = tauJ k * wordJ c * (wordJ c)⁻¹ := by rw [hJ]
    _ = tauJ k := by group

/-- as `conj_of_base`, with the conjugator given as a path code `cc` (a product of at most six Schreier
transversal elements, evaluated through the tree tables) -/
theorem conj_of_path (k : Fin 97) (w : List ℕ) (cc : List PA)
    (hcc : Fi23Tab.fast.path.Valid cc)
    (h : ∀ j < 6, Fi23Tab.fast.path.ev cc (wordEv w j) =
      Fi23Tab.fast.path.ev (cs k) (Fi23Tab.fast.path.ev cc j)) :
    IsConj (wordJ w) (tauJ k) := by
  set C : Perm (Fin 31671) := Fi23Tab.fast.path.perm cc with hC
  have hCm : C ∈ Gp := Fi23Tab.fast.path.perm_mem cc hcc
  set u : Perm (Fin 31671) := C * ρ (wordJ w) with hu
  set v : Perm (Fin 31671) := tauK k * C with hv
  have hmem : u⁻¹ * v ∈ Gp := Gp.mul_mem (Gp.inv_mem (Gp.mul_mem hCm (ρ_mem_Gp _)))
    (Gp.mul_mem (tauK_mem k) hCm)
  have hfix : ∀ j < 6, app (u⁻¹ * v) j = j := by
    intro j hj
    have hj' : j < 31671 := by omega
    have hCj : app C j = Fi23Tab.fast.path.ev cc j := (Fi23Tab.fast.path.ev_eq cc hcc j hj').symm
    have hCl : Fi23Tab.fast.path.ev cc j < 31671 := by rw [← hCj]; exact app_lt _ hj'
    have e1 : app u j = app v j := by
      rw [hu, hv, app_mul, app_mul, ρ_wordJ_app w hj', hCj,
        ← Fi23Tab.fast.path.ev_eq cc hcc _ (wordEv_lt w hj'), h j hj]
      unfold tauK
      rw [Fi23Tab.fast.path.ev_eq _ (hvc k) _ hCl]
    rw [app_mul, ← e1, ← app_mul, inv_mul_cancel, app_one]
  have h1 : u⁻¹ * v = 1 := fi23_base _ hmem hfix
  have huv : u = v := inv_mul_eq_one.1 h1
  obtain ⟨g, hg⟩ := (mem_Gp_iff _).1 hCm
  have hJ : g * wordJ w = tauJ k * g := by
    apply ρ_injective
    rw [map_mul, map_mul, ρ_tauJ, hg]
    exact huv
  refine isConj_iff.2 ⟨g, ?_⟩
  calc g * wordJ w * g⁻¹ = tauJ k * g * g⁻¹ := by rw [hJ]
    _ = tauJ k := by group

end CFSG.LeanEval.Ore.Fi23S
