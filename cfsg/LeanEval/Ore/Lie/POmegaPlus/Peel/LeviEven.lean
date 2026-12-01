module

public import LeanEval.Ore.Lie.POmegaPlus.Peel.LeviSpin
public import CFSG.Timmesfeld.Orders.ClassicalOmega
public import CFSG.ClassicalGroups.Orthogonal.EichlerNonsingularTwo

/-!
# Levi lemma in characteristic 2 (index-2 argument, no Dickson invariant)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
  CFSG.Assembly.LowTwoRank

variable {K : Type} [Field K]

/-- The corpus orthogonal group (as a group), its commutator subgroup. -/
noncomputable abbrev OGP (n : ℕ) (K : Type) [Field K] := TauCeti.QuadraticMap.orthogonalGroup (quadPlus n K)

theorem comm_mem_iff {V : Type*} [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (E : Subgroup (V ≃ₗ[K] V)) (hE : ⁅TauCeti.QuadraticMap.orthogonalGroup Q,
      TauCeti.QuadraticMap.orthogonalGroup Q⁆ = E) (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    g ∈ commutator (TauCeti.QuadraticMap.orthogonalGroup Q) ↔ (g : V ≃ₗ[K] V) ∈ E := by
  rw [← hE, ← Subgroup.map_subtype_commutator]
  constructor
  · intro h; exact ⟨g, h, rfl⟩
  · rintro ⟨g', hg', hgg⟩
    have : g' = g := Subtype.ext hgg
    rwa [this] at hg'

/-- Index two in characteristic two (ranks `≥ 3`). -/
theorem evenIndex [Finite K] [CharP K 2] {m : ℕ} (hm : 3 ≤ m) :
    (commutator (OGP m K)).index = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hn0 : 0 < k + 1 := by omega
  have hnd := nondegenerate_polarBilin_quadPlus (k + 1) K
  have hidx := CFSG.Timmesfeld.ClassicalOrders.card_orthogonalGroup_eq_two_mul hnd
    (plusPair_orth (K := K) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]))
    (regular_quadPlus hm).2
    (orthogonalGroup_le_closure_of_two_eq_zero (plusFamily_orth hn0) hnd CharTwo.two_eq_zero
      (fun x hx _ => eq_zero_of_mem_tailSpace_plusFamily hn0 hx)
      (fun x hx hx0 => absurd (eq_zero_of_mem_tailSpace_plusFamily hn0 hx) hx0) (by omega))
  have hE := commutator_orthogonalGroup_quadPlus (K := K) hm
  have h1 := (commutator (OGP (k + 1) K)).card_mul_index
  have h2 : Nat.card (commutator (OGP (k + 1) K)) = Nat.card (elementaryGroup (quadPlus (k + 1) K)) := by
    refine Nat.card_congr ?_
    refine (Subgroup.equivMapOfInjective _ (OGP (k + 1) K).subtype
      (OGP (k + 1) K).subtype_injective).toEquiv.trans ?_
    rw [Subgroup.map_subtype_commutator, hE]
  rw [h2, hidx] at h1
  haveI : Finite (OGP (k + 1) K) := inferInstance
  have hpos : 0 < Nat.card (OGP (k + 1) K) := Nat.card_pos
  rw [hidx] at hpos
  have hE0 : 0 < Nat.card (elementaryGroup (quadPlus (k + 1) K)) := by omega
  exact Nat.eq_of_mul_eq_mul_left hE0 (by rw [h1]; ring)


theorem mul_inv_mem_of_index_two {G : Type*} [Group G] {H : Subgroup G} (hH : H.index = 2) {x y : G}
    (hx : x ∉ H) (hy : y ∉ H) : x * y⁻¹ ∈ H := by
  obtain ⟨a, ha⟩ := Subgroup.index_eq_two_iff.1 hH
  have h1 : x * a ∈ H := by
    rcases ha x with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hx
  have h2 : y * a ∈ H := by
    rcases ha y with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hy
  have := H.mul_mem h1 (H.inv_mem h2)
  simpa [mul_assoc] using this

theorem psiP_comm_le (n : ℕ) (h : OGP n K) (hh : h ∈ commutator (OGP n K)) :
    psiP n h ∈ commutator (OGP (n + 1) K) := by
  have : (commutator (OGP n K)).map (psiP n) ≤ commutator (OGP (n + 1) K) := by
    rw [commutator_def (OGP n K), Subgroup.map_commutator, commutator_def (OGP (n + 1) K)]
    exact Subgroup.commutator_mono le_top le_top
  exact this ⟨h, hh, rfl⟩

theorem reflection_not_mem_comm [Finite K] [CharP K 2] {m : ℕ} (hm : 3 ≤ m) (v : Fin m ⊕ Fin m → K)
    (hv : quadPlus m K v ≠ 0) [Invertible (quadPlus m K v)] :
    TauCeti.QuadraticMap.reflectionOrthogonal (quadPlus m K) v ∉ commutator (OGP m K) := by
  rw [comm_mem_iff (quadPlus m K) _ (commutator_orthogonalGroup_quadPlus hm),
    CFSG.ClassicalInvolution.coe_reflectionOrthogonal_eq_reflect]
  exact reflect_not_mem_elementaryGroup (nondegenerate_polarBilin_quadPlus m K) hv

theorem even_key [Finite K] [CharP K 2] {n : ℕ} (hn : 3 ≤ n) (h : OGP n K)
    (hh : psiP n h ∈ commutator (OGP (n + 1) K)) : h ∈ commutator (OGP n K) := by
  by_contra hnC
  set P := plusPair K (⟨0, by omega⟩ : Fin n) with hP
  set u : Fin n ⊕ Fin n → K := P.e + P.f with hu
  have hu1 : quadPlus n K u = 1 := CFSG.Timmesfeld.ClassicalOrders.map_add_eq_one_of_hypPair P
  have hu2 : quadPlus (n + 1) K (extV n u) = 1 := by
    rw [quadPlus_apply', Q_extV, ← quadPlus_apply', hu1]
  haveI : Invertible (quadPlus n K u) := by rw [hu1]; exact invertibleOne
  haveI : Invertible (quadPlus (n + 1) K (extV n u)) := by rw [hu2]; exact invertibleOne
  have hr : TauCeti.QuadraticMap.reflectionOrthogonal (quadPlus n K) u ∉ commutator (OGP n K) :=
    reflection_not_mem_comm hn u (by rw [hu1]; exact one_ne_zero)
  have hr' : TauCeti.QuadraticMap.reflectionOrthogonal (quadPlus (n + 1) K) (extV n u) ∉
      commutator (OGP (n + 1) K) :=
    reflection_not_mem_comm (by omega) _ (by rw [hu2]; exact one_ne_zero)
  have h3 := mul_inv_mem_of_index_two (evenIndex hn)
    (x := TauCeti.QuadraticMap.reflectionOrthogonal (quadPlus n K) u) (y := h) hr hnC
  have h4 := psiP_comm_le n _ h3
  rw [map_mul, map_inv, psiP_reflection] at h4
  apply hr'
  have := (commutator (OGP (n + 1) K)).mul_mem h4 hh
  simpa using this

end CFSG.LeanEval.Ore
