module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.MaxClassDefs

/-!
# The union bound in terms of conjugacy classes of maximal subgroups

Node R1. For every finite group `G`,

  `∑_{M max} |G : M|⁻² ≤ maxClassCount G / minMaxIndex G`.

Proof: group the maximal subgroups into conjugacy classes. The class of `M` has
`|G : N_G(M)| ≤ |G : M|` members (`M ≤ N_G(M)`), all of index `|G : M|`, so it contributes at most
`|G : M| · |G : M|⁻² = |G : M|⁻¹ ≤ (minMaxIndex G)⁻¹`.
-/

@[expose] public section

open scoped Pointwise

namespace RandomGeneration

universe u

theorem conj_smul_eq_mapSubgroup {G : Type u} [Group G] (g : ConjAct G) (N : Subgroup G) :
    g • N = (MulAut.conj (ConjAct.ofConjAct g)).mapSubgroup N := by
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  simp [MulEquiv.mapSubgroup, Subgroup.mem_map, ConjAct.smul_def]

theorem isCoatom_conj_smul {G : Type u} [Group G] (g : ConjAct G) {N : Subgroup G}
    (h : IsCoatom N) : IsCoatom (g • N) := by
  rw [conj_smul_eq_mapSubgroup]
  exact (OrderIso.isCoatom_iff _ _).2 h

theorem index_conj_smul {G : Type u} [Group G] (g : ConjAct G) (N : Subgroup G) :
    (g • N).index = N.index := by
  rw [conj_smul_eq_mapSubgroup]
  exact Subgroup.index_map_of_bijective (MulAut.conj (ConjAct.ofConjAct g)).bijective _

theorem card_orbit_le_index {G : Type u} [Group G] [Finite G] (M : Subgroup G) :
    (MulAction.orbit (ConjAct G) M).ncard ≤ M.index := by
  rw [← MulAction.index_stabilizer]
  set S := (MulAction.stabilizer (ConjAct G) M).comap (ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom
  have h1 : S.index = (MulAction.stabilizer (ConjAct G) M).index :=
    Subgroup.index_comap_of_surjective _ (ConjAct.toConjAct : G ≃* ConjAct G).surjective
  have hle : M ≤ S := by
    intro x hx
    simp only [S, Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
    have hx' : (ConjAct.toConjAct x) • M = M := by
      have := Subgroup.conj_smul_eq_self_of_mem hx
      refine Eq.trans ?_ this
      ext y
      simp [Subgroup.mem_smul_pointwise_iff_exists, ConjAct.smul_def]
    exact hx'
  rw [← h1]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (Subgroup.index_dvd_of_le hle)

/-- **Node R1**: `∑_{M max} |G : M|⁻² ≤ k(G) / m(G)`, where `k(G)` is the number of conjugacy
classes of maximal subgroups and `m(G)` the least index of a maximal subgroup. -/
theorem zeta2_top_le_maxClassCount_div (G : Type u) [Group G] [Finite G] :
    zeta2 (⊤ : Subgroup G) ≤ (maxClassCount G : ℝ) / minMaxIndex G := by
  classical
  have hs : {M : Subgroup G | IsCoatom M ∧ ¬ (⊤ : Subgroup G) ≤ M}.Finite := Set.toFinite _
  have hz : zeta2 (⊤ : Subgroup G) =
      ∑ M ∈ hs.toFinset, ((M.index : ℝ) ^ 2)⁻¹ := by
    unfold zeta2
    exact finsum_mem_eq_finite_toFinset_sum _ hs
  rw [hz]
  set T := hs.toFinset with hT
  have hmem : ∀ M, M ∈ T ↔ IsCoatom M := by
    intro M
    simp only [hT, Set.Finite.mem_toFinset, Set.mem_setOf_eq, and_iff_left_iff_imp]
    intro h htop
    exact h.1 (top_le_iff.1 htop)
  rcases T.eq_empty_or_nonempty with hE | hne
  · rw [hE]; simp only [Finset.sum_empty]; positivity
  set f : Subgroup G → Quotient (MulAction.orbitRel (ConjAct G) (Subgroup G)) :=
    fun M => Quotient.mk _ M with hf
  have hk : maxClassCount G = (T.image f).card := by
    unfold maxClassCount
    have : (fun M : Subgroup G => (Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G)) M)) ''
        {M | IsCoatom M} = ↑(T.image f) := by
      ext q; simp [hmem, hf]
    rw [this, Set.ncard_coe_finset]
  have hmin : ∀ M ∈ T, minMaxIndex G ≤ M.index := fun M hM =>
    Nat.sInf_le ⟨M, (hmem M).1 hM, rfl⟩
  obtain ⟨M₀, hM₀⟩ := hne
  have hmpos : 0 < minMaxIndex G := by
    have hm : minMaxIndex G ∈ ((fun M : Subgroup G => M.index) '' {M | IsCoatom M}) :=
      Nat.sInf_mem ⟨M₀.index, M₀, (hmem M₀).1 hM₀, rfl⟩
    obtain ⟨M, -, hM⟩ := hm
    rw [← hM]; exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hmR : (0 : ℝ) < minMaxIndex G := by exact_mod_cast hmpos
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := T.image f) (g := f)
    (fun x hx => Finset.mem_image_of_mem f hx)]
  have hfib : ∀ q ∈ T.image f,
      ∑ x ∈ T.filter (fun x => f x = q), ((x.index : ℝ) ^ 2)⁻¹ ≤ ((minMaxIndex G : ℕ) : ℝ)⁻¹ := by
    intro q hq
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.1 hq
    have hidx : ∀ x ∈ T.filter (fun x => f x = f M), x.index = M.index := by
      intro x hx
      obtain ⟨hxT, hxf⟩ := Finset.mem_filter.1 hx
      have h : M ∈ MulAction.orbit (ConjAct G) x := (MulAction.orbitRel_apply).1 (Quotient.exact hxf.symm)
      obtain ⟨g, hg⟩ := h
      rw [← hg]; exact index_conj_smul g x |>.symm
    rw [Finset.sum_congr rfl (fun x hx => by rw [hidx x hx]), Finset.sum_const, nsmul_eq_mul]
    have hcard : (T.filter (fun x => f x = f M)).card ≤ M.index := by
      refine le_trans ?_ (card_orbit_le_index M)
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      intro x hx
      have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      exact (MulAction.orbitRel_apply).1 (Quotient.exact hx'.2)
    have hM' : (0 : ℝ) < M.index := by
      exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hcardR : ((T.filter (fun x => f x = f M)).card : ℝ) ≤ M.index := by exact_mod_cast hcard
    calc ((T.filter (fun x => f x = f M)).card : ℝ) * ((M.index : ℝ) ^ 2)⁻¹
        ≤ M.index * ((M.index : ℝ) ^ 2)⁻¹ := by gcongr
      _ = (M.index : ℝ)⁻¹ := by field_simp
      _ ≤ _ := by
        apply inv_anti₀ hmR
        exact_mod_cast hmin M hM
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, hk, div_eq_mul_inv]

end RandomGeneration
