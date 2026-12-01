module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.DefinableCore

set_option maxSynthPendingDepth 3

/-!
# Injectivity of `ψ` and extension to the sweep
-/

@[expose] public noncomputable section

universe u u' v v'

namespace KLOS

open Projectivization Module

variable {k₁ : Type u} {k₂ : Type u'} {V₁ : Type v} {V₂ : Type v'} [Field k₁] [Field k₂]
  [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
  {φ : Projectivization k₁ V₁ → Projectivization k₂ V₂} {L : Set (Submodule k₁ V₁)}

omit [Field k₂] [AddCommGroup V₂] [Module k₂ V₂] in
/-- A two-dimensional subspace is spanned by a pair of independent vectors. -/
lemma exists_pair_of_finrank_two {l : Submodule k₁ V₁} (hl : finrank k₁ l = 2) :
    ∃ u w, LI2 k₁ u w ∧ Submodule.span k₁ {u, w} = l := by
  haveI : Module.Finite k₁ l := Module.finite_of_finrank_pos (by omega)
  let b := finBasisOfFinrankEq k₁ l hl
  have hli : LI2 k₁ (b 0 : V₁) (b 1 : V₁) := by
    intro s t hst
    have := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at this
    have h2 := this ![s, t] (by
      apply Subtype.ext
      simpa [Fin.sum_univ_two] using hst)
    exact ⟨h2 0, h2 1⟩
  refine ⟨(b 0 : V₁), (b 1 : V₁), hli, ?_⟩
  have hle : Submodule.span k₁ {(b 0 : V₁), (b 1 : V₁)} ≤ l := by
    apply Submodule.span_le.2
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact (b 0).2
    · exact (b 1).2
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_pair hli, hl])

section
variable [Infinite k₁] [FiniteDimensional k₁ V₁]

lemma psi_injective (hdim : 3 ≤ finrank k₁ V₁) {ρ : k₁ →+* k₂} (D : LineData φ L)
    (ψ : V₁ →ₛₗ[ρ] V₂) {O : Set V₁} (hOo : IsZariskiOpen (k := k₁) O) {v0 : V₁} (hv0 : v0 ∈ O)
    (hO : ∀ v ∈ O, Corr φ v (ψ v)) : Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro κ hκ
  by_contra hκ0
  have hlt : Submodule.span k₁ {κ} < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have h1 := finrank_span_singleton (K := k₁) hκ0
    rw [h, finrank_top] at h1
    omega
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hfκ : f κ = 0 := hf (Submodule.subset_span (by simp))
  obtain ⟨v, hv⟩ := exists_mem_of_list (k := k₁)
    [O, {v | (LinearMap.id : V₁ →ₗ[k₁] V₁) v + κ ∈ O}, {v | f v ≠ 0}] (by
      intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact ⟨hOo, v0, hv0⟩
      · exact ⟨IsZariskiOpen.preimage_affine hOo LinearMap.id κ, v0 - κ, by simpa using hv0⟩
      · exact ⟨isZariskiOpen_ne_zero f, nonempty_ne_zero hf0⟩)
  have m1 : v ∈ O := hv _ (by simp)
  have m2 : v + κ ∈ O := by
    have : v ∈ {v | (LinearMap.id : V₁ →ₗ[k₁] V₁) v + κ ∈ O} := hv _ (by simp)
    simpa using this
  have m3' : v ∈ {v | f v ≠ 0} := hv _ (by simp)
  have m3 : f v ≠ 0 := m3'
  have c1 := hO v m1
  have c2 := hO (v + κ) m2
  rw [map_add, hκ, add_zero] at c2
  obtain ⟨c, hc, hce⟩ := c2.eq_smul'_of_inj D.inj c1
  have : f κ = (c - 1) * f v := by
    have h1 : κ = (c - 1) • v := by rw [sub_smul, one_smul, ← hce]; abel
    rw [h1]; simp
  rw [hfκ] at this
  have hc1 : c = 1 := by
    have := (mul_eq_zero.1 this.symm).resolve_right m3
    linear_combination this
  apply hκ0
  have h1 : κ = (c - 1) • v := by rw [sub_smul, one_smul, ← hce]; abel
  rw [h1, hc1]; simp

/-- Extension of the formula from the open set `O` to the whole sweep. -/
lemma corr_of_good (hdim : 3 ≤ finrank k₁ V₁) (hLo : IsOpenLines L) {ρ : k₁ →+* k₂}
    (D : LineData φ L) (ψ : V₁ →ₛₗ[ρ] V₂) (hψ : Function.Injective ψ) {O : Set V₁}
    (hOo : IsZariskiOpen (k := k₁) O) {v0 : V₁} (hv0 : v0 ∈ O)
    (hO : ∀ v ∈ O, Corr φ v (ψ v)) {v y : V₁} (g : GoodPair L v y) : Corr φ v (ψ v) := by
  classical
  obtain ⟨c, hc0, hc1⟩ : ∃ c : k₁, c ≠ 0 ∧ c ≠ 1 := by
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k₁)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, hc.1, hc.2⟩
  have hv : v ≠ 0 := g.1.ne_zero_left
  -- the open conditions on an auxiliary vector
  have hA2 : IsZariskiOpen (k := k₁) {z | (LinearMap.id : V₁ →ₗ[k₁] V₁) z + v ∈ O} :=
    IsZariskiOpen.preimage_affine hOo LinearMap.id v
  have hA3 : IsZariskiOpen (k := k₁) {z | (c • LinearMap.id : V₁ →ₗ[k₁] V₁) z + v ∈ O} :=
    IsZariskiOpen.preimage_affine hOo (c • LinearMap.id) v
  have hA2ne : ({z | (LinearMap.id : V₁ →ₗ[k₁] V₁) z + v ∈ O} : Set V₁).Nonempty :=
    ⟨v0 - v, by simpa using hv0⟩
  have hA3ne : ({z | (c • LinearMap.id : V₁ →ₗ[k₁] V₁) z + v ∈ O} : Set V₁).Nonempty :=
    ⟨c⁻¹ • (v0 - v), by simpa [smul_smul, hc0] using hv0⟩
  obtain ⟨z1, hz1⟩ := exists_mem_of_list (k := k₁)
    [Om L v 1 0, {z | (LinearMap.id : V₁ →ₗ[k₁] V₁) z + v ∈ O},
      {z | (c • LinearMap.id : V₁ →ₗ[k₁] V₁) z + v ∈ O}] (by
      intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact ⟨Om_open hLo _ _ _, Om_nonempty g one_ne_zero _⟩
      · exact ⟨hA2, hA2ne⟩
      · exact ⟨hA3, hA3ne⟩)
  have a1 : z1 ∈ Om L v 1 0 := hz1 _ (by simp)
  have a2 : z1 ∈ {z | (LinearMap.id : V₁ →ₗ[k₁] V₁) z + v ∈ O} := hz1 _ (by simp)
  have a3 : z1 ∈ {z | (c • LinearMap.id : V₁ →ₗ[k₁] V₁) z + v ∈ O} := hz1 _ (by simp)
  have g1 : GoodPair L v z1 := a1.cr (by module)
  obtain ⟨f, hf0, hfv, hfz⟩ := exists_functional_good hdim g1
  obtain ⟨z2, hz2⟩ := exists_mem_of_list (k := k₁)
    [Om L v 1 0, {z | (LinearMap.id : V₁ →ₗ[k₁] V₁) z + v ∈ O},
      {z | (c • LinearMap.id : V₁ →ₗ[k₁] V₁) z + v ∈ O}, {z | f z ≠ 0}] (by
      intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl
      · exact ⟨Om_open hLo _ _ _, Om_nonempty g one_ne_zero _⟩
      · exact ⟨hA2, hA2ne⟩
      · exact ⟨hA3, hA3ne⟩
      · exact ⟨isZariskiOpen_ne_zero f, nonempty_ne_zero hf0⟩)
  have b1 : z2 ∈ Om L v 1 0 := hz2 _ (by simp)
  have b2 : z2 ∈ {z | (LinearMap.id : V₁ →ₗ[k₁] V₁) z + v ∈ O} := hz2 _ (by simp)
  have b3 : z2 ∈ {z | (c • LinearMap.id : V₁ →ₗ[k₁] V₁) z + v ∈ O} := hz2 _ (by simp)
  have b4' : z2 ∈ {z | f z ≠ 0} := hz2 _ (by simp)
  have b4 : f z2 ≠ 0 := b4'
  have g2 : GoodPair L v z2 := b1.cr (by module)
  have li : LI3 k₁ v z1 z2 := (li3_of_functional g1 hfv hfz b4).swap23
  have P1 : v + z1 ∈ O := by simpa [add_comm] using a2
  have Q1 : v + c • z1 ∈ O := by simpa [add_comm] using a3
  have P2 : v + z2 ∈ O := by simpa [add_comm] using b2
  have Q2 : v + c • z2 ∈ O := by simpa [add_comm] using b3
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.2 hc1
  have gP1 : GoodPair L (v + z1) (v + c • z1) :=
    g1.of_mem_span (x := v + z1) (y := v + c • z1) (mem_span_pair_iff.2 ⟨1, 1, by module⟩)
      (mem_span_pair_iff.2 ⟨1, c, by module⟩)
      (li.li2_of 1 1 0 1 c 0 (by module) (by module)
        (Or.inr (Or.inr (by intro h; apply hc1'; linear_combination h))))
  have gP2 : GoodPair L (v + z2) (v + c • z2) :=
    g2.of_mem_span (x := v + z2) (y := v + c • z2) (mem_span_pair_iff.2 ⟨1, 1, by module⟩)
      (mem_span_pair_iff.2 ⟨1, c, by module⟩)
      (li.li2_of 1 0 1 1 0 c (by module) (by module)
        (Or.inr (Or.inl (by intro h; apply hc1'; linear_combination h))))
  have hx' : ψ v ≠ 0 := fun h => hv (hψ (by rw [h, map_zero]))
  have e12 : v = (c / (c - 1)) • (v + z1) + (-1 / (c - 1)) • (v + c • z1) := by
    match_scalars <;> field_simp <;> ring
  have e34 : v = (c / (c - 1)) • (v + z2) + (-1 / (c - 1)) • (v + c • z2) := by
    match_scalars <;> field_simp <;> ring
  have e12' := congrArg ψ e12
  have e34' := congrArg ψ e34
  rw [map_add, map_smulₛₗ, map_smulₛₗ] at e12' e34'
  exact D.engine (hO _ P1) (hO _ Q1) (hO _ P2) (hO _ Q2) gP1 gP2 hv hx' e12 e34 e12' e34'
    (Or.inl (li.li3_of 1 1 0 1 c 0 1 0 1 (by module) (by module) (by module)
      (by intro h; apply hc1'; linear_combination h)))

end

end KLOS

end
