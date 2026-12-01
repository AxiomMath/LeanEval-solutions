module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Tw

/-!
# `φ(SL₃)` commutes with `σ φ(SL₃)` (route P, ²E₆ Levi)

The A₂ on nodes `{0, 2}` and its `σ`-image on `{5, 4}`: no sums of roots, so root elements commute.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6 Matrix
open scoped MatrixGroups commutatorElement

variable {k : Type*} [Field k]

theorem commute_cross {a b : Fin (Tag.rank .E6)} (hab : (a = nd 0 ∨ a = nd 2) ∧ (b = nd 5 ∨ b = nd 4))
    {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) (c d : k) :
    Commute (e6Data_valid.xm k (s • Pi.single a 1) c)
      (e6Data_valid.xm k (s' • Pi.single b 1) d) := by
  have hroot : ∀ (x : Fin (Tag.rank .E6)) (t : ℤ), (t = 1 ∨ t = -1) →
      IsRoot .E6 (t • Pi.single x 1) := fun x t ht => by
    rcases ht with rfl | rfl
    · rw [one_smul]; exact .basis x
    · rw [neg_one_smul]; exact isRoot_neg_single _ x
  obtain ⟨ha, hb⟩ := hab
  refine commute_xm (hroot a s hs) (hroot b s' hs') ?_ (not_isRoot_of_form ?_) c d <;>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hs with rfl | rfl <;>
    rcases hs' with rfl | rfl <;> decide


/-- the simple elementary matrices, which generate `SL₃(k)` -/
@[expose] def Gen4 (k : Type*) [Field k] : Set SL(3, k) :=
  {g | ∃ c : k, g = tv 0 1 (by decide) c ∨ g = tv 1 0 (by decide) c ∨ g = tv 1 2 (by decide) c ∨
    g = tv 2 1 (by decide) c}

theorem closure_Gen4 : Subgroup.closure (Gen4 k) = ⊤ := by
  refine CFSG.ClassicalGroups.SpecialLinear.eq_top_of_forall_transvection_mem _ ?_
  intro i j hij c
  have hm : ∀ g ∈ Gen4 k, g ∈ Subgroup.closure (Gen4 k) := fun g hg => Subgroup.subset_closure hg
  have h01 : ∀ c : k, tv 0 1 (by decide) c ∈ Subgroup.closure (Gen4 k) := fun c => hm _ ⟨c, Or.inl rfl⟩
  have h10 : ∀ c : k, tv 1 0 (by decide) c ∈ Subgroup.closure (Gen4 k) := fun c =>
    hm _ ⟨c, Or.inr (Or.inl rfl)⟩
  have h12 : ∀ c : k, tv 1 2 (by decide) c ∈ Subgroup.closure (Gen4 k) := fun c =>
    hm _ ⟨c, Or.inr (Or.inr (Or.inl rfl))⟩
  have h21 : ∀ c : k, tv 2 1 (by decide) c ∈ Subgroup.closure (Gen4 k) := fun c =>
    hm _ ⟨c, Or.inr (Or.inr (Or.inr rfl))⟩
  have hcomm : ∀ a b : SL(3, k), a ∈ Subgroup.closure (Gen4 k) → b ∈ Subgroup.closure (Gen4 k) →
      ⁅a, b⁆ ∈ Subgroup.closure (Gen4 k) := fun a b ha hb => by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  have h02 : ∀ c : k, tv 0 2 (by decide) c ∈ Subgroup.closure (Gen4 k) := fun c => by
    rw [← comm_t02 c]; exact hcomm _ _ (h01 c) (h12 1)
  have h20 : ∀ c : k, tv 2 0 (by decide) c ∈ Subgroup.closure (Gen4 k) := fun c => by
    rw [← comm_t20 c]; exact hcomm _ _ (h21 c) (h10 1)
  show tv i j hij c ∈ _
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  · exact h01 c
  · exact h02 c
  · exact h10 c
  · exact h12 c
  · exact h20 c
  · exact h21 c

theorem phi_gen {g : SL(3, k)} (hg : g ∈ Gen4 k) :
    ∃ (a : Fin (Tag.rank .E6)) (s : ℤ) (c : k), (a = nd 0 ∨ a = nd 2) ∧ (s = 1 ∨ s = -1) ∧
      phi g = e6Data_valid.xm k (s • Pi.single a 1) c := by
  obtain ⟨c, h | h | h | h⟩ := hg
  · exact ⟨nd 0, 1, c, Or.inl rfl, Or.inl rfl, by rw [h, phi_t01, one_smul]; rfl⟩
  · exact ⟨nd 0, -1, c, Or.inl rfl, Or.inr rfl, by rw [h, phi_t10, neg_one_smul]; rfl⟩
  · exact ⟨nd 2, 1, c, Or.inr rfl, Or.inl rfl, by rw [h, phi_t12, one_smul]; rfl⟩
  · exact ⟨nd 2, -1, c, Or.inr rfl, Or.inr rfl, by rw [h, phi_t21, neg_one_smul]; rfl⟩

theorem sigma_xm_smul_single (θ : k →+* k) {s : ℤ} (hs : s = 1 ∨ s = -1) (a : Fin (Tag.rank .E6))
    (c : k) : sigma k θ (e6Data_valid.xm k (s • Pi.single a 1) c) =
      e6Data_valid.xm k (s • Pi.single (rhoPerm a) 1) (θ c) := by
  rcases hs with rfl | rfl
  · simp only [one_smul]; exact sigma_xm_single θ a c
  · simp only [neg_one_smul]; exact sigma_xm_neg_single θ a c

theorem rhoPerm_nd0 : rhoPerm (nd 0) = nd 5 := by decide +kernel
theorem rhoPerm_nd2 : rhoPerm (nd 2) = nd 4 := by decide +kernel

theorem commute_phi_sigma_gen (θ : k →+* k) {g h : SL(3, k)} (hg : g ∈ Gen4 k) (hh : h ∈ Gen4 k) :
    Commute (phi g) (sigma k θ (phi h)) := by
  obtain ⟨a, s, c, ha, hs, hgc⟩ := phi_gen hg
  obtain ⟨a', s', c', ha', hs', hhc⟩ := phi_gen hh
  rw [hgc, hhc, sigma_xm_smul_single θ hs']
  refine commute_cross ⟨ha, ?_⟩ hs hs' c _
  rcases ha' with rfl | rfl
  · exact Or.inl rhoPerm_nd0
  · exact Or.inr rhoPerm_nd2

end CFSG.LeanEval.Ore.TwistedE6Core
