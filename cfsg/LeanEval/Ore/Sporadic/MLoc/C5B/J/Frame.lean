module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Gamma

/-!
# C5B-J frame: the quotient `Γ = C_G(w) / ⟨z⟩` and matrix-reachability

`Reach γ M` : `γ ∈ Γ` has a lift acting on `Q/Z` by the list-matrix `M`.  Reach is closed under products,
inverses, words; matrices of the same element agree (`Reach_unique`), so elements of `Γ` are determined by
matrices and conversely.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

/-- well-formed list matrix: `6 × 6` with entries `< 5` -/
@[expose] def WFM (A : List (List ℕ)) : Prop :=
  A.length = 6 ∧ ∀ r ∈ A, r.length = 6 ∧ ∀ x ∈ r, x < 5

instance (A : List (List ℕ)) : Decidable (WFM A) := by unfold WFM; infer_instance

theorem WFM_idM : WFM idM := by decide

theorem WFM_mmul (X Y : List (List ℕ)) : WFM (mmul X Y) := by
  unfold WFM mmul
  refine ⟨by simp, ?_⟩
  intro r hr
  simp only [List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  refine ⟨by simp, ?_⟩
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨k, -, rfl⟩ := hx
  exact Nat.mod_lt _ (by norm_num)

/-- matrix power: `mpow M (n+1) = M · Mⁿ` -/
@[expose] def mpow (M : List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => idM
  | n + 1 => mmul M (mpow M n)

theorem WFM_mpow (M : List (List ℕ)) (n : ℕ) : WFM (mpow M n) := by
  cases n with
  | zero => exact WFM_idM
  | succ n => exact WFM_mmul _ _

theorem Act_pow {G : Type*} [Group G] {D : HeisData G} {g : G} {M : List (List ℕ)}
    (h : Act D g M) (n : ℕ) : Act D (g ^ n) (mpow M n) := by
  induction n with
  | zero => rw [pow_zero]; exact Act_one D
  | succ n ih => rw [pow_succ]; exact Act_mul D ih h

variable {G : Type*} [Group G] {D : HeisData G}

/-- an action matrix is unique among well-formed matrices -/
theorem Act_unique (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    {g : G} {A A' : List (List ℕ)} (h : Act D g A) (h' : Act D g A') (hA : WFM A) (hA' : WFM A') :
    A = A' := by
  have hrow : ∀ i : Fin 6, A.getD i [] = A'.getD i [] := by
    intro i
    have e := (h i).symm.trans (h' i)
    have hN : ∀ B : List (List ℕ), WFM B → Norm (B.getD i []) := by
      intro B hB
      have hi : (i : ℕ) < B.length := by rw [hB.1]; exact i.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hB.2 _ (List.getElem_mem hi)
    exact pt_inj D hω _ _ (hN A hA) (hN A' hA') e
  apply List.ext_getElem (by rw [hA.1, hA'.1])
  intro i hi hi'
  have := hrow ⟨i, by rw [hA.1] at hi; exact hi⟩
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using this

namespace JSetup

variable [Finite G] (S : JSetup D)

/-- `⟨z⟩` inside `Cs` -/
@[expose] def zsub : Subgroup S.Cs := (Subgroup.zpowers D.z).subgroupOf S.Cs

theorem mem_zsub {g : S.Cs} : g ∈ S.zsub ↔ (g : G) ∈ Subgroup.zpowers D.z := Iff.rfl

instance zsub_normal : S.zsub.Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [mem_zsub] at hn ⊢
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hn
  have hc : (g : G) * (n : G) = (n : G) * (g : G) := by
    rw [← hk]
    exact (Commute.zpow_right (show Commute (g : G) D.z from D.hzc _) k).eq
  have : ((g * n * g⁻¹ : S.Cs) : G) = (n : G) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    calc (g : G) * n * (g : G)⁻¹ = (n : G) * g * (g : G)⁻¹ := by rw [← hc]
      _ = n := by group
  rw [this]; exact hn

/-- `Γ = C_G(w) / ⟨z⟩` -/
abbrev Gam : Type _ := S.Cs ⧸ S.zsub

/-- `γ ∈ Γ` has a lift acting on `Q/Z` by the list-matrix `M` -/
@[expose] def Reach (γ : S.Gam) (M : List (List ℕ)) : Prop :=
  ∃ g : S.Cs, γ = QuotientGroup.mk g ∧ Act D (g : G) M

variable {S}

theorem Reach_one : S.Reach 1 idM := ⟨1, rfl, Act_one D⟩

theorem Reach_mul {γ δ : S.Gam} {A B : List (List ℕ)} (hγ : S.Reach γ A) (hδ : S.Reach δ B) :
    S.Reach (γ * δ) (mmul B A) := by
  obtain ⟨g, rfl, hg⟩ := hγ
  obtain ⟨h, rfl, hh⟩ := hδ
  exact ⟨g * h, rfl, Act_mul D hg hh⟩

theorem Reach_inv {γ : S.Gam} {A A' : List (List ℕ)} (hγ : S.Reach γ A) (h : mmul A' A = idM) :
    S.Reach γ⁻¹ A' := by
  obtain ⟨g, rfl, hg⟩ := hγ
  exact ⟨g⁻¹, rfl, Act_inv D hg h⟩

theorem Reach_pow {γ : S.Gam} {M : List (List ℕ)} (h : S.Reach γ M) (n : ℕ) :
    S.Reach (γ ^ n) (mpow M n) := by
  obtain ⟨g, rfl, hg⟩ := h
  exact ⟨g ^ n, rfl, Act_pow hg n⟩

theorem zpow_mem_zsub (g : S.Cs) (k : ℕ) (hz : D.z ^ k ∈ S.Cs) :
    (⟨(g : G) * D.z ^ k, S.Cs.mul_mem g.2 hz⟩ : S.Cs) = g * ⟨D.z ^ k, hz⟩ := rfl

theorem mk_eq_of_eq_zpow {g h : S.Cs} (k : ℕ) (hk : (h : G) = g * D.z ^ k) :
    (QuotientGroup.mk h : S.Gam) = QuotientGroup.mk g := by
  rw [QuotientGroup.eq, mem_zsub]
  have : ((h⁻¹ * g : S.Cs) : G) = (D.z ^ k)⁻¹ := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hk]; group
  rw [this]
  exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)

/-- elements with the same action matrix are equal in `Γ` -/
theorem Reach_unique_el (hCs : Nat.card S.Cs ≤ 6048000) {γ δ : S.Gam} {A : List (List ℕ)}
    (hγ : S.Reach γ A) (hδ : S.Reach δ A) : γ = δ := by
  obtain ⟨g, rfl, hg⟩ := hγ
  obtain ⟨h, rfl, hh⟩ := hδ
  obtain ⟨k, hk⟩ := S.eq_zpow_of_Act hCs g.2 h.2 hg hh
  exact (mk_eq_of_eq_zpow k hk).symm

/-- the same element has a unique well-formed action matrix -/
theorem Reach_unique_mat (hCs : Nat.card S.Cs ≤ 6048000) {γ : S.Gam} {A A' : List (List ℕ)}
    (hγ : S.Reach γ A) (hγ' : S.Reach γ A') (hA : WFM A) (hA' : WFM A') : A = A' := by
  obtain ⟨g, hgγ, hg⟩ := hγ
  obtain ⟨g', hg'γ, hg'⟩ := hγ'
  have hmk : (QuotientGroup.mk g' : S.Gam) = QuotientGroup.mk g := hg'γ.symm.trans hgγ
  rw [QuotientGroup.eq, mem_zsub] at hmk
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmk
  obtain ⟨m, hm⟩ := D.zpow_exists_nat k
  have hgg' : (g : G) = g' * D.z ^ m := by
    have h1 : ((g'⁻¹ * g : S.Cs) : G) = D.z ^ m := by rw [← hm, hk]
    have h2 : ((g'⁻¹ * g : S.Cs) : G) = (g' : G)⁻¹ * g := rfl
    rw [h2] at h1
    calc (g : G) = (g' : G) * ((g' : G)⁻¹ * (g : G)) := by group
      _ = (g' : G) * D.z ^ m := by rw [h1]
  have := Act_zpow (D := D) (g' : G) A' m hg'
  rw [← hgg'] at this
  exact Act_unique S.hω hg this hA hA'

end JSetup

end CFSG.LeanEval.Ore.M.C5B
