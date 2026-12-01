module

public import LeanEval.Ore.Lie.PSU.Small2.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# N3 (part 1): a 2-dimensional anti-invariant subspace (Sourour, `m = 2`)
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]


section Aux

variable {V Q : Type*} [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]

lemma const_of_line (π h : V →ₗ[K] Q) (w0 : V) (hw0 : π w0 ≠ 0)
    (hπ : ∀ w, π w ≠ 0 → ∃ l : K, h w = l • π w)
    (hu : ∀ w, π w ≠ 0 → ∃ u, ∀ s t : K, s • π w + t • π u = 0 → s = 0 ∧ t = 0) :
    ∃ c : K, ∀ w, h w = c • π w := by
  choose! lam hlam using hπ
  have key : ∀ w w', π w ≠ 0 → π w' ≠ 0 →
      (∀ s t : K, s • π w + t • π w' = 0 → s = 0 ∧ t = 0) → lam w = lam w' := by
    intro w w' hw hw' hind
    have h1 := hlam w hw
    have h2 := hlam w' hw'
    have hne : π (w + w') ≠ 0 := by
      intro h0
      have := hind 1 1 (by simpa using h0)
      simp at this
    have h3 := hlam (w + w') hne
    rw [map_add, map_add, h1, h2] at h3
    have h4 : (lam w - lam (w + w')) • π w + (lam w' - lam (w + w')) • π w' = 0 := by
      linear_combination (norm := module) h3
    have h5 := hind _ _ h4
    have h6 := sub_eq_zero.1 h5.1
    have h7 := sub_eq_zero.1 h5.2
    rw [h6, h7]
  have eq0 : ∀ w, π w ≠ 0 → lam w = lam w0 := by
    intro w hw
    obtain ⟨u, hu1⟩ := hu w hw
    have hu0 : π u ≠ 0 := by
      intro h0
      have := hu1 0 1 (by simp [h0])
      simp at this
    have e1 := key w u hw hu0 hu1
    by_cases hind : ∀ s t : K, s • π w + t • π w0 = 0 → s = 0 ∧ t = 0
    · exact key w w0 hw hw0 hind
    · push Not at hind
      obtain ⟨s, t, hst, hne⟩ := hind
      have ht : t ≠ 0 := by
        intro ht
        subst ht
        rw [zero_smul, add_zero] at hst
        rcases smul_eq_zero.1 hst with h | h
        · exact (hne h rfl).elim
        · exact hw h
      have hmu : π w0 = (-(t⁻¹ * s)) • π w := by
        have : t • π w0 = -(s • π w) := eq_neg_of_add_eq_zero_right hst
        calc π w0 = t⁻¹ • (t • π w0) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = _ := by rw [this, smul_neg, smul_smul, neg_smul]
      have hind2 : ∀ s' t' : K, s' • π w0 + t' • π u = 0 → s' = 0 ∧ t' = 0 := by
        intro s' t' h0
        rw [hmu, smul_smul] at h0
        obtain ⟨a, b⟩ := hu1 _ _ h0
        refine ⟨?_, b⟩
        have hm : (-(t⁻¹ * s)) ≠ 0 := by
          intro h
          apply hw0
          rw [hmu, h, zero_smul]
        exact (mul_eq_zero.1 a).resolve_right hm
      rw [e1, key w0 u hw0 hu0 hind2]
  refine ⟨lam w0, fun w => ?_⟩
  by_cases hw : π w = 0
  · have hne : π (w + w0) ≠ 0 := by rwa [map_add, hw, zero_add]
    have h1 := hlam (w + w0) hne
    have h2 := hlam w0 hw0
    rw [eq0 _ hne, map_add, map_add, hw, zero_add, h2] at h1
    rw [hw, smul_zero]
    simpa using h1
  · rw [hlam w hw, eq0 w hw]

end Aux


section Aux2

open Module Submodule

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma exists_not_mem_of_finrank (T : Submodule K V) (hT : finrank K T ≤ 3)
    (hn : 4 ≤ finrank K V) : ∃ u, u ∉ T := by
  by_contra hcon
  push Not at hcon
  have : T = ⊤ := eq_top_iff.2 fun x _ => hcon x
  rw [this, finrank_top] at hT
  omega

lemma finrank_span_pair_le (x y : V) : finrank K (span K {x, y}) ≤ 2 := by
  classical
  have := finrank_span_finset_le_card (R := K) ({x, y} : Finset V)
  have h2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
  try simp only [Set.finrank] at this
  have e : (↑({x, y} : Finset V) : Set V) = {x, y} := by simp
  rw [e] at this
  omega

lemma finrank_span_triple_le (x y z : V) : finrank K (span K {x, y, z}) ≤ 3 := by
  classical
  have := finrank_span_finset_le_card (R := K) ({x, y, z} : Finset V)
  have h2 : ({x, y, z} : Finset V).card ≤ 3 := Finset.card_le_three
  try simp only [Set.finrank] at this
  have e : (↑({x, y, z} : Finset V) : Set V) = {x, y, z} := by simp
  rw [e] at this
  omega

lemma eig_of_not_li (f : V →ₗ[K] V) (w : V) (hw : w ≠ 0)
    (h : ¬ LinearIndependent K ![w, f w]) : ∃ l : K, f w = l • w := by
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨s, t, hst, hne⟩ := h
  have ht : t ≠ 0 := by
    intro ht
    subst ht
    rw [zero_smul, add_zero] at hst
    rcases smul_eq_zero.1 hst with h | h
    · exact (hne h rfl).elim
    · exact hw h
  refine ⟨-(t⁻¹ * s), ?_⟩
  have : t • f w = -(s • w) := eq_neg_of_add_eq_zero_right hst
  calc f w = t⁻¹ • (t • f w) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    _ = _ := by rw [this, smul_neg, smul_smul, neg_smul]

lemma exists_eigen_const (f : V →ₗ[K] V) (hn : 4 ≤ finrank K V)
    (h : ∀ v, ¬ LinearIndependent K ![v, f v]) : ∃ c : K, f = c • LinearMap.id := by
  have hev : ∀ w : V, w ≠ 0 → ∃ l : K, f w = l • w := fun w hw => eig_of_not_li f w hw (h w)
  have hex : ∃ w0 : V, w0 ≠ 0 := by
    by_contra hc
    push Not at hc
    have : finrank K V = 0 := by
      rw [finrank_zero_iff]
      exact ⟨fun a b => by rw [hc a, hc b]⟩
    omega
  obtain ⟨w0, hw0⟩ := hex
  obtain ⟨c, hc⟩ := const_of_line (LinearMap.id : V →ₗ[K] V) f w0 hw0
    (fun w hw => hev w hw)
    (fun w hw => by
      obtain ⟨u, hu⟩ := exists_not_mem_of_finrank (K := K) (span K {w, w, w}) (finrank_span_triple_le _ _ _) hn
      refine ⟨u, fun s t hst => ?_⟩
      simp only [LinearMap.id_apply] at hst
      by_cases ht : t = 0
      · subst ht
        rw [zero_smul, add_zero] at hst
        rcases smul_eq_zero.1 hst with h | h
        · exact ⟨h, rfl⟩
        · exact (hw h).elim
      · exfalso
        apply hu
        have : u = (-(t⁻¹ * s)) • w := by
          have : t • u = -(s • w) := eq_neg_of_add_eq_zero_right hst
          calc u = t⁻¹ • (t • u) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
            _ = _ := by rw [this, smul_neg, smul_smul, neg_smul]
        rw [this]
        exact smul_mem _ _ (subset_span (by simp)))
  exact ⟨c, LinearMap.ext fun w => by simpa using hc w⟩

lemma lemA (f : V →ₗ[K] V) (hn : 4 ≤ finrank K V)
    (H : ∀ v w, ¬ LinearIndependent K ![v, w, f v, f w]) (v : V)
    (hv : LinearIndependent K ![v, f v]) :
    ∃ c : K, ∀ w, ((f - c • LinearMap.id : V →ₗ[K] V) w) ∈ span K {v, f v} := by
  set S := span K {v, f v} with hSdef
  have hdep : ∀ w, ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ a • w + b • f w ∈ S := by
    intro w
    have h := H v w
    rw [Fintype.not_linearIndependent_iff] at h
    obtain ⟨g, hg, i, hi⟩ := h
    simp [Fin.sum_univ_four] at hg
    by_cases h13 : g 1 = 0 ∧ g 3 = 0
    · exfalso
      rw [h13.1, h13.2] at hg
      simp only [zero_smul, add_zero, zero_add] at hg
      have hg' : g 0 • v + g 2 • f v = 0 := by
        exact hg
      have := LinearIndependent.pair_iff.1 hv _ _ hg'
      fin_cases i <;> simp_all
    · refine ⟨g 1, g 3, ?_, ?_⟩
      · by_contra hc
        push Not at hc
        exact h13 hc
      · rw [hSdef, mem_span_pair]
        refine ⟨-g 0, -g 2, ?_⟩
        have : g 1 • w + g 3 • f w = -(g 0 • v + g 2 • f v) := by
          apply eq_neg_of_add_eq_zero_left
          rw [← hg]; abel
        rw [this]; module
  have hline : ∀ w, S.mkQ w ≠ 0 → ∃ l : K, S.mkQ (f w) = l • S.mkQ w := by
    intro w hw
    have hwS : w ∉ S := fun h => hw ((mkQ_apply _ _).trans ((Quotient.mk_eq_zero _).2 h))
    obtain ⟨a, b, hab, hmem⟩ := hdep w
    have h0 : a • S.mkQ w + b • S.mkQ (f w) = 0 := by
      rw [← map_smul, ← map_smul, ← map_add]
      exact (Quotient.mk_eq_zero _).2 hmem
    have hb : b ≠ 0 := by
      intro hb
      subst hb
      have ha : a ≠ 0 := hab.resolve_right (by simp)
      simp only [zero_smul, add_zero] at hmem
      exact hwS ((smul_mem_iff S ha).1 hmem)
    refine ⟨-(b⁻¹ * a), ?_⟩
    have : b • S.mkQ (f w) = -(a • S.mkQ w) := eq_neg_of_add_eq_zero_right h0
    calc S.mkQ (f w) = b⁻¹ • (b • S.mkQ (f w)) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      _ = _ := by rw [this, smul_neg, smul_smul, neg_smul]
  have hout : ∀ w, S.mkQ w ≠ 0 → ∃ u, ∀ s t : K, s • S.mkQ w + t • S.mkQ u = 0 → s = 0 ∧ t = 0 := by
    intro w hw
    have hwS : w ∉ S := fun h => hw ((mkQ_apply _ _).trans ((Quotient.mk_eq_zero _).2 h))
    obtain ⟨u, hu⟩ := exists_not_mem_of_finrank (K := K) (span K {v, f v, w})
      (finrank_span_triple_le _ _ _) hn
    have hST : S ≤ span K {v, f v, w} := span_mono (by intro x hx; simp at hx ⊢; tauto)
    have hwT : w ∈ span K {v, f v, w} := subset_span (by simp)
    refine ⟨u, fun s t hst => ?_⟩
    rw [← map_smul, ← map_smul, ← map_add] at hst
    have hm : s • w + t • u ∈ S := (Quotient.mk_eq_zero _).1 hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero] at hm
      refine ⟨?_, rfl⟩
      by_contra hs
      exact hwS ((smul_mem_iff S hs).1 hm)
    · exfalso
      apply hu
      have h1 : t • u ∈ span K {v, f v, w} := by
        have : t • u = (s • w + t • u) - s • w := by abel
        rw [this]
        exact sub_mem (hST hm) (smul_mem _ _ hwT)
      exact (smul_mem_iff _ ht).1 h1
  obtain ⟨w0, hw0⟩ : ∃ w0, S.mkQ w0 ≠ 0 := by
    obtain ⟨u, hu⟩ := exists_not_mem_of_finrank (K := K) S
      (by simpa [hSdef] using (finrank_span_pair_le (K := K) v (f v)).trans (by norm_num)) hn
    exact ⟨u, fun h => hu ((Quotient.mk_eq_zero _).1 h)⟩
  obtain ⟨c, hc⟩ := const_of_line S.mkQ (S.mkQ ∘ₗ f) w0 hw0 hline hout
  refine ⟨c, fun w => ?_⟩
  rw [← Quotient.mk_eq_zero]
  have := hc w
  simp only [LinearMap.comp_apply] at this
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [← mkQ_apply, map_sub, map_smul, this, sub_self]

lemma lemB (f : V →ₗ[K] V) (hn : 4 ≤ finrank K V)
    (hr : ∀ c : K, 2 ≤ finrank K (LinearMap.range (f - c • LinearMap.id : V →ₗ[K] V)))
    (H : ∀ v w, ¬ LinearIndependent K ![v, w, f v, f w]) (x : V)
    (hx : LinearIndependent K ![x, f x]) :
    ∃ c : K, LinearMap.range (f - c • LinearMap.id : V →ₗ[K] V) = span K {x, f x} := by
  obtain ⟨c, hc⟩ := lemA f hn H x hx
  refine ⟨c, ?_⟩
  have hle : LinearMap.range (f - c • LinearMap.id : V →ₗ[K] V) ≤ span K {x, f x} := by
    rintro _ ⟨w, rfl⟩
    exact hc w
  exact eq_of_le_of_finrank_le hle ((finrank_span_pair_le x (f x)).trans (hr c))

lemma exists_not_mem_two (A B : Submodule K V) (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    ∃ x, x ∉ A ∧ x ∉ B := by
  obtain ⟨u, hu⟩ : ∃ u, u ∉ A := by
    by_contra h; push Not at h; exact hA (eq_top_iff.2 fun x _ => h x)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ B := by
    by_contra h; push Not at h; exact hB (eq_top_iff.2 fun x _ => h x)
  by_cases h1 : u ∈ B
  · by_cases h2 : w ∈ A
    · refine ⟨u + w, fun h => hu ?_, fun h => hw ?_⟩
      · simpa using sub_mem h h2
      · simpa using sub_mem h h1
    · exact ⟨w, h2, hw⟩
  · exact ⟨u, hu, h1⟩

theorem key (f : V →ₗ[K] V) (hn : 4 ≤ finrank K V)
    (hr : ∀ c : K, 2 ≤ finrank K (LinearMap.range (f - c • LinearMap.id : V →ₗ[K] V))) :
    ∃ v w : V, LinearIndependent K ![v, w, f v, f w] := by
  by_contra H
  push Not at H
  obtain ⟨v, hv⟩ : ∃ v, LinearIndependent K ![v, f v] := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := exists_eigen_const f hn h
    have := hr c
    rw [hc, sub_self, LinearMap.range_zero, finrank_bot] at this
    omega
  obtain ⟨c, hcS⟩ := lemB f hn hr H v hv
  set S := LinearMap.range (f - c • LinearMap.id : V →ₗ[K] V) with hSdef
  have hSle : finrank K S ≤ 2 := by rw [hcS]; exact finrank_span_pair_le _ _
  have hSne : S ≠ ⊤ := by
    intro h
    have := finrank_top K V
    rw [← h] at this
    omega
  have hker : LinearMap.ker (f - c • LinearMap.id : V →ₗ[K] V) ≠ ⊤ := by
    intro h
    have h0 : (f - c • LinearMap.id : V →ₗ[K] V) = 0 := LinearMap.ker_eq_top.1 h
    have := hr c
    rw [h0, LinearMap.range_zero, finrank_bot] at this
    omega
  obtain ⟨x, hxS, hxk⟩ := exists_not_mem_two S _ hSne hker
  have hx0 : x ≠ 0 := fun h => hxS (h ▸ zero_mem _)
  have hxLI : LinearIndependent K ![x, f x] := by
    by_contra hli
    obtain ⟨l, hl⟩ := eig_of_not_li f x hx0 hli
    by_cases hlc : l = c
    · apply hxk
      simp [LinearMap.mem_ker, hl, hlc]
    · apply hxS
      have hm : (l - c) • x ∈ S := ⟨x, by simp [hl, sub_smul]⟩
      exact (smul_mem_iff _ (sub_ne_zero.2 hlc)).1 hm
  obtain ⟨c', hc'⟩ := lemB f hn hr H x hxLI
  set S' := LinearMap.range (f - c' • LinearMap.id : V →ₗ[K] V) with hS'def
  have hxS' : x ∈ S' := by rw [hc']; exact subset_span (by simp)
  have hcc : c' ≠ c := by
    intro h
    apply hxS
    show x ∈ LinearMap.range (f - c • LinearMap.id : V →ₗ[K] V)
    rw [← h]; exact hxS'
  have htop : S ⊔ S' = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have h1 : (f - c • LinearMap.id : V →ₗ[K] V) y ∈ S ⊔ S' := mem_sup_left ⟨y, rfl⟩
    have h2 : (f - c' • LinearMap.id : V →ₗ[K] V) y ∈ S ⊔ S' := mem_sup_right ⟨y, rfl⟩
    have h3 := sub_mem h1 h2
    have h4 : (c' - c) • y ∈ S ⊔ S' := by
      convert h3 using 1
      simp [sub_smul]
    exact (smul_mem_iff _ (sub_ne_zero.2 hcc)).1 h4
  have hS'le : finrank K S' ≤ 2 := by rw [hc']; exact finrank_span_pair_le _ _
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S S'
  rw [htop, finrank_top] at hdim
  have hinf : S ⊓ S' = ⊥ := by
    rw [← finrank_eq_zero]
    omega
  have hxe : (f - c • LinearMap.id : V →ₗ[K] V) x ∈ S ⊓ S' := by
    refine ⟨⟨x, rfl⟩, ?_⟩
    have : (f - c • LinearMap.id : V →ₗ[K] V) x
        = (f - c' • LinearMap.id : V →ₗ[K] V) x + (c' - c) • x := by
      simp [sub_smul]
    rw [this]
    exact add_mem ⟨x, rfl⟩ (smul_mem _ _ hxS')
  rw [hinf, mem_bot] at hxe
  exact hxk hxe

end Aux2

/-- Nielsen §3 Lemma "Sourour" for `m = 2`: if `n ≥ 4` and `M - c` has rank `≥ 2` for every `c ∈ K`
then there are `v, w` with `v, w, Mv, Mw` linearly independent (a 2-dim `T` with `T ∩ M T = 0`). -/
theorem exists_antiinv_two (hn : 4 ≤ Fintype.card ι) (M : Matrix ι ι K)
    (hr : ∀ c : K, 2 ≤ (M - c • 1).rank) :
    ∃ v w : ι → K, LinearIndependent K ![v, w, M *ᵥ v, M *ᵥ w] := by
  have h := key (K := K) (V := ι → K) (Matrix.mulVecLin M)
    (by rwa [Module.finrank_fintype_fun_eq_card])
    (fun c => by
      have e : (Matrix.mulVecLin M - c • LinearMap.id : (ι → K) →ₗ[K] (ι → K))
          = Matrix.mulVecLin (M - c • 1) := by
        ext x : 1
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [e]
      exact hr c)
  simpa using h

end CFSG.LeanEval.Ore.GLNielsen
