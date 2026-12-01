module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.SmallBlock

/-!
# Layers and the chain for `Small.lean`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix CFSG.ComponentClassification

variable {n : ℕ} {K : Type} [Field K]

/-- The coordinate vector `v` on layer `k` is reached by the list `βs` of twisted commutators. -/
@[expose] def Reach (n k : ℕ) (K : Type) [Field K] (βs : List (MulAut (SL n K)))
    (v : Fin n → K) : Prop :=
  ∃ xs : List (SL n K), xs.length = βs.length ∧ (∀ x ∈ xs, x ∈ Ulay n K k) ∧
    (List.zipWith twComm βs xs).prod ∈ Ulay n K k ∧
    crd n K k (List.zipWith twComm βs xs).prod = v

theorem reach_nil {k : ℕ} (hk : 1 ≤ k) : Reach n k K [] 0 :=
  ⟨[], rfl, by simp, by simp [Subgroup.one_mem], by simp [crd_one hk]⟩

theorem reach_append {k : ℕ} (hk : 1 ≤ k) {βs₁ βs₂ : List (MulAut (SL n K))} {v₁ v₂ : Fin n → K}
    (h1 : Reach n k K βs₁ v₁) (h2 : Reach n k K βs₂ v₂) : Reach n k K (βs₁ ++ βs₂) (v₁ + v₂) := by
  obtain ⟨xs1, l1, m1, p1, c1⟩ := h1
  obtain ⟨xs2, l2, m2, p2, c2⟩ := h2
  refine ⟨xs1 ++ xs2, by simp [l1, l2], ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact m1 x h
    · exact m2 x h
  · rw [List.zipWith_append l1.symm, List.prod_append]; exact mul_mem p1 p2
  · rw [List.zipWith_append l1.symm, List.prod_append, crd_mul hk p1 p2, c1, c2]

theorem zipWith_twComm_one (βs : List (MulAut (SL n K))) :
    (List.zipWith twComm βs (List.replicate βs.length (1 : SL n K))).prod = 1 := by
  induction βs with
  | nil => simp
  | cons β βs ih => simp [List.replicate_succ, ih, twComm]

theorem reach_zero {k : ℕ} (hk : 1 ≤ k) (βs : List (MulAut (SL n K))) : Reach n k K βs 0 :=
  ⟨List.replicate βs.length 1, by simp, fun x hx => by
    rw [List.eq_of_mem_replicate hx]; exact Subgroup.one_mem _,
    by rw [zipWith_twComm_one]; exact Subgroup.one_mem _, by rw [zipWith_twComm_one, crd_one hk]⟩

theorem block_list {k : ℕ} (hk : 1 ≤ k) (hn3 : 3 ≤ n) (hn5 : n ≤ 5) (c : Fin n)
    (hck : c.val + k < n) [Finite K] (hK : 12 < Nat.card K) (dsl : List (Adat K))
    (hlen : dsl.length = 5) (hε : ∀ d ∈ dsl, d.2.2 ≤ 1) :
    ∃ cs : List (SL n K), cs.length = 5 ∧ ∀ y : K,
      Reach n k K (List.zipWith (betaF n K) cs dsl) (Pi.single c y) := by
  let ds : Fin 5 → Adat K := fun i => dsl.get (i.cast hlen.symm)
  have hds : ∀ i, (ds i).2.2 ≤ 1 := fun i => hε _ (List.get_mem _ _)
  obtain ⟨cs', hcs'⟩ := block_fin hk hn3 hn5 c hck hK ds hds
  refine ⟨List.ofFn cs', by simp, fun y => ?_⟩
  obtain ⟨xs', hx1, hx2, hx3⟩ := hcs' y
  have e1 : List.zipWith (betaF n K) (List.ofFn cs') dsl =
      List.ofFn (fun i => betaF n K (cs' i) (ds i)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_zipWith, List.getElem_ofFn]
      rfl
  refine ⟨List.ofFn xs', by simp [e1, hlen], ?_⟩
  have e2 : List.zipWith twComm (List.zipWith (betaF n K) (List.ofFn cs') dsl) (List.ofFn xs') =
      List.ofFn (fun i => twComm (betaF n K (cs' i) (ds i)) (xs' i)) := by
    rw [e1]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_zipWith, List.getElem_ofFn]
  rw [e2]
  have hmem : ∀ x ∈ List.ofFn (fun i => twComm (betaF n K (cs' i) (ds i)) (xs' i)),
      x ∈ Ulay n K k := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hx2 i
  obtain ⟨p, cr⟩ := list_prod_Ulay hk _ hmem
  refine ⟨fun x hx => ?_, p, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact hx1 i
  · rw [cr, List.map_ofFn, List.sum_ofFn]; exact hx3

theorem layer_ind {k : ℕ} (hk : 1 ≤ k) (hn3 : 3 ≤ n) (hn5 : n ≤ 5) [Finite K]
    (hK : 12 < Nat.card K) : ∀ b : ℕ, ∀ dsl : List (Adat K), dsl.length = 5 * b →
    (∀ d ∈ dsl, d.2.2 ≤ 1) → ∃ cs : List (SL n K), cs.length = 5 * b ∧
      ∀ v : Fin n → K, (∀ a : Fin n, (b ≤ a.val ∨ n ≤ a.val + k) → v a = 0) →
        Reach n k K (List.zipWith (betaF n K) cs dsl) v := by
  intro b
  induction b with
  | zero =>
    intro dsl hlen _
    have : dsl = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst this
    refine ⟨[], rfl, fun v hv => ?_⟩
    have : v = 0 := funext fun a => hv a (Or.inl (Nat.zero_le _))
    subst this
    exact reach_nil hk
  | succ b ih =>
    intro dsl hlen hε
    have hlen1 : (dsl.take (5 * b)).length = 5 * b := by simp; omega
    have hlen2 : (dsl.drop (5 * b)).length = 5 := by simp; omega
    obtain ⟨cs₁, hc1, hr1⟩ := ih (dsl.take (5 * b)) hlen1
      (fun d hd => hε d (List.mem_of_mem_take hd))
    have hε2 : ∀ d ∈ dsl.drop (5 * b), d.2.2 ≤ 1 := fun d hd => hε d (List.mem_of_mem_drop hd)
    have hsplit : dsl = dsl.take (5 * b) ++ dsl.drop (5 * b) := (List.take_append_drop _ _).symm
    by_cases hb : ∃ (h : b < n), b + k < n
    · obtain ⟨hbn, hbk⟩ := hb
      obtain ⟨cs₂, hc2, hr2⟩ := block_list hk hn3 hn5 ⟨b, hbn⟩ hbk hK (dsl.drop (5 * b)) hlen2 hε2
      refine ⟨cs₁ ++ cs₂, by simp [hc1, hc2]; ring, fun v hv => ?_⟩
      rw [hsplit, List.zipWith_append (by rw [hc1, hlen1])]
      have := reach_append hk (hr1 (Function.update v ⟨b, hbn⟩ 0) (fun a ha => by
        by_cases hac : a = ⟨b, hbn⟩
        · subst hac; simp
        · rw [Function.update_of_ne hac]
          apply hv
          have : a.val ≠ b := fun e => hac (Fin.ext e)
          omega)) (hr2 (v ⟨b, hbn⟩))
      convert this using 2
      funext a
      by_cases hac : a = ⟨b, hbn⟩
      · subst hac; simp
      · simp [Function.update_of_ne hac, Pi.single_apply, hac]
    · refine ⟨cs₁ ++ List.replicate 5 1, by simp [hc1]; ring, fun v hv => ?_⟩
      rw [hsplit, List.zipWith_append (by rw [hc1, hlen1])]
      have := reach_append hk (hr1 v (fun a ha => by
        by_cases hab : a.val = b
        · apply hv; right
          by_contra hcon
          exact hb ⟨hab ▸ a.isLt, by omega⟩
        · apply hv; omega))
        (reach_zero hk (List.zipWith (betaF n K) (List.replicate 5 1) (dsl.drop (5 * b))))
      simpa using this

theorem layer_cover_sm {k : ℕ} (hk : 1 ≤ k) (hn3 : 3 ≤ n) (hn5 : n ≤ 5) [Finite K]
    (hK : 12 < Nat.card K) (dsl : List (Adat K)) (hlen : dsl.length = 25)
    (hε : ∀ d ∈ dsl, d.2.2 ≤ 1) :
    ∃ cs : List (SL n K), cs.length = 25 ∧ ∀ g ∈ Ulay n K k, ∃ xs : List (SL n K),
      xs.length = 25 ∧ (∀ x ∈ xs, x ∈ Ulay n K k) ∧
      (List.zipWith twComm (List.zipWith (betaF n K) cs dsl) xs).prod ∈ Ulay n K k ∧
      ((List.zipWith twComm (List.zipWith (betaF n K) cs dsl) xs).prod)⁻¹ * g ∈ Ulay n K (k + 1) :=
          by
  obtain ⟨cs, hc, hr⟩ := layer_ind hk hn3 hn5 hK 5 dsl (by simpa using hlen) hε
  refine ⟨cs, by simpa using hc, fun g hg => ?_⟩
  obtain ⟨xs, hl, hm, hp, hcr⟩ := hr (crd n K k g) (fun a ha => by
    rcases ha with ha | ha
    · omega
    · simp only [crd]; rw [dif_neg (by omega)])
  refine ⟨xs, by simpa [hlen, List.length_zipWith, hc] using hl, hm, hp, ?_⟩
  apply mem_Ulay_succ hk (mul_mem (inv_mem hp) hg)
  rw [crd_mul hk (inv_mem hp) hg, crd_inv hk hp, hcr]; abel

theorem chain {j d : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5) [Finite K] (hK : 12 < Nat.card K)
    (hjd : j + d = n) (hj : 1 ≤ j) : ∀ dsl : List (Adat K), 25 * d ≤ dsl.length →
    (∀ x ∈ dsl, x.2.2 ≤ 1) → ∃ cs : List (SL n K), cs.length = dsl.length ∧
      ∀ g ∈ Ulay n K j, ∃ xs : List (SL n K), xs.length = dsl.length ∧
        (∀ x ∈ xs, x ∈ Ulay n K j) ∧
        g = (List.zipWith twComm (List.zipWith (betaF n K) cs dsl) xs).prod := by
  induction d generalizing j with
  | zero =>
    intro dsl _ _
    refine ⟨List.replicate dsl.length 1, by simp, fun g hg => ?_⟩
    have hg1 : g = 1 := by
      apply Subtype.ext
      ext a b
      have := Ulay_apply_sm hg a b (by have := b.isLt; omega)
      simpa using this
    refine ⟨List.replicate dsl.length 1, by simp, fun x hx => ?_, ?_⟩
    · rw [List.eq_of_mem_replicate hx]; exact Subgroup.one_mem _
    · have h := zipWith_twComm_one (List.zipWith (betaF n K) (List.replicate dsl.length 1) dsl)
      simp only [List.length_zipWith, List.length_replicate, min_self] at h
      rw [hg1, h]
  | succ d ih =>
    intro dsl hlen hε
    have hlen1 : (dsl.take 25).length = 25 := by simp; omega
    have hlen2 : 25 * d ≤ (dsl.drop 25).length := by simp; omega
    obtain ⟨cs₁, hc1, hr1⟩ := layer_cover_sm hj hn3 hn5 hK (dsl.take 25) hlen1
      (fun x hx => hε x (List.mem_of_mem_take hx))
    obtain ⟨cs₂, hc2, hr2⟩ := ih (j := j + 1) (by omega) (by omega) (dsl.drop 25) hlen2
      (fun x hx => hε x (List.mem_of_mem_drop hx))
    have hsplit : dsl = dsl.take 25 ++ dsl.drop 25 := (List.take_append_drop _ _).symm
    refine ⟨cs₁ ++ cs₂, by simp [hc1, hc2]; omega, fun g hg => ?_⟩
    obtain ⟨xs₁, hl1, hm1, hp1, hq1⟩ := hr1 g hg
    obtain ⟨xs₂, hl2, hm2, he2⟩ := hr2 _ hq1
    refine ⟨xs₁ ++ xs₂, by simp [hl1, hl2]; omega, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact hm1 x h
      · exact Ulay_anti (Nat.le_succ j) (hm2 x h)
    · have e1 : List.zipWith (betaF n K) (cs₁ ++ cs₂) dsl =
          List.zipWith (betaF n K) cs₁ (dsl.take 25) ++
              List.zipWith (betaF n K) cs₂ (dsl.drop 25) := by
        conv_lhs => rw [hsplit]
        rw [List.zipWith_append (by rw [hc1, hlen1])]
      rw [e1, List.zipWith_append (by simp [hl1, hc1, hlen1]), List.prod_append, ← he2]
      simp

end NikolovSegal.Quasisimple.LargeField.A
