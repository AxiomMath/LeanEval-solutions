module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Comm

/-! # Formal signed products of conjugates, and formal quadratic expressions

`evalL l c` is a product of conjugates `c^g` and their inverses (a "linear" expression in `c`),
`evalQ q c` a product of `[c^g, c^h]^e` (a "quadratic" expression in `c`). -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

/-- A signed product of conjugates of `c`. -/
@[expose] def evalL (l : List (G × Bool)) (c : G) : G :=
  (l.map fun t => if t.2 then pconj c t.1 else (pconj c t.1)⁻¹).prod

/-- A product of commutators `[c^g, c^h]^e`. -/
@[expose] def evalQ (q : List (ℤ × G × G)) (c : G) : G :=
  (q.map fun t => (pcomm (pconj c t.2.1) (pconj c t.2.2)) ^ t.1).prod

@[simp] theorem evalL_nil (c : G) : evalL ([] : List (G × Bool)) c = 1 := by simp [evalL]

theorem evalL_cons (t : G × Bool) (l : List (G × Bool)) (c : G) :
    evalL (t :: l) c = (if t.2 then pconj c t.1 else (pconj c t.1)⁻¹) * evalL l c := by
  simp [evalL]

theorem evalL_append (l₁ l₂ : List (G × Bool)) (c : G) :
    evalL (l₁ ++ l₂) c = evalL l₁ c * evalL l₂ c := by
  simp [evalL]

theorem evalL_singleton_true (g c : G) : evalL [(g, true)] c = pconj c g := by simp [evalL]

/-- Inverse of a formal expression. -/
@[expose] def invL (l : List (G × Bool)) : List (G × Bool) :=
  l.reverse.map fun t => (t.1, !t.2)

theorem evalL_invL (l : List (G × Bool)) (c : G) : evalL (invL l) c = (evalL l c)⁻¹ := by
  induction l with
  | nil => simp [invL]
  | cons t l ih =>
    have : invL (t :: l) = invL l ++ [(t.1, !t.2)] := by simp [invL]
    rw [this, evalL_append, ih, evalL_cons, evalL_cons]
    cases h : t.2 <;> simp [h, evalL]

/-- Conjugate a formal expression by `h`. -/
@[expose] def conjL (l : List (G × Bool)) (h : G) : List (G × Bool) :=
  l.map fun t => (t.1 * h, t.2)

theorem evalL_conjL (l : List (G × Bool)) (h c : G) :
    evalL (conjL l h) c = pconj (evalL l c) h := by
  induction l with
  | nil => simp [conjL, pconj]
  | cons t l ih =>
    have : conjL (t :: l) h = (t.1 * h, t.2) :: conjL l h := by simp [conjL]
    rw [this, evalL_cons, ih, evalL_cons, pconj_mul]
    cases h' : t.2 <;> simp [h', pconj_pconj, pconj_inv]

/-- `[a, g]` for `a = evalL l c`. -/
@[expose] def pcommL (l : List (G × Bool)) (g : G) : List (G × Bool) := invL l ++ conjL l g

theorem evalL_pcommL (l : List (G × Bool)) (g c : G) :
    evalL (pcommL l g) c = pcomm (evalL l c) g := by
  rw [pcommL, evalL_append, evalL_invL, evalL_conjL, pcomm_eq_inv_mul_pconj]

theorem evalQ_nil (c : G) : evalQ ([] : List (ℤ × G × G)) c = 1 := by simp [evalQ]

theorem evalQ_append (q₁ q₂ : List (ℤ × G × G)) (c : G) :
    evalQ (q₁ ++ q₂) c = evalQ q₁ c * evalQ q₂ c := by
  simp [evalQ]

theorem evalL_flatten (ls : List (List (G × Bool))) (c : G) :
    evalL ls.flatten c = (ls.map fun l => evalL l c).prod := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [evalL_append, ih]

theorem pcomm_central_left {z : G} (hz : z ∈ Subgroup.center G) (b : G) : pcomm z b = 1 := by
  have := Subgroup.mem_center_iff.mp hz b
  simp only [pcomm]
  calc z⁻¹ * b⁻¹ * z * b = z⁻¹ * (b⁻¹ * (z * b)) := by group
    _ = z⁻¹ * (b⁻¹ * (b * z)) := by rw [this]
    _ = 1 := by group

theorem pcomm_central_right {z : G} (hz : z ∈ Subgroup.center G) (b : G) : pcomm b z = 1 := by
  have := Subgroup.mem_center_iff.mp hz b
  simp only [pcomm]
  calc b⁻¹ * z⁻¹ * b * z = b⁻¹ * z⁻¹ * (b * z) := by group
    _ = b⁻¹ * z⁻¹ * (z * b) := by rw [this]
    _ = 1 := by group

section Normal

variable (N : Subgroup G) [N.Normal]

theorem evalL_mem {c : G} (hc : c ∈ N) (l : List (G × Bool)) : evalL l c ∈ N := by
  induction l with
  | nil => simp [N.one_mem]
  | cons t l ih =>
    rw [evalL_cons]
    refine N.mul_mem ?_ ih
    have := pconj_mem_normal N hc t.1
    cases h : t.2 <;> simp [h, this, N.inv_mem]

variable (hc : ⁅N, N⁆ ≤ Subgroup.center G)
include hc

theorem pcomm_central {a b : G} (ha : a ∈ N) (hb : b ∈ N) (g : G) :
    g * pcomm a b = pcomm a b * g :=
  Subgroup.mem_center_iff.mp (hc (pcomm_mem_commutator N ha hb)) g

theorem pconj_pcomm {a b : G} (ha : a ∈ N) (hb : b ∈ N) (g : G) :
    pconj (pcomm a b) g = pcomm a b := by
  have := pcomm_central N hc ha hb g
  simp only [pconj]
  rw [mul_assoc, ← this, inv_mul_cancel_left]

theorem pcomm_mul_left_N {a b c : G} (ha : a ∈ N) (hb : b ∈ N) (hc' : c ∈ N) :
    pcomm (a * b) c = pcomm a c * pcomm b c := by
  rw [pcomm_mul_left, pconj_pcomm N hc ha hc']

theorem pcomm_mul_right_N {a b c : G} (ha : a ∈ N) (hb : b ∈ N) (hc' : c ∈ N) :
    pcomm a (b * c) = pcomm a b * pcomm a c := by
  rw [pcomm_mul_right, pconj_pcomm N hc ha hb, pcomm_central N hc ha hb]

theorem pcomm_inv_left {a c : G} (ha : a ∈ N) (hc' : c ∈ N) :
    pcomm a⁻¹ c = (pcomm a c)⁻¹ := by
  have h := pcomm_mul_left_N N hc (N.inv_mem ha) ha hc'
  rw [inv_mul_cancel, pcomm_one_left] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem pcomm_inv_right {a c : G} (ha : a ∈ N) (hc' : c ∈ N) :
    pcomm a c⁻¹ = (pcomm a c)⁻¹ := by
  have h := pcomm_mul_right_N N hc ha (N.inv_mem hc') hc'
  rw [inv_mul_cancel, pcomm_one_right] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem pcomm_list_prod_left {z : G} (hz : z ∈ N) (l : List G) (hl : ∀ y ∈ l, y ∈ N) :
    pcomm l.prod z = (l.map fun y => pcomm y z).prod := by
  induction l with
  | nil => simp [pcomm_one_left]
  | cons y l ih =>
    have hy : y ∈ N := hl y (by simp)
    have hl' : ∀ y ∈ l, y ∈ N := fun y hy => hl y (by simp [hy])
    rw [List.prod_cons, pcomm_mul_left_N N hc hy (Subgroup.list_prod_mem N hl') hz, ih hl']
    simp

theorem pcomm_list_prod_right {z : G} (hz : z ∈ N) (l : List G) (hl : ∀ y ∈ l, y ∈ N) :
    pcomm z l.prod = (l.map fun y => pcomm z y).prod := by
  induction l with
  | nil => simp [pcomm_one_right]
  | cons y l ih =>
    have hy : y ∈ N := hl y (by simp)
    have hl' : ∀ y ∈ l, y ∈ N := fun y hy => hl y (by simp [hy])
    rw [List.prod_cons, pcomm_mul_right_N N hc hz hy (Subgroup.list_prod_mem N hl'), ih hl']
    simp

/-- The cross terms of two formal expressions. -/
@[expose] def crossQ (l₁ l₂ : List (G × Bool)) : List (ℤ × G × G) :=
  l₁.flatMap fun s => l₂.map fun t => ((if s.2 = t.2 then 1 else -1 : ℤ), s.1, t.1)

theorem pcomm_term_term {c : G} (hc' : c ∈ N) (s t : G × Bool) :
    pcomm (if s.2 then pconj c s.1 else (pconj c s.1)⁻¹)
      (if t.2 then pconj c t.1 else (pconj c t.1)⁻¹) =
      (pcomm (pconj c s.1) (pconj c t.1)) ^ ((if s.2 = t.2 then 1 else -1 : ℤ)) := by
  have hs := pconj_mem_normal N hc' s.1
  have ht := pconj_mem_normal N hc' t.1
  rcases s with ⟨s1, s2⟩
  rcases t with ⟨t1, t2⟩
  cases s2 <;> cases t2 <;>
    simp [pcomm_inv_left N hc hs ht, pcomm_inv_right N hc hs ht,
      pcomm_inv_left N hc hs (N.inv_mem ht), pcomm_inv_right N hc hs (N.inv_mem ht)]

theorem pcomm_evalL_evalL {c : G} (hc' : c ∈ N) (l₁ l₂ : List (G × Bool)) :
    pcomm (evalL l₁ c) (evalL l₂ c) = evalQ (crossQ l₁ l₂) c := by
  induction l₁ with
  | nil => simp [pcomm_one_left, crossQ, evalQ]
  | cons s l₁ ih =>
    have hs := pconj_mem_normal N hc' s.1
    have h1 : evalL (s :: l₁) c = (if s.2 then pconj c s.1 else (pconj c s.1)⁻¹) * evalL l₁ c :=
      evalL_cons _ _ _
    have hts : (if s.2 then pconj c s.1 else (pconj c s.1)⁻¹) ∈ N := by
      cases s.2 <;> simp [hs, N.inv_mem]
    have hcross : crossQ (s :: l₁) l₂ =
        (l₂.map fun t => ((if s.2 = t.2 then 1 else -1 : ℤ), s.1, t.1)) ++ crossQ l₁ l₂ := by
      simp [crossQ]
    rw [h1, pcomm_mul_left_N N hc hts (evalL_mem N hc' l₁) (evalL_mem N hc' l₂), ih, hcross,
      evalQ_append]
    congr 1
    -- pcomm (term s) (evalL l₂ c) = evalQ (l₂.map ...) c
    have : ∀ l₂ : List (G × Bool), pcomm (if s.2 then pconj c s.1 else (pconj c s.1)⁻¹)
        (evalL l₂ c) = evalQ (l₂.map fun t => ((if s.2 = t.2 then 1 else -1 : ℤ), s.1, t.1)) c := by
      intro l₂
      induction l₂ with
      | nil => simp [evalL, pcomm_one_right, evalQ]
      | cons t l₂ ih2 =>
        have ht := pconj_mem_normal N hc' t.1
        have htt : (if t.2 then pconj c t.1 else (pconj c t.1)⁻¹) ∈ N := by
          cases t.2 <;> simp [ht, N.inv_mem]
        rw [evalL_cons, pcomm_mul_right_N N hc hts htt (evalL_mem N hc' l₂), ih2,
          pcomm_term_term N hc hc' s t]
        simp [evalQ]
    exact this l₂

theorem pcomm_eq_left {a z b : G} (ha : a ∈ N) (hb : b ∈ N)
    (hz : z ∈ Subgroup.center G) : pcomm (a * z) b = pcomm a b := by
  rw [pcomm_mul_left, pconj_pcomm N hc ha hb, pcomm_central_left hz, mul_one]

theorem pcomm_eq_right {a z b : G} (ha : a ∈ N) (hb : b ∈ N)
    (hz : z ∈ Subgroup.center G) : pcomm a (b * z) = pcomm a b := by
  rw [pcomm_mul_right, pcomm_central_right hz, one_mul, pconj_pcomm N hc ha hb]

end Normal

end NikolovSegal.KeyThm.Prop71
