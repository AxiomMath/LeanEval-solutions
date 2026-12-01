module

public import LeanEval.FiveTransitive.HeisRad1

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

/-- Root-datum Heisenberg radical data with central root groups (those with `ε i = 0`) (additive coordinates `a : F` for `ofAdd a`). -/
structure HRc (K F I : Type) [Group K] [Field F] [DecidableEq I] where
  par : I → I
  hpar : ∀ i, par (par i) = i
  x : I → Multiplicative F →* K
  z : Multiplicative F →* K
  hz : Function.Injective z
  ε : I → F
  hC : ∀ i, ε i = 0 → par i = i
  hcomm : ∀ i j (a b : F), ⁅x i (Multiplicative.ofAdd a), x j (Multiplicative.ofAdd b)⁆ =
    if j = par i then z (Multiplicative.ofAdd (ε i * a * b)) else 1
  hzc : ∀ i a c, Commute (x i a) (z c)

theorem comm_eq_one_c {K : Type} [Group K] {s t : K} (h : Commute s t) : ⁅s, t⁆ = 1 := by
  rw [commutatorElement_def, h.eq]; group

namespace HRc

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] (D : HRc K F I)

abbrev X (k : I) (a : F) : K := D.x k (Multiplicative.ofAdd a)
abbrev Zc (c : F) : K := D.z (Multiplicative.ofAdd c)

@[expose] def gens : Set K := Set.range D.z ∪ ⋃ i, Set.range (D.x i)
@[expose] def E : Subgroup K := Subgroup.closure D.gens
@[expose] def Z : Subgroup K := D.z.range

theorem Zc_add (a b : F) : D.Zc (a + b) = D.Zc a * D.Zc b := by
  simp [Zc, ofAdd_add]

theorem Zc_zero : D.Zc 0 = 1 := by simp [Zc]

theorem Zc_inj {a b : F} (h : D.Zc a = D.Zc b) : a = b :=
  Multiplicative.ofAdd.injective (D.hz h)

theorem Zc_mem_gens (c : F) : D.Zc c ∈ D.gens := Or.inl ⟨_, rfl⟩

theorem X_mem_gens (k : I) (a : F) : D.X k a ∈ D.gens :=
  Or.inr (Set.mem_iUnion.2 ⟨k, ⟨_, rfl⟩⟩)

theorem Zc_mem_E (c : F) : D.Zc c ∈ D.E := Subgroup.subset_closure (D.Zc_mem_gens c)
theorem X_mem_E (k : I) (a : F) : D.X k a ∈ D.E := Subgroup.subset_closure (D.X_mem_gens k a)
theorem Zc_mem_Z (c : F) : D.Zc c ∈ D.Z := ⟨_, rfl⟩

theorem Z_le_E : D.Z ≤ D.E := by
  rintro _ ⟨c, rfl⟩
  exact D.Zc_mem_E (Multiplicative.toAdd c)

theorem mem_Z_iff {g : K} : g ∈ D.Z ↔ ∃ c : F, g = D.Zc c := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨Multiplicative.toAdd c, rfl⟩
  · rintro ⟨c, rfl⟩; exact D.Zc_mem_Z c

theorem comm_ZcZc (c d : F) : Commute (D.Zc c) (D.Zc d) := by
  show D.Zc c * D.Zc d = D.Zc d * D.Zc c
  rw [← D.Zc_add, ← D.Zc_add, add_comm]

theorem comm_gens_Zc {s : K} (hs : s ∈ D.gens) (c : F) : Commute s (D.Zc c) := by
  rcases hs with ⟨d, rfl⟩ | hs
  · exact D.comm_ZcZc (Multiplicative.toAdd d) c
  · obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.1 hs |>.imp fun i h => h
    exact D.hzc i a _

theorem central : ∀ e ∈ D.E, ∀ c ∈ D.Z, Commute e c := by
  rintro e he c hc
  obtain ⟨c, rfl⟩ := D.mem_Z_iff.1 hc
  refine Subgroup.closure_induction (p := fun e _ => Commute e (D.Zc c)) ?_ ?_ ?_ ?_ he
  · intro s hs; exact D.comm_gens_Zc hs c
  · exact Commute.one_left _
  · intro a b _ _ ha hb; exact ha.mul_left hb
  · intro a _ ha; exact ha.inv_left

theorem gens_comm : ∀ s ∈ D.gens, ∀ t ∈ D.gens, ⁅s, t⁆ ∈ D.Z := by
  intro s hs t ht
  by_cases ht' : t ∈ Set.range D.z
  · obtain ⟨d, rfl⟩ := ht'
    change ⁅s, D.Zc (Multiplicative.toAdd d)⁆ ∈ D.Z
    rw [comm_eq_one_c (D.comm_gens_Zc hs _)]; exact D.Z.one_mem
  by_cases hs' : s ∈ Set.range D.z
  · obtain ⟨d, rfl⟩ := hs'
    change ⁅D.Zc (Multiplicative.toAdd d), t⁆ ∈ D.Z
    rw [comm_eq_one_c (D.comm_gens_Zc ht _).symm]; exact D.Z.one_mem
  have hs := hs.resolve_left hs'
  have ht := ht.resolve_left ht'
  obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.1 hs |>.imp fun i h => h
  obtain ⟨j, b, rfl⟩ := Set.mem_iUnion.1 ht |>.imp fun i h => h
  have := D.hcomm i j (Multiplicative.toAdd a) (Multiplicative.toAdd b)
  simp only [ofAdd_toAdd] at this
  rw [this]
  split_ifs
  · exact D.Zc_mem_Z _
  · exact D.Z.one_mem

theorem hEZ : ∀ a ∈ D.E, ∀ b ∈ D.E, ⁅a, b⁆ ∈ D.Z :=
  hr_comm_mem (E := D.E) (Z := D.Z) (S := D.gens) rfl D.central D.gens_comm

theorem comm_mul_left {a a' b : K} (ha : a ∈ D.E) (ha' : a' ∈ D.E) (hb : b ∈ D.E) :
    ⁅a * a', b⁆ = ⁅a, b⁆ * ⁅a', b⁆ :=
  hr_comm_mul_left D.Z_le_E D.central D.hEZ ha ha' hb

theorem comm_mul_right {a b b' : K} (ha : a ∈ D.E) (hb : b ∈ D.E) (hb' : b' ∈ D.E) :
    ⁅a, b * b'⁆ = ⁅a, b⁆ * ⁅a, b'⁆ :=
  hr_comm_mul_right D.Z_le_E D.central D.hEZ ha hb hb'

theorem comm_inv_left {a b : K} (ha : a ∈ D.E) (hb : b ∈ D.E) : ⁅a⁻¹, b⁆ = (⁅a, b⁆)⁻¹ :=
  hr_comm_inv_left D.Z_le_E D.central D.hEZ ha hb

theorem comm_inv_right {a b : K} (ha : a ∈ D.E) (hb : b ∈ D.E) : ⁅a, b⁻¹⁆ = (⁅a, b⁆)⁻¹ :=
  hr_comm_inv_right D.Z_le_E D.central D.hEZ ha hb

/-- the coordinate `f g k` of `g` : `⁅g, X k 1⁆ = Zc (f g k)`. -/
noncomputable def f (g : K) (k : I) : F :=
  Multiplicative.toAdd (Function.invFun D.z ⁅g, D.X k 1⁆)

theorem f_spec {g : K} (hg : g ∈ D.E) (k : I) : ⁅g, D.X k 1⁆ = D.Zc (D.f g k) := by
  obtain ⟨c, hc⟩ := D.hEZ g hg (D.X k 1) (D.X_mem_E k 1)
  have : Function.invFun D.z ⁅g, D.X k 1⁆ = c := by
    rw [← hc]; exact Function.leftInverse_invFun D.hz c
  simp only [f, this, Zc, ofAdd_toAdd]
  exact hc.symm

theorem f_mul {a a' : K} (ha : a ∈ D.E) (ha' : a' ∈ D.E) (k : I) :
    D.f (a * a') k = D.f a k + D.f a' k := by
  apply D.Zc_inj
  rw [← D.f_spec (D.E.mul_mem ha ha'), D.comm_mul_left ha ha' (D.X_mem_E k 1), D.f_spec ha,
    D.f_spec ha', D.Zc_add]

theorem f_one (k : I) : D.f 1 k = 0 := by
  apply D.Zc_inj
  rw [← D.f_spec D.E.one_mem, D.Zc_zero]; simp

theorem f_inv {a : K} (ha : a ∈ D.E) (k : I) : D.f a⁻¹ k = - D.f a k := by
  have := D.f_mul (D.E.inv_mem ha) ha k
  rw [inv_mul_cancel, D.f_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem f_Zc (c : F) (k : I) : D.f (D.Zc c) k = 0 := by
  apply D.Zc_inj
  rw [← D.f_spec (D.Zc_mem_E c), comm_eq_one_c (D.comm_gens_Zc (D.X_mem_gens k 1) c).symm,
    D.Zc_zero]

theorem f_X (j : I) (a : F) (m : I) :
    D.f (D.X j a) m = if m = D.par j then D.ε j * a else 0 := by
  have h := D.f_spec (D.X_mem_E j a) m
  have h2 := D.hcomm j m a 1
  change ⁅D.X j a, D.X m 1⁆ = _ at h2
  rw [h2] at h
  split_ifs at h ⊢ with hm
  · have := D.Zc_inj h.symm; rw [this]; ring
  · apply D.Zc_inj; rw [← h, D.Zc_zero]

theorem lin {e : K} (he : e ∈ D.E) (k : I) (b : F) : ⁅e, D.X k b⁆ = D.Zc (b * D.f e k) := by
  refine Subgroup.closure_induction (p := fun e _ => ⁅e, D.X k b⁆ = D.Zc (b * D.f e k)) ?_ ?_ ?_ ?_ he
  · intro s hs
    rcases hs with ⟨d, rfl⟩ | hs
    · have := D.f_Zc (Multiplicative.toAdd d) k
      change ⁅D.Zc (Multiplicative.toAdd d), D.X k b⁆ = D.Zc (b * D.f (D.Zc (Multiplicative.toAdd d)) k)
      rw [this, mul_zero, D.Zc_zero]
      exact comm_eq_one_c (D.comm_gens_Zc (D.X_mem_gens k b) _).symm
    · obtain ⟨j, a, rfl⟩ := Set.mem_iUnion.1 hs |>.imp fun i h => h
      change ⁅D.X j (Multiplicative.toAdd a), D.X k b⁆ = D.Zc (b * D.f (D.X j (Multiplicative.toAdd a)) k)
      rw [D.f_X, D.hcomm]
      split_ifs
      · congr 1; ring_nf
      · simp [D.Zc_zero]
  · simp [D.f_one, D.Zc_zero]
  · intro a a' ha ha' iha iha'
    rw [D.comm_mul_left ha ha' (D.X_mem_E k b), iha, iha', D.f_mul ha ha', mul_add, D.Zc_add]
  · intro a ha iha
    rw [D.comm_inv_left ha (D.X_mem_E k b), iha, D.f_inv ha, mul_neg, eq_comm,
      eq_inv_iff_mul_eq_one, ← D.Zc_add, neg_add_cancel, D.Zc_zero]

end HRc

end CFSG.Applications.LeanEval.FiveTransitive
