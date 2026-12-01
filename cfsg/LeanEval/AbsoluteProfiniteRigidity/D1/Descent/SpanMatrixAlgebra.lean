module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.GroupTheory.Solvable

/-!
# D1 node FNL, F2: a not virtually solvable subgroup of `PSL2 L` spans `M₂(L)`

If the `L`-span of `S ≤ SL(2, L)` is a proper subalgebra of `M₂(L)`, then over `L̄` it is
reducible (Burnside / dimension count), so `S` is triangularisable, hence solvable, hence
`proj S` is solvable, contradicting `NotVirtuallySolvable` (take the finite-index subgroup `⊤`).
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace AbsoluteProfiniteRigidity.Submission.D1

namespace F2
variable {L : Type} [Field L]

/-- The trace form `(x, y) ↦ tr (x y)` on `M₂(L)`. -/
noncomputable def trForm (L : Type) [Field L] : LinearMap.BilinForm L (Matrix (Fin 2) (Fin 2) L) :=
  (LinearMap.mul L (Matrix (Fin 2) (Fin 2) L)).compr₂ (Matrix.traceLinearMap (Fin 2) L L)

/-- Evaluation formula for the trace form `trForm L`: `(x, y) ↦ tr (x * y)`. -/
theorem trForm_apply (x y : Matrix (Fin 2) (Fin 2) L) : trForm L x y = (x * y).trace := rfl

/-- The trace form on `M₂(L)` is nondegenerate. -/
theorem trForm_nondeg : (trForm L).Nondegenerate := by
  have key : ∀ x : Matrix (Fin 2) (Fin 2) L, (∀ y, (x * y).trace = 0) → x = 0 := by
    intro x hx
    ext i j
    have := hx (Matrix.single j i 1)
    fin_cases i <;> fin_cases j <;> simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
  refine ⟨fun x hx => key x (fun y => hx y), fun x hx => key x (fun y => ?_)⟩
  have := hx y
  rw [trForm_apply] at this
  rw [Matrix.trace_mul_comm]; exact this


/-- A proper subspace `W` of `M₂(L)` has a nonzero trace-orthogonal vector `u`. -/
theorem exists_orth (W : Submodule L (Matrix (Fin 2) (Fin 2) L)) (hW : W ≠ ⊤) :
    ∃ u : Matrix (Fin 2) (Fin 2) L, u ≠ 0 ∧ ∀ x ∈ W, (x * u).trace = 0 := by
  have h1 := Submodule.finrank_lt hW
  have h2 := LinearMap.BilinForm.finrank_orthogonal (trForm_nondeg (L := L)) W
  have h3 : Module.finrank L (Matrix (Fin 2) (Fin 2) L) = 4 := by
    simp [Module.finrank_matrix]
  by_contra hcon
  push Not at hcon
  have : (trForm L).orthogonal W = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hu
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := hcon u (fun h => hne (by simp [h]))
    exact hx0 (hu x hx)
  rw [this, finrank_bot] at h2
  omega


/-- A nonzero singular `2 × 2` matrix has rank one: `u i j = a i * b j` for nonzero vectors `a, b`. -/
theorem exists_rank_one (u : Matrix (Fin 2) (Fin 2) L) (hu0 : u ≠ 0) (hdet : u.det = 0) :
    ∃ a b : Fin 2 → L, a ≠ 0 ∧ b ≠ 0 ∧ ∀ i j, u i j = a i * b j := by
  rw [Matrix.det_fin_two] at hdet
  have hd : u 0 0 * u 1 1 = u 0 1 * u 1 0 := by linear_combination hdet
  by_cases hp : u 0 0 = 0
  · by_cases hr : u 1 0 = 0
    · -- first column zero
      have hq : (u 0 1 ≠ 0 ∨ u 1 1 ≠ 0) := by
        by_contra hc
        push Not at hc
        apply hu0
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hp, hr, hc.1, hc.2]
      refine ⟨![u 0 1, u 1 1], ![0, 1], ?_, ?_, ?_⟩
      · intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp at h0 h1
        rcases hq with hq | hq <;> contradiction
      · intro h
        have h1 := congrFun h 1
        simp at h1
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [hp, hr]
    · refine ⟨![u 0 0, u 1 0], ![1, u 1 1 / u 1 0], ?_, ?_, ?_⟩
      · intro h
        have h1 := congrFun h 1
        simp at h1
        exact hr h1
      · intro h
        have h1 := congrFun h 0
        simp at h1
      · have hq : u 0 1 = 0 := by
          rw [hp, zero_mul] at hd
          rcases mul_eq_zero.mp hd.symm with h | h
          · exact h
          · exact absurd h hr
        intro i j
        fin_cases i <;> fin_cases j <;> simp [hp, hq] <;> field_simp
  · refine ⟨![u 0 0, u 1 0], ![1, u 0 1 / u 0 0], ?_, ?_, ?_⟩
    · intro h
      have h1 := congrFun h 0
      simp at h1
      exact hp h1
    · intro h
      have h1 := congrFun h 0
      simp at h1
    · intro i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linear_combination hd

/-- If `W ∋ 1` is trace-orthogonal to a nonzero singular `u`, then all elements of `W` share a common eigenvector. -/
theorem exists_eigen (W : Submodule L (Matrix (Fin 2) (Fin 2) L)) (h1 : (1 : Matrix (Fin 2) (Fin 2) L) ∈ W)
    (u : Matrix (Fin 2) (Fin 2) L) (hu0 : u ≠ 0) (hdet : u.det = 0)
    (hW : ∀ x ∈ W, (x * u).trace = 0) :
    ∃ a : Fin 2 → L, a ≠ 0 ∧ ∀ x ∈ W, ∃ c : L, x.mulVec a = c • a := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rank_one u hu0 hdet
  have key : ∀ x ∈ W, b 0 * (x.mulVec a) 0 + b 1 * (x.mulVec a) 1 = 0 := by
    intro x hx
    have := hW x hx
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, hab] at this
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination this
  refine ⟨a, ha, fun x hx => ?_⟩
  have hk := key x hx
  have hk1 := key 1 h1
  simp only [Matrix.one_mulVec] at hk1
  set v := x.mulVec a with hv
  have cross : v 0 * a 1 - v 1 * a 0 = 0 := by
    have hb' : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hb
      ext i; fin_cases i <;> simp [hc.1, hc.2]
    rcases hb' with h | h
    · apply (mul_right_inj' h).mp
      linear_combination (a 1) * hk - (v 1) * hk1
    · apply (mul_right_inj' h).mp
      linear_combination -(a 0) * hk + (v 0) * hk1
  have ha' : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply ha
    ext i; fin_cases i <;> simp [hc.1, hc.2]
  rcases ha' with h | h
  · refine ⟨v 0 / a 0, ?_⟩
    ext i; fin_cases i
    · simp; field_simp
    · simp; field_simp; linear_combination -cross
  · refine ⟨v 1 / a 1, ?_⟩
    ext i; fin_cases i
    · simp; field_simp; linear_combination cross
    · simp; field_simp


/-- Two determinant-one matrices fixing a nonzero vector commute. -/
theorem comm_of_fix (a : Fin 2 → L) (ha : a ≠ 0) (s t : Matrix (Fin 2) (Fin 2) L)
    (hs : s.det = 1) (ht : t.det = 1) (hsa : s.mulVec a = a) (hta : t.mulVec a = a) :
    s * t = t * s := by
  have ha' : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply ha
    ext i; fin_cases i <;> simp [hc.1, hc.2]
  rw [Matrix.det_fin_two] at hs ht
  have hs0 := congrFun hsa 0
  have hs1 := congrFun hsa 1
  have ht0 := congrFun hta 0
  have ht1 := congrFun hta 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hs0 hs1 ht0 ht1
  rcases ha' with h | h
  · have param : ∀ m : Matrix (Fin 2) (Fin 2) L, m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 →
        m 0 0 * a 0 + m 0 1 * a 1 = a 0 → m 1 0 * a 0 + m 1 1 * a 1 = a 1 →
        m 0 0 = 1 - m 0 1 * (a 1 / a 0) ∧ m 1 1 = 1 + m 0 1 * (a 1 / a 0) ∧
          m 1 0 = -(m 0 1) * (a 1 / a 0) ^ 2 := by
      intro m hd h0 h1
      have e1 : m 0 0 = 1 - m 0 1 * (a 1 / a 0) := by
        field_simp; linear_combination h0
      have e3 : m 1 1 = 1 + m 0 1 * (a 1 / a 0) := by
        have : m 1 1 = m 1 1 * (m 0 0 * m 1 1 - m 0 1 * m 1 0) := by rw [hd, mul_one]
        have e2 : m 1 0 = (a 1 / a 0) * (1 - m 1 1) := by
          field_simp; linear_combination h1
        rw [e1, e2] at hd
        linear_combination hd
      refine ⟨e1, e3, ?_⟩
      have e2 : m 1 0 = (a 1 / a 0) * (1 - m 1 1) := by
        field_simp; linear_combination h1
      rw [e2, e3]; ring
    obtain ⟨p1, p2, p3⟩ := param s hs hs0 hs1
    obtain ⟨q1, q2, q3⟩ := param t ht ht0 ht1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, p1, p2, p3, q1, q2, q3] <;> ring
  · have param : ∀ m : Matrix (Fin 2) (Fin 2) L, m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 →
        m 0 0 * a 0 + m 0 1 * a 1 = a 0 → m 1 0 * a 0 + m 1 1 * a 1 = a 1 →
        m 1 1 = 1 - m 1 0 * (a 0 / a 1) ∧ m 0 0 = 1 + m 1 0 * (a 0 / a 1) ∧
          m 0 1 = -(m 1 0) * (a 0 / a 1) ^ 2 := by
      intro m hd h0 h1
      have e1 : m 1 1 = 1 - m 1 0 * (a 0 / a 1) := by
        field_simp; linear_combination h1
      have e2 : m 0 1 = (a 0 / a 1) * (1 - m 0 0) := by
        field_simp; linear_combination h0
      have e3 : m 0 0 = 1 + m 1 0 * (a 0 / a 1) := by
        rw [e1, e2] at hd
        linear_combination hd
      refine ⟨e1, e3, ?_⟩
      rw [e2, e3]; ring
    obtain ⟨p1, p2, p3⟩ := param s hs hs0 hs1
    obtain ⟨q1, q2, q3⟩ := param t ht ht0 ht1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, p1, p2, p3, q1, q2, q3] <;> ring


/-- A subgroup of `SL2 L` with a common eigenvector is solvable. -/
theorem solvable_of_eigen (S : Subgroup (SL2 L)) (a : Fin 2 → L) (ha : a ≠ 0)
    (h : ∀ s ∈ S, ∃ c : L, (s : Matrix (Fin 2) (Fin 2) L).mulVec a = c • a) :
    IsSolvable S := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, a i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ha (funext hc)
  let χf : S → L := fun s => ((s : Matrix (Fin 2) (Fin 2) L).mulVec a) i0 / a i0
  have hχ : ∀ s : S, (s : Matrix (Fin 2) (Fin 2) L).mulVec a = χf s • a := by
    intro s
    obtain ⟨c, hc⟩ := h s s.2
    have : χf s = c := by
      show ((s : Matrix (Fin 2) (Fin 2) L).mulVec a) i0 / a i0 = c
      rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hi0, mul_one]
    rw [this]; exact hc
  have hval : ∀ (s : S) (c : L), (s : Matrix (Fin 2) (Fin 2) L).mulVec a = c • a → χf s = c := by
    intro s c hc
    show ((s : Matrix (Fin 2) (Fin 2) L).mulVec a) i0 / a i0 = c
    rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hi0, mul_one]
  let χ : S →* L :=
    { toFun := χf
      map_one' := by
        apply hval
        simp
      map_mul' := by
        intro s t
        apply hval
        have ht := hχ t
        have hs := hχ s
        change ((s : SL2 L) * (t : SL2 L) : SL2 L).1.mulVec a = _
        rw [SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_smul, hs,
          smul_smul, mul_comm] }
  have hkerc : ∀ s t : S, χ s = 1 → χ t = 1 → s * t = t * s := by
    intro s t hs ht
    have hs' : (s : Matrix (Fin 2) (Fin 2) L).mulVec a = a := by
      rw [hχ s]; exact (show χf s = 1 from hs) ▸ one_smul _ _
    have ht' : (t : Matrix (Fin 2) (Fin 2) L).mulVec a = a := by
      rw [hχ t]; exact (show χf t = 1 from ht) ▸ one_smul _ _
    apply Subtype.ext
    apply Subtype.ext
    exact comm_of_fix a ha _ _ s.1.det_coe t.1.det_coe hs' ht'
  haveI : Group.IsSolvable (χ.toHomUnits.ker) := by
    apply isSolvable_of_comm
    intro x y
    apply Subtype.ext
    apply hkerc
    · have := x.2
      rw [MonoidHom.mem_ker] at this
      have := congrArg Units.val this
      simpa using this
    · have := y.2
      rw [MonoidHom.mem_ker] at this
      have := congrArg Units.val this
      simpa using this
  haveI : Group.IsSolvable Lˣ := inferInstance
  exact solvable_of_ker_le_range (χ.toHomUnits.ker.subtype) χ.toHomUnits (by simp)


/-- A subspace of `M₂(L)` containing `1` of dimension at most `2` is commutative. -/
theorem comm_of_finrank_le_two (W : Submodule L (Matrix (Fin 2) (Fin 2) L))
    (h1 : (1 : Matrix (Fin 2) (Fin 2) L) ∈ W) (hd : Module.finrank L W ≤ 2)
    (x y : Matrix (Fin 2) (Fin 2) L) (hx : x ∈ W) (hy : y ∈ W) : x * y = y * x := by
  let v : Fin 3 → W := ![⟨1, h1⟩, ⟨x, hx⟩, ⟨y, hy⟩]
  have hli : ¬ LinearIndependent L v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨g, hg, i, hi⟩ := hli
  have hg' : g 0 • (1 : Matrix (Fin 2) (Fin 2) L) + g 1 • x + g 2 • y = 0 := by
    have := congrArg Subtype.val hg
    simpa [Fin.sum_univ_three, v] using this
  by_cases h2 : g 2 = 0
  · by_cases h1' : g 1 = 0
    · exfalso
      have h0 : g 0 = 0 ∨ True := Or.inr trivial
      have : g 0 • (1 : Matrix (Fin 2) (Fin 2) L) = 0 := by simpa [h2, h1'] using hg'
      have h0' : g 0 = 0 := by
        have := congrFun (congrFun this 0) 0
        simpa using this
      fin_cases i <;> simp_all
    · have e : g 1 • x = -(g 0 • (1 : Matrix (Fin 2) (Fin 2) L)) := by
        rw [h2, zero_smul, add_zero] at hg'
        exact eq_neg_of_add_eq_zero_right hg'
      have : g 1 • (x * y) = g 1 • (y * x) := by
        rw [← smul_mul_assoc, e, ← mul_smul_comm, e]
        simp
      exact smul_right_injective _ h1' this
  · have e : g 2 • y = -(g 0 • (1 : Matrix (Fin 2) (Fin 2) L) + g 1 • x) := by
      exact eq_neg_of_add_eq_zero_right hg'
    have : g 2 • (x * y) = g 2 • (y * x) := by
      rw [← mul_smul_comm, e, ← smul_mul_assoc, e]
      simp [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    exact smul_right_injective _ h2 this


/-- If the `L`-span of `S ≤ SL2 L` is not all of `M₂(L)`, then `S` is solvable. -/
theorem solvable_of_span_ne_top (S : Subgroup (SL2 L))
    (hne : Submodule.span L ((fun M : SL2 L => (M : Matrix (Fin 2) (Fin 2) L)) '' (S : Set (SL2 L))) ≠ ⊤) :
    IsSolvable S := by
  set W := Submodule.span L ((fun M : SL2 L => (M : Matrix (Fin 2) (Fin 2) L)) '' (S : Set (SL2 L))) with hW
  have hmemS : ∀ s ∈ S, (s : Matrix (Fin 2) (Fin 2) L) ∈ W := fun s hs =>
    Submodule.subset_span ⟨s, hs, rfl⟩
  have h1 : (1 : Matrix (Fin 2) (Fin 2) L) ∈ W := by
    have := hmemS 1 S.one_mem
    simpa using this
  have hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨t, ht, rfl⟩ := hy
        have := hmemS (s * t) (S.mul_mem hs ht)
        simpa using this
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact W.add_mem hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact W.smul_mem c hy
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact W.add_mem hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact W.smul_mem c hx
  obtain ⟨u, hu0, hu⟩ := exists_orth W hne
  by_cases hdet : u.det = 0
  · obtain ⟨a, ha, hae⟩ := exists_eigen W h1 u hu0 hdet hu
    exact solvable_of_eigen S a ha (fun s hs => hae _ (hmemS s hs))
  · have hunit : IsUnit u.det := isUnit_iff_ne_zero.mpr hdet
    have hinj : Function.Injective (((LinearMap.mulRight L u).domRestrict W).codRestrict
        ((trForm L).orthogonal W) (fun x => by
          rw [LinearMap.BilinForm.mem_orthogonal_iff]
          intro y hy
          show ((y : Matrix (Fin 2) (Fin 2) L) * ((x : Matrix (Fin 2) (Fin 2) L) * u)).trace = 0
          rw [← mul_assoc]
          exact hu _ (hmul _ hy _ x.2))) := by
      intro x y hxy
      have := congrArg Subtype.val hxy
      simp only [LinearMap.codRestrict_apply, LinearMap.domRestrict_apply, LinearMap.mulRight_apply] at this
      apply Subtype.ext
      have h2 : (x : Matrix (Fin 2) (Fin 2) L) * u * u⁻¹ = (y : Matrix (Fin 2) (Fin 2) L) * u * u⁻¹ := by
        rw [this]
      rwa [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hunit, mul_one, mul_one] at h2
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have h2 := LinearMap.BilinForm.finrank_orthogonal (trForm_nondeg (L := L)) W
    have h3 : Module.finrank L (Matrix (Fin 2) (Fin 2) L) = 4 := by
      simp [Module.finrank_matrix]
    have hd : Module.finrank L W ≤ 2 := by omega
    apply isSolvable_of_comm
    intro s t
    apply Subtype.ext
    apply Subtype.ext
    exact comm_of_finrank_le_two W h1 hd _ _ (hmemS s s.2) (hmemS t t.2)

end F2

/-- If `proj S` is not virtually solvable then the `L`-span of `S` is all of `M₂(L)`. -/
theorem span_eq_top_of_nvs {L : Type} [Field L] (S : Subgroup (SL2 L))
    (h : NotVirtuallySolvable (S.map (PSL2.proj : SL2 L →* PSL2 L))) :
    Submodule.span L ((fun M : SL2 L => (M : Matrix (Fin 2) (Fin 2) L)) '' (S : Set (SL2 L))) = ⊤ := by
  by_contra hne
  have hS := F2.solvable_of_span_ne_top S hne
  haveI : Group.IsSolvable S := hS
  haveI : Group.IsSolvable (S.map (PSL2.proj : SL2 L →* PSL2 L)) :=
    solvable_of_surjective (f := (PSL2.proj : SL2 L →* PSL2 L).subgroupMap S)
      (MonoidHom.subgroupMap_surjective _ S)
  haveI : Group.IsSolvable (⊤ : Subgroup (S.map (PSL2.proj : SL2 L →* PSL2 L))) :=
    solvable_of_solvable_injective (f := (⊤ : Subgroup (S.map (PSL2.proj : SL2 L →* PSL2 L))).subtype)
      Subtype.val_injective
  exact h ⊤ inferInstance (by assumption)

end AbsoluteProfiniteRigidity.Submission.D1
