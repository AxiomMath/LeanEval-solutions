module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen.Skeleton

public section

namespace NikolovSegal.TwoGen.LieCommon
open Matrix Equiv Matrix.SpecialLinearGroup
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- permutation matrix with `P e_l = e_{σ l}`. -/
@[expose] def pm (K : Type*) [Field K] (σ : Perm ι) : Matrix ι ι K :=
  Matrix.of fun k l => if k = σ l then 1 else 0

lemma pm_eq (σ : Perm ι) : pm K σ = Equiv.Perm.permMatrix K σ⁻¹ := by
  ext k l
  simp [pm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.Perm.inv_def, eq_comm,
    Equiv.eq_symm_apply]

lemma pm_det (σ : Perm ι) : (pm K σ).det = (Perm.sign σ : ℤ) := by
  rw [pm_eq, Matrix.det_permutation]; simp

lemma pm_mul_single (σ : Perm ι) (i j : ι) (a : K) :
    pm K σ * Matrix.single i j a = Matrix.single (σ i) j a := by
  ext x y
  simp only [pm, Matrix.mul_apply, Matrix.single_apply, Matrix.of_apply]
  by_cases hy : j = y
  · simp [hy, eq_comm]
  · simp [hy]

lemma single_mul_pm (σ : Perm ι) (i j : ι) (a : K) :
    Matrix.single i j a * pm K σ = Matrix.single i (σ⁻¹ j) a := by
  ext x y
  simp [pm, Matrix.mul_apply, Matrix.single_apply, Equiv.symm_apply_eq, Perm.inv_def]

lemma pm_mul_diagonal (σ : Perm ι) (d : ι → K) :
    pm K σ * Matrix.diagonal d = Matrix.diagonal (fun k => d (σ⁻¹ k)) * pm K σ := by
  ext x y
  simp [pm, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases h : x = σ y
  · subst h; simp
  · simp [h]

lemma diagonal_mul_single' (d : ι → K) (i j : ι) (a : K) :
    Matrix.diagonal d * Matrix.single i j a = Matrix.single i j (d i * a) := by
  ext x y
  simp [Matrix.diagonal_mul, Matrix.single_apply]
  by_cases h : i = x
  · subst h; simp
  · simp [h]

lemma single_mul_diagonal' (d : ι → K) (i j : ι) (a : K) :
    Matrix.single i j a * Matrix.diagonal d = Matrix.single i j (a * d j) := by
  ext x y
  simp [Matrix.mul_diagonal, Matrix.single_apply]
  by_cases h : j = y
  · subst h; simp
  · simp [h]

/-- sign vector -/
@[expose] def sv (i0 : ι) (σ : Perm ι) : ι → K := fun k => if k = i0 then ((Perm.sign σ : ℤ) : K) else 1

lemma sv_sq (i0 : ι) (σ : Perm ι) (k : ι) : sv i0 σ k * sv i0 σ k = (1 : K) := by
  unfold sv
  split_ifs
  · rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  · simp

/-- signed permutation matrix in SL -/
@[expose] def Msl (i0 : ι) (σ : Perm ι) : SpecialLinearGroup ι K :=
  ⟨pm K σ * Matrix.diagonal (sv i0 σ), by
    rw [Matrix.det_mul, pm_det, Matrix.det_diagonal]
    have : ∏ k, (sv i0 σ k : K) = ((Perm.sign σ : ℤ) : K) := by
      unfold sv
      simp [Finset.prod_ite_eq']
    rw [this]
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]⟩

/-- `g` acts as `σ` on the root and torus elements. -/
@[expose] def Acts (g : SpecialLinearGroup ι K) (σ : Perm ι) : Prop :=
  (∀ (i j : ι) (h : i ≠ j), ∃ ε : K, ε * ε = 1 ∧ ∀ a : K,
    g * SpecialLinearGroup.transvection h a =
      SpecialLinearGroup.transvection (σ.injective.ne h) (ε * a) * g) ∧
  (∀ (i j : ι) (h : i ≠ j) (c : K) (hc : c ≠ 0),
    g * SpecialLinearGroup.diag2n h c hc = SpecialLinearGroup.diag2n (σ.injective.ne h) c hc * g)

lemma Msl_acts (i0 : ι) (σ : Perm ι) : Acts (Msl (K := K) i0 σ) σ := by
  refine ⟨fun i j h => ⟨sv i0 σ i * sv i0 σ j, ?_, fun a => ?_⟩, fun i j h c hc => ?_⟩
  · have a1 := sv_sq (K := K) i0 σ i
    have a2 := sv_sq (K := K) i0 σ j
    linear_combination (sv i0 σ j * sv i0 σ j) * a1 + a2
  · apply Subtype.ext
    show (pm K σ * Matrix.diagonal (sv i0 σ)) * (1 + Matrix.single i j a) =
      (1 + Matrix.single (σ i) (σ j) (sv i0 σ i * sv i0 σ j * a)) *
        (pm K σ * Matrix.diagonal (sv i0 σ))
    have key1 : pm K σ * Matrix.diagonal (sv i0 σ) * Matrix.single i j a =
        Matrix.single (σ i) j (sv i0 σ i * a) := by
      rw [Matrix.mul_assoc, diagonal_mul_single', pm_mul_single]
    have key2 : Matrix.single (σ i) (σ j) (sv i0 σ i * sv i0 σ j * a) *
        (pm K σ * Matrix.diagonal (sv i0 σ)) =
        Matrix.single (σ i) j (sv i0 σ i * sv i0 σ j * a * sv i0 σ j) := by
      rw [← Matrix.mul_assoc, single_mul_pm, single_mul_diagonal']
      simp
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, key1, key2]
    have a2 := sv_sq (K := K) i0 σ j
    have e : sv i0 σ i * a = sv i0 σ i * sv i0 σ j * a * sv i0 σ j := by
      linear_combination (-(sv i0 σ i * a)) * a2
    rw [e]
  · apply Subtype.ext
    show (pm K σ * Matrix.diagonal (sv i0 σ)) *
        Matrix.diagonal (fun k => if k = i then c else if k = j then c⁻¹ else 1) =
      Matrix.diagonal (fun k => if k = σ i then c else if k = σ j then c⁻¹ else 1) *
        (pm K σ * Matrix.diagonal (sv i0 σ))
    have hc' : Matrix.diagonal (sv i0 σ) *
        Matrix.diagonal (fun k => if k = i then c else if k = j then c⁻¹ else 1) =
        Matrix.diagonal (fun k => if k = i then c else if k = j then c⁻¹ else 1) *
          Matrix.diagonal (sv i0 σ) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext k; ring
    rw [Matrix.mul_assoc, hc', ← Matrix.mul_assoc, pm_mul_diagonal, Matrix.mul_assoc]
    congr 2
    ext k
    simp [Equiv.Perm.inv_def, Equiv.symm_apply_eq]

lemma Acts.one : Acts (1 : SpecialLinearGroup ι K) (1 : Perm ι) := by
  refine ⟨fun i j h => ⟨1, by simp, fun a => ?_⟩, fun i j h c hc => ?_⟩
  · simp
  · simp

lemma Acts.mul {g₁ g₂ : SpecialLinearGroup ι K} {σ₁ σ₂ : Perm ι} (h₁ : Acts g₁ σ₁)
    (h₂ : Acts g₂ σ₂) : Acts (g₁ * g₂) (σ₁ * σ₂) := by
  refine ⟨fun i j h => ?_, fun i j h c hc => ?_⟩
  · obtain ⟨ε₂, he₂, k₂⟩ := h₂.1 i j h
    obtain ⟨ε₁, he₁, k₁⟩ := h₁.1 (σ₂ i) (σ₂ j) (σ₂.injective.ne h)
    refine ⟨ε₁ * ε₂, ?_, fun a => ?_⟩
    · calc ε₁ * ε₂ * (ε₁ * ε₂) = (ε₁ * ε₁) * (ε₂ * ε₂) := by ring
        _ = 1 := by rw [he₁, he₂, one_mul]
    · rw [mul_assoc, k₂ a, ← mul_assoc, k₁ (ε₂ * a), mul_assoc, ← mul_assoc ε₁]
      rfl
  · have := h₂.2 i j h c hc
    have := h₁.2 (σ₂ i) (σ₂ j) (σ₂.injective.ne h) c hc
    rw [mul_assoc, h₂.2 i j h c hc, ← mul_assoc, h₁.2 (σ₂ i) (σ₂ j) (σ₂.injective.ne h) c hc,
      mul_assoc]
    rfl

lemma Acts.pow {g : SpecialLinearGroup ι K} {σ : Perm ι} (h : Acts g σ) (n : ℕ) :
    Acts (g ^ n) (σ ^ n) := by
  induction n with
  | zero => simpa using Acts.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma exists_perm_apply {i0 j0 : ι} (h0 : i0 ≠ j0) {i j : ι} (h : i ≠ j) :
    ∃ σ : Perm ι, σ i0 = i ∧ σ j0 = j := by
  have h1 : swap i0 i j0 ≠ i := by
    intro e
    have := (swap i0 i).injective (e.trans (swap_apply_left i0 i).symm)
    exact h0 this.symm
  have h2 : (swap (swap i0 i j0) j) i = i := by
    rw [swap_apply_of_ne_of_ne h1.symm h]
  exact ⟨swap (swap i0 i j0) j * swap i0 i, by simp [Perm.mul_apply, h2], by simp [Perm.mul_apply]⟩

/-- If `H ≤ SL` contains a conjugator acting by every permutation, then `x_{i0 j0}`-conjugates
lie in `H`. -/
lemma mem_of_acts {H : Subgroup (SpecialLinearGroup ι K)} {g : SpecialLinearGroup ι K}
    (hg : g ∈ H) {σ : Perm ι} (hσ : Acts g σ) {i0 j0 : ι} (h0 : i0 ≠ j0)
    (hx : ∀ a : K, SpecialLinearGroup.transvection h0 a ∈ H)
    (hd : ∀ (c : K) (hc : c ≠ 0), SpecialLinearGroup.diag2n h0 c hc ∈ H) :
    (∀ a : K, SpecialLinearGroup.transvection (σ.injective.ne h0) a ∈ H) ∧
    (∀ (c : K) (hc : c ≠ 0), SpecialLinearGroup.diag2n (σ.injective.ne h0) c hc ∈ H) := by
  refine ⟨fun b => ?_, fun c hc => ?_⟩
  · obtain ⟨ε, he, k⟩ := hσ.1 i0 j0 h0
    have := H.mul_mem (H.mul_mem hg (hx (ε * b))) (H.inv_mem hg)
    have e : g * SpecialLinearGroup.transvection h0 (ε * b) * g⁻¹ =
        SpecialLinearGroup.transvection (σ.injective.ne h0) b := by
      rw [k, mul_inv_cancel_right]
      have : ε * (ε * b) = b := by rw [← mul_assoc, he, one_mul]
      rw [this]
    rwa [e] at this
  · have := H.mul_mem (H.mul_mem hg (hd c hc)) (H.inv_mem hg)
    rwa [hσ.2 i0 j0 h0 c hc, mul_inv_cancel_right] at this

lemma tv_conj_diag {i j : ι} (h : i ≠ j) (ζ : K) (hζ : ζ ≠ 0) (a : K) :
    SpecialLinearGroup.diag2n h ζ hζ * SpecialLinearGroup.transvection h a =
      SpecialLinearGroup.transvection h (ζ * ζ * a) * SpecialLinearGroup.diag2n h ζ hζ := by
  apply Subtype.ext
  show Matrix.diagonal (fun k => if k = i then ζ else if k = j then ζ⁻¹ else 1) *
      (1 + Matrix.single i j a) =
    (1 + Matrix.single i j (ζ * ζ * a)) *
      Matrix.diagonal (fun k => if k = i then ζ else if k = j then ζ⁻¹ else 1)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, diagonal_mul_single',
    single_mul_diagonal']
  simp [h.symm, hζ]
  field_simp

lemma diag2n_mul {i j : ι} (h : i ≠ j) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    SpecialLinearGroup.diag2n h a ha * SpecialLinearGroup.diag2n h b hb =
      SpecialLinearGroup.diag2n h (a * b) (mul_ne_zero ha hb) := by
  apply Subtype.ext
  show Matrix.diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) *
      Matrix.diagonal (fun k => if k = i then b else if k = j then b⁻¹ else 1) =
    Matrix.diagonal (fun k => if k = i then a * b else if k = j then (a * b)⁻¹ else 1)
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext k
  by_cases hki : k = i
  · simp [hki]
  · by_cases hkj : k = j
    · simp [hkj, hki, mul_comm, h.symm]
    · simp [hki, hkj]

lemma diag2n_one {i j : ι} (h : i ≠ j) :
    SpecialLinearGroup.diag2n h (1 : K) one_ne_zero = 1 := by
  apply Subtype.ext
  show Matrix.diagonal (fun k => if k = i then (1 : K) else if k = j then (1 : K)⁻¹ else 1) = 1
  rw [← Matrix.diagonal_one]
  congr 1
  ext k
  simp

/-- Generation of `SL_ι(K)` by five elements. -/
theorem closure_eq_top (ζ : K) (hζ0 : ζ ≠ 0) (hζ : ∀ x : K, x ≠ 0 → ∃ k : ℕ, x = ζ ^ k)
    {i0 j0 : ι} (h0 : i0 ≠ j0) (cyc : Perm ι)
    (hcyc : Subgroup.closure ({cyc, swap i0 j0} : Set (Perm ι)) = ⊤) :
    Subgroup.closure ({SpecialLinearGroup.transvection h0 (1 : K),
      SpecialLinearGroup.transvection h0 ζ, SpecialLinearGroup.diag2n h0 ζ hζ0,
      Msl i0 (swap i0 j0), Msl i0 cyc} : Set (SpecialLinearGroup ι K)) = ⊤ := by
  set S : Set (SpecialLinearGroup ι K) := {SpecialLinearGroup.transvection h0 (1 : K),
      SpecialLinearGroup.transvection h0 ζ, SpecialLinearGroup.diag2n h0 ζ hζ0,
      Msl i0 (swap i0 j0), Msl i0 cyc} with hS
  set H := Subgroup.closure S with hH
  have m1 : SpecialLinearGroup.transvection h0 (1 : K) ∈ H := Subgroup.subset_closure (by simp [hS])
  have m2 : SpecialLinearGroup.transvection h0 ζ ∈ H := Subgroup.subset_closure (by simp [hS])
  have m3 : SpecialLinearGroup.diag2n h0 ζ hζ0 ∈ H := Subgroup.subset_closure (by simp [hS])
  have m4 : Msl i0 (swap i0 j0) ∈ H := Subgroup.subset_closure (by simp [hS])
  have m5 : Msl i0 cyc ∈ H := Subgroup.subset_closure (by simp [hS])
  -- A: all root elements in position (i0, j0)
  have hev : ∀ m : ℕ, ∀ a : K, SpecialLinearGroup.transvection h0 a ∈ H →
      SpecialLinearGroup.transvection h0 (ζ ^ (2 * m) * a) ∈ H := by
    intro m
    induction m with
    | zero => intro a ha; simpa using ha
    | succ m ih =>
      intro a ha
      have := H.mul_mem (H.mul_mem m3 (ih a ha)) (H.inv_mem m3)
      rw [tv_conj_diag h0 ζ hζ0, mul_inv_cancel_right] at this
      convert this using 2
      ring
  have hA : ∀ a : K, SpecialLinearGroup.transvection h0 a ∈ H := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have : SpecialLinearGroup.transvection h0 (0 : K) = 1 := by
        apply Subtype.ext
        show (1 : Matrix ι ι K) + Matrix.single i0 j0 0 = 1
        simp
      rw [this]; exact H.one_mem
    · obtain ⟨k, rfl⟩ := hζ a ha
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
      · simpa using hev m 1 m1
      · have := hev m ζ m2
        convert this using 2
        ring
  have hB : ∀ (c : K) (hc : c ≠ 0), SpecialLinearGroup.diag2n h0 c hc ∈ H := by
    have : ∀ k : ℕ, SpecialLinearGroup.diag2n h0 (ζ ^ k) (pow_ne_zero k hζ0) ∈ H := by
      intro k
      induction k with
      | zero => simpa [diag2n_one] using H.one_mem
      | succ k ih =>
        have := H.mul_mem ih m3
        rw [diag2n_mul] at this
        simpa [pow_succ] using this
    intro c hc
    obtain ⟨k, rfl⟩ := hζ c hc
    exact this k
  -- C: conjugation by signed permutations
  let Q : Submonoid (Perm ι) :=
    { carrier := {σ | ∃ g ∈ H, Acts g σ}
      one_mem' := ⟨1, H.one_mem, Acts.one⟩
      mul_mem' := by
        rintro σ τ ⟨g, hg, hgσ⟩ ⟨g', hg', hgτ⟩
        exact ⟨g * g', H.mul_mem hg hg', hgσ.mul hgτ⟩ }
  have hQ : ∀ σ : Perm ι, σ ∈ Subgroup.closure ({cyc, swap i0 j0} : Set (Perm ι)) → σ ∈ Q := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨_, m5, Msl_acts _ _⟩
      · exact ⟨_, m4, Msl_acts _ _⟩
    | one => exact Q.one_mem
    | mul x y _ _ hx hy => exact Q.mul_mem hx hy
    | inv x _ hx =>
      have : x⁻¹ = x ^ (orderOf x - 1) := by
        have hpos : 0 < orderOf x := orderOf_pos x
        exact inv_eq_of_mul_eq_one_right (by
          rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one])
      rw [this]
      exact Q.pow_mem hx _
  have hall : ∀ σ : Perm ι, σ ∈ Q := fun σ => hQ σ (by rw [hcyc]; trivial)
  have hC : ∀ σ : Perm ι, (∀ a : K, SpecialLinearGroup.transvection (σ.injective.ne h0) a ∈ H) ∧
      (∀ (c : K) (hc : c ≠ 0), SpecialLinearGroup.diag2n (σ.injective.ne h0) c hc ∈ H) := by
    intro σ
    obtain ⟨g, hg, hgσ⟩ := hall σ
    exact mem_of_acts hg hgσ h0 hA hB
  -- D: assemble
  rw [eq_top_iff]
  intro M _
  haveI : Nontrivial ι := ⟨⟨i0, j0, h0⟩⟩
  refine SpecialLinearGroup.diagonal_transvection_induction' (fun M => M ∈ H) M ?_ ?_
    (fun A B hA hB => H.mul_mem hA hB)
  · intro i j hij c hc
    obtain ⟨σ, rfl, rfl⟩ := exists_perm_apply h0 hij
    exact (hC σ).2 c hc
  · intro i j hij a
    obtain ⟨σ, rfl, rfl⟩ := exists_perm_apply h0 hij
    exact (hC σ).1 a

/-! ## `GenBy` glue -/

theorem _root_.NikolovSegal.TwoGen.GenBy.of_surjective {c : ℕ} {S T : Type*} [Group S] [Group T]
    (f : S →* T) (hf : Function.Surjective f) (hS : NikolovSegal.TwoGen.GenBy c S) :
    NikolovSegal.TwoGen.GenBy c T := by
  obtain ⟨x, hx⟩ := hS
  refine ⟨fun i => f (x i), ?_⟩
  have h : Set.range (fun i => f (x i)) = f '' Set.range x := (Set.range_comp f x)
  rw [h, ← MonoidHom.map_closure, hx, ← MonoidHom.range_eq_map]
  exact MonoidHom.range_eq_top.2 hf

/-- A group generated by the five listed elements is `GenBy 5`. -/
theorem genBy_five {S : Type*} [Group S] (a b c d e : S)
    (h : Subgroup.closure ({a, b, c, d, e} : Set S) = ⊤) : NikolovSegal.TwoGen.GenBy 5 S := by
  refine ⟨![a, b, c, d, e], ?_⟩
  convert h using 2
  ext x
  simp [Fin.exists_fin_succ, eq_comm]
  tauto

/-- A generator of the (cyclic) unit group of a finite field, as an element of the field. -/
theorem exists_primitive (K : Type*) [Field K] [Finite K] :
    ∃ ζ : K, ζ ≠ 0 ∧ ∀ x : K, x ≠ 0 → ∃ k : ℕ, x = ζ ^ k := by
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨g, g.ne_zero, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 (hg (Units.mk0 x hx)) : Units.mk0 x hx ∈ Submonoid.powers g)
  exact ⟨k, by simpa using (congrArg Units.val hk).symm⟩

/-- `SL_n(K)`, `n ≥ 2`, is generated by five elements, uniformly in `n` and the finite field `K`. -/
theorem genBy_five_sl (n : ℕ) (hn : 2 ≤ n) (K : Type*) [Field K] [Finite K] :
    NikolovSegal.TwoGen.GenBy 5 (SpecialLinearGroup (Fin n) K) := by
  obtain ⟨ζ, hζ0, hζ⟩ := exists_primitive K
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h0 : (0 : Fin (m + 2)) ≠ 1 := by simp
  refine genBy_five _ _ _ _ _ (closure_eq_top ζ hζ0 hζ h0 (finRotate (m + 2)) ?_)
  have := Equiv.Perm.closure_cycle_coprime_swap (n := 1) (σ := finRotate (m + 2))
    (by simp) isCycle_finRotate ?_ 0
  · simpa using this
  · exact support_finRotate

end NikolovSegal.TwoGen.LieCommon
