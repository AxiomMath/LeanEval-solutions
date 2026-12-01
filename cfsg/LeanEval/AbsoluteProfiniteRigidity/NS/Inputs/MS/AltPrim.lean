module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Bochert
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Group

/-!
# Mann–Shalev growth: primitive maximal subgroups of `Alt n` / `Sym n`

The elementary assembly that turns Bochert's theorem (`MS.bochert`) and the O'Nan–Scott-lite
class count of primitive maximal subgroups (`MS.ONS.primMax_class_count`) into the `t ^ C` class
bound for primitive maximal subgroups of `A` (`Alt n ≤ A ≤ Sym n`).  See `BLUEPRINT-AltPrim.md`.
(`classBound_perm_primitive_of_leaves` is the older assembly from a count of *all* primitive
groups; it is kept as a template for the proof of `classBound_perm_primitive_of_max_leaves`.)
-/

@[expose] public section

namespace NikolovSegal.MS

universe u

theorem four_mul_sixteen_pow_le_factorial :
    ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n → (2 * 4 ^ n) ^ 2 ≤ Nat.factorial n := by
  refine ⟨64, fun n hn => ?_⟩
  have h : 4 * 16 ^ n ≤ Nat.factorial n := by
    induction n, hn using Nat.le_induction with
    | base => decide +kernel
    | succ m hm ih =>
      rw [Nat.factorial_succ, pow_succ]
      calc 4 * (16 ^ m * 16) = 16 * (4 * 16 ^ m) := by ring
        _ ≤ (m + 1) * Nat.factorial m := Nat.mul_le_mul (by omega) ih
  calc (2 * 4 ^ n) ^ 2 = 4 * 16 ^ n := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    _ ≤ _ := h

/-- Conjugating then pulling back along `φ`. -/
theorem comap_map_conj {A B : Type*} [Group A] [Group B] (φ : A →* B) (Q : Subgroup B) (x : A) :
    (Q.map (MulAut.conj (φ x)).toMonoidHom).comap φ =
      (Q.comap φ).map (MulAut.conj x).toMonoidHom := by
  ext y
  simp only [Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨x⁻¹ * y * x, ?_, by group⟩
    have : φ (x⁻¹ * y * x) = q := by
      simp only [map_mul, map_inv]; rw [← h]; group
    rw [this]; exact hq
  · rintro ⟨z, hz, rfl⟩
    exact ⟨φ z, hz, by simp⟩

/-- A subgroup of index `≤ 2` in `Perm (Fin n)` has a transversal `{1, τ}`. -/
theorem exists_transversal {n : ℕ} (hn : 2 ≤ n) (H : Subgroup (Equiv.Perm (Fin n)))
    (hle : alternatingGroup (Fin n) ≤ H) :
    ∃ τ : Equiv.Perm (Fin n), ∀ g, ∃ a ∈ H, g = a ∨ g = a * τ := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hd : H.index ∣ 2 := by
    rw [← alternatingGroup.index_eq_two (α := Fin n)]; exact Subgroup.index_dvd_of_le hle
  have h1 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  by_cases h : H.index = 1
  · have := Subgroup.index_eq_one.mp h
    exact ⟨1, fun g => ⟨g, by simp [this], Or.inl rfl⟩⟩
  · have h2 : H.index = 2 := by
      have := Nat.le_of_dvd (by norm_num) hd; omega
    obtain ⟨a, ha⟩ := Subgroup.index_eq_two_iff.mp h2
    refine ⟨a⁻¹, fun g => ?_⟩
    rcases (ha g).or with h | h
    · exact ⟨g * a, h, Or.inr (by group)⟩
    · exact ⟨g, h, Or.inl rfl⟩

/-- A coatom containing (the preimage of) `Alt n` equals that preimage. -/
theorem eq_comap_alt_of_alt_le {n : ℕ} (hn : 2 ≤ n) {A : Type u} [Group A] [Finite A]
    (φ : A →* Equiv.Perm (Fin n)) (hφ : Function.Injective φ) (M : Subgroup A) (hM : IsCoatom M)
    (hal : alternatingGroup (Fin n) ≤ M.map φ) :
    M = (alternatingGroup (Fin n)).comap φ := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  set K := (alternatingGroup (Fin n)).comap φ with hK
  have hKM : K ≤ M := by
    intro x hx
    obtain ⟨m, hm, hmx⟩ := hal hx
    rw [hφ hmx] at hm; exact hm
  have hKd : K.index ∣ 2 := by
    rw [hK, Subgroup.index_comap, ← alternatingGroup.index_eq_two (α := Fin n)]
    exact Subgroup.relIndex_dvd_index_of_normal (H := alternatingGroup (Fin n)) (K := φ.range)
  have hMd : M.index ∣ K.index := Subgroup.index_dvd_of_le hKM
  have hM1 : M.index ≠ 1 := fun h => hM.ne_top (Subgroup.index_eq_one.mp h)
  have hM0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hK0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hK2 : K.index = 2 := by
    have := Nat.le_of_dvd (by norm_num) (hMd.trans hKd)
    have := Nat.le_of_dvd (by norm_num) hKd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hK0) hMd
    omega
  have hM2 : M.index = 2 := by
    have := Nat.le_of_dvd (by norm_num) (hMd.trans hKd); omega
  have hr := Subgroup.relIndex_mul_index hKM
  rw [hK2, hM2] at hr
  have : K.relIndex M = 1 := by omega
  exact le_antisymm (Subgroup.relIndex_eq_one.mp this) hKM

/-- **Elementary leaf (assembly).**  From the two cited leaves: for `n` large, `A ↪ Sym n`
with image `⊇ Alt n`, the primitive maximal subgroups of index `t` lie in `≤ t ^ C` classes.
Proof sketch: `M` maximal with primitive image `φ M`.  If `Alt n ≤ φ M` then `M ⊇ φ⁻¹ Alt n`
has index `≤ 2` (and is then the unique such subgroup of index `t`, so one class).  Otherwise
`|M| = |φ M| < 4^n` and `|A| ≥ n!/2`, so `t ≥ n!/(2·4^n) ≥ √(n!)` for `n ≥ N₂` (Stirling),
i.e. `n! ≤ t²`.  Take the classes `R` of `primitive_class_count`; every `φ M = g r g⁻¹` with
`g ∈ Sym n = φ(A) ⊔ ⟨τ⟩`, so `M` is `A`-conjugate to `φ⁻¹(τ^ε r τ^{-ε})`, `ε ∈ {0,1}`
(here `φ` injective gives `M = comap φ (map φ M)`).  Count `≤ 2 (n!)^{C₁} ≤ 2 t^{2C₁} ≤ t^{2C₁+1}`
(`t ≥ 2`). -/
theorem classBound_perm_primitive_of_leaves
    (hPS : ∀ n : ℕ, ∀ P : Subgroup (Equiv.Perm (Fin n)), MulAction.IsPreprimitive P (Fin n) →
      ¬ alternatingGroup (Fin n) ≤ P → Nat.card P < 4 ^ n)
    {N₁ C₁ : ℕ}
    (hcount : ∀ n : ℕ, N₁ ≤ n →
      ∃ R : Set (Subgroup (Equiv.Perm (Fin n))), Nat.card R ≤ (Nat.factorial n) ^ C₁ ∧
        ∀ P : Subgroup (Equiv.Perm (Fin n)), MulAction.IsPreprimitive P (Fin n) →
          ¬ alternatingGroup (Fin n) ≤ P → ∃ r ∈ R, ∃ g : Equiv.Perm (Fin n),
            r.map (MulAut.conj g).toMonoidHom = P) :
    ∃ N₀ C : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ (A : Type u) [Group A] [Finite A]
      (φ : A →* Equiv.Perm (Fin n)), Function.Injective φ → alternatingGroup (Fin n) ≤ φ.range →
      ∀ t : ℕ, ∃ R : Set (Subgroup A), Nat.card R ≤ t ^ C ∧
        HasClassReps {M : Subgroup A | IsCoatom M ∧ M.index = t ∧
          MulAction.IsPreprimitive (M.map φ) (Fin n)} R := by
  classical
  obtain ⟨N₂, hN₂⟩ := four_mul_sixteen_pow_le_factorial
  refine ⟨max (max N₁ N₂) 2, 2 * C₁ + 2, fun n hn A _ _ φ hφ hle t => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : 2 ≤ n := le_trans (le_max_right _ _) hn
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn3
  by_cases hF : ∃ M : Subgroup A, IsCoatom M ∧ M.index = t ∧
      MulAction.IsPreprimitive (M.map φ) (Fin n)
  swap
  · exact ⟨∅, by simp, fun M hM => absurd ⟨M, hM⟩ hF⟩
  obtain ⟨M₀, hM₀, ht, -⟩ := hF
  have ht2 : 2 ≤ t := by
    have h1 : M₀.index ≠ 1 := fun h => hM₀.ne_top (Subgroup.index_eq_one.mp h)
    have h0 : M₀.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  set K := (alternatingGroup (Fin n)).comap φ with hK
  have hpow : ∀ k : ℕ, 1 ≤ t ^ k := fun k => Nat.one_le_pow _ _ (by omega)
  have hKrep : ∀ M : Subgroup A, IsCoatom M → alternatingGroup (Fin n) ≤ M.map φ →
      K.map (MulAut.conj (1 : A)).toMonoidHom = M := by
    intro M hM hal
    have hMK : M = K := eq_comap_alt_of_alt_le hn3 φ hφ M hM hal
    rw [hMK]
    ext y; simp
  by_cases h2 : ∃ M : Subgroup A, IsCoatom M ∧ M.index = t ∧
      MulAction.IsPreprimitive (M.map φ) (Fin n) ∧ ¬ alternatingGroup (Fin n) ≤ M.map φ
  swap
  · refine ⟨{K}, by simpa using hpow _, fun M hM => ⟨K, rfl, 1, hKrep M hM.1 ?_⟩⟩
    by_contra hc; exact h2 ⟨M, hM.1, hM.2.1, hM.2.2, hc⟩
  obtain ⟨M₁, hM₁, ht₁, hp₁, hna₁⟩ := h2
  have hfact : Nat.factorial n < t ^ 2 := by
    have hcard := hPS n _ hp₁ hna₁
    rw [Subgroup.card_map_of_injective hφ] at hcard
    have hA : Nat.factorial n ≤ 2 * Nat.card A := by
      have e := two_mul_nat_card_alternatingGroup (α := Fin n)
      rw [Nat.card_perm, Nat.card_fin] at e
      rw [← e]
      have : Nat.card (alternatingGroup (Fin n)) ≤ Nat.card φ.range :=
        Subgroup.card_le_of_le hle
      have h' : Nat.card φ.range = Nat.card A :=
        Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv.symm
      omega
    have hmul := Subgroup.card_mul_index M₁
    rw [ht₁] at hmul
    have hX := hN₂ n hn2
    have hlt : Nat.factorial n < t * (2 * 4 ^ n) := by
      have h5 : Nat.card M₁ * t < 4 ^ n * t :=
        Nat.mul_lt_mul_of_pos_right hcard (by omega)
      nlinarith [h5]
    by_contra hc
    rw [not_lt] at hc
    have : Nat.factorial n * Nat.factorial n < t ^ 2 * Nat.factorial n := by
      calc Nat.factorial n * Nat.factorial n < (t * (2 * 4 ^ n)) * (t * (2 * 4 ^ n)) :=
            Nat.mul_self_lt_mul_self hlt
        _ = t ^ 2 * (2 * 4 ^ n) ^ 2 := by ring
        _ ≤ t ^ 2 * Nat.factorial n := Nat.mul_le_mul_left _ hX
    have hpos : 0 < Nat.factorial n := Nat.factorial_pos n
    nlinarith
  obtain ⟨R₀, hR₀, hR₀P⟩ := hcount n hn1
  obtain ⟨τ, hτ⟩ := exists_transversal hn3 φ.range hle
  let F0 : Subgroup (Equiv.Perm (Fin n)) → Subgroup A := fun r => r.comap φ
  let F1 : Subgroup (Equiv.Perm (Fin n)) → Subgroup A :=
    fun r => (r.map (MulAut.conj τ).toMonoidHom).comap φ
  refine ⟨(F0 '' R₀) ∪ (F1 '' R₀) ∪ {K}, ?_, fun M hM => ?_⟩
  · haveI : Finite (Subgroup (Equiv.Perm (Fin n))) :=
      Finite.of_injective (fun H => (H : Set (Equiv.Perm (Fin n)))) SetLike.coe_injective
    have hfin : R₀.Finite := Set.toFinite _
    have e1 : Nat.card ↥((F0 '' R₀) ∪ (F1 '' R₀) ∪ {K}) ≤ 2 * Nat.card R₀ + 1 := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      have a := Set.ncard_union_le (F0 '' R₀ ∪ F1 '' R₀) {K}
      have b := Set.ncard_union_le (F0 '' R₀) (F1 '' R₀)
      have c := Set.ncard_image_le (f := F0) hfin
      have d := Set.ncard_image_le (f := F1) hfin
      simp only [Set.ncard_singleton] at a
      omega
    have e2 : Nat.card R₀ ≤ t ^ (2 * C₁) := by
      refine hR₀.trans ?_
      rw [pow_mul]; exact Nat.pow_le_pow_left hfact.le _
    have e3 : t ^ (2 * C₁ + 2) = t ^ (2 * C₁) * (t * t) := by ring
    have e4 : 4 ≤ t * t := Nat.mul_le_mul ht2 ht2
    have := hpow (2 * C₁)
    rw [e3]
    nlinarith
  · by_cases hal : alternatingGroup (Fin n) ≤ M.map φ
    · exact ⟨K, Or.inr rfl, 1, hKrep M hM.1 hal⟩
    · obtain ⟨r, hr, g, hg⟩ := hR₀P _ hM.2.2 hal
      obtain ⟨a, ⟨x, rfl⟩, hg'⟩ := hτ g
      have hMeq : (M.map φ).comap φ = M := Subgroup.comap_map_eq_self_of_injective hφ M
      rcases hg' with rfl | rfl
      · refine ⟨F0 r, Or.inl (Or.inl ⟨r, hr, rfl⟩), x, ?_⟩
        rw [← hMeq, ← hg, comap_map_conj]
      · refine ⟨F1 r, Or.inl (Or.inr ⟨r, hr, rfl⟩), x, ?_⟩
        have : r.map (MulAut.conj (φ x * τ)).toMonoidHom =
            (r.map (MulAut.conj τ).toMonoidHom).map (MulAut.conj (φ x)).toMonoidHom := by
          rw [Subgroup.map_map]
          congr 1
        rw [← hMeq, ← hg, this, comap_map_conj]

theorem four_pow_le_factorial_of_nine_le {m : ℕ} (hm : 9 ≤ m) : 4 ^ m ≤ Nat.factorial m := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc 4 ^ m * 4 ≤ Nat.factorial m * (m + 1) := Nat.mul_le_mul ih (by omega)
      _ = (m + 1) * Nat.factorial m := by ring

/-- Arithmetic for Bochert: `m ! ≤ t²` with `m = (n+1)/2 ≥ 9` forces `n ! ≤ t ^ 6`. -/
theorem factorial_le_pow_six_of_half {n t : ℕ} (hn : 17 ≤ n)
    (h : Nat.factorial ((n + 1) / 2) ≤ t ^ 2) : Nat.factorial n ≤ t ^ 6 := by
  set m := (n + 1) / 2 with hm
  have hm9 : 9 ≤ m := by omega
  have hnm : n ≤ 2 * m := by omega
  have h1 : Nat.factorial n ≤ Nat.factorial (2 * m) := Nat.factorial_le hnm
  have h2 : Nat.factorial (2 * m) = (2 * m).choose m * Nat.factorial m * Nat.factorial m := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rw [show 2 * m - m = m by omega] at this
    exact this.symm
  have h3 : (2 * m).choose m ≤ 4 ^ m := Nat.centralBinom_le_four_pow m
  have h4 := four_pow_le_factorial_of_nine_le hm9
  have h5 : Nat.factorial (2 * m) ≤ Nat.factorial m ^ 3 := by
    rw [h2]
    calc (2 * m).choose m * Nat.factorial m * Nat.factorial m
        ≤ Nat.factorial m * Nat.factorial m * Nat.factorial m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h3.trans h4))
      _ = Nat.factorial m ^ 3 := by ring
  calc Nat.factorial n ≤ Nat.factorial m ^ 3 := h1.trans h5
    _ ≤ (t ^ 2) ^ 3 := Nat.pow_le_pow_left h _
    _ = t ^ 6 := by ring

/-- Transport of a coatom along an injective hom into the ambient group. -/
theorem isCoatom_map_subgroupOf_range {A B : Type*} [Group A] [Group B] (φ : A →* B)
    (hφ : Function.Injective φ) (M : Subgroup A) (hM : IsCoatom M) :
    IsCoatom ((M.map φ).subgroupOf φ.range) := by
  have hinj : Function.Injective φ.rangeRestrict := fun x y h => hφ (by
    simpa using congrArg Subtype.val h)
  have hs : Function.Surjective φ.rangeRestrict := φ.rangeRestrict_surjective
  have key : (M.map φ).subgroupOf φ.range = M.map φ.rangeRestrict := by
    ext ⟨y, a, rfl⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, Subtype.ext (by simpa using hxy)⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, by simpa using congrArg Subtype.val hxy⟩
  rw [key]
  refine ⟨?_, fun b hb => ?_⟩
  · intro h
    apply hM.ne_top
    rw [← Subgroup.comap_map_eq_self_of_injective hinj M, h, Subgroup.comap_top]
  · have hlt : M < b.comap φ.rangeRestrict := by
      refine lt_of_le_of_ne (Subgroup.map_le_iff_le_comap.mp hb.le) fun h => hb.ne ?_
      rw [h, Subgroup.map_comap_eq_self_of_surjective hs]
    have := hM.2 _ hlt
    rw [← Subgroup.map_comap_eq_self_of_surjective hs b, this, Subgroup.map_top,
      MonoidHom.range_eq_top_of_surjective _ hs]

/-- **Assembly (Bochert + maximal count).**  From `bochert` and a `(n!)^{C₁}` bound on the
conjugacy classes of `ONS.PrimMax n H`: for `n` large, `A ↪ Sym n` with image `⊇ Alt n`, the
primitive maximal subgroups of `A` of index `t` lie in `≤ t ^ C` classes.
Proof: as `classBound_perm_primitive_of_leaves`.  `H := φ.range`; for `M` a coatom of `A`,
`φ M` is a maximal subgroup of `H` (`IsCoatom ((M.map φ).subgroupOf H)` via
`MonoidHom.ofInjective`).  If `Alt n ≤ φ M`, `M = φ⁻¹ Alt n` (`eq_comap_alt_of_alt_le`).
Otherwise `φ M ∈ PrimMax n H`, and Bochert gives `t = [A : M] ≥ ⌊(n+1)/2⌋! / 2`, whence
`n! ≤ t ^ 6` for `n` large (`(2m)! ≤ 4^m (m!)^2 ≤ (m!)^3` for `m ≥ 9`).  The classes:
`φ M = g r g⁻¹` with `g ∈ Sym n = φ(A) ∪ φ(A) τ` (`exists_transversal`), so `M` is conjugate to
`φ⁻¹ r` or `φ⁻¹ (τ r τ⁻¹)`: `≤ 2 (n!)^{C₁} + 1 ≤ t ^ (6 C₁ + 2)`. -/
theorem classBound_perm_primitive_of_max_leaves {C₁ : ℕ}
    (hcount : ∀ n : ℕ, 5 ≤ n → ∀ H : Subgroup (Equiv.Perm (Fin n)),
      alternatingGroup (Fin n) ≤ H →
      ∃ R : Set (Subgroup (Equiv.Perm (Fin n))), Nat.card R ≤ n.factorial ^ C₁ ∧
        HasClassReps (ONS.PrimMax n H) R) :
    ∃ N₀ C : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ (A : Type u) [Group A] [Finite A]
      (φ : A →* Equiv.Perm (Fin n)), Function.Injective φ → alternatingGroup (Fin n) ≤ φ.range →
      ∀ t : ℕ, ∃ R : Set (Subgroup A), Nat.card R ≤ t ^ C ∧
        HasClassReps {M : Subgroup A | IsCoatom M ∧ M.index = t ∧
          MulAction.IsPreprimitive (M.map φ) (Fin n)} R := by
  classical
  refine ⟨17, 6 * C₁ + 2, fun n hn A _ _ φ hφ hle t => ?_⟩
  have hn3 : 2 ≤ n := by omega
  have hn5 : 5 ≤ n := by omega
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn3
  by_cases hF : ∃ M : Subgroup A, IsCoatom M ∧ M.index = t ∧
      MulAction.IsPreprimitive (M.map φ) (Fin n)
  swap
  · exact ⟨∅, by simp, fun M hM => absurd ⟨M, hM⟩ hF⟩
  obtain ⟨M₀, hM₀, ht, -⟩ := hF
  have ht2 : 2 ≤ t := by
    have h1 : M₀.index ≠ 1 := fun h => hM₀.ne_top (Subgroup.index_eq_one.mp h)
    have h0 : M₀.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  set K := (alternatingGroup (Fin n)).comap φ with hK
  have hpow : ∀ k : ℕ, 1 ≤ t ^ k := fun k => Nat.one_le_pow _ _ (by omega)
  have hKrep : ∀ M : Subgroup A, IsCoatom M → alternatingGroup (Fin n) ≤ M.map φ →
      K.map (MulAut.conj (1 : A)).toMonoidHom = M := by
    intro M hM hal
    have hMK : M = K := eq_comap_alt_of_alt_le hn3 φ hφ M hM hal
    rw [hMK]
    ext y; simp
  by_cases h2 : ∃ M : Subgroup A, IsCoatom M ∧ M.index = t ∧
      MulAction.IsPreprimitive (M.map φ) (Fin n) ∧ ¬ alternatingGroup (Fin n) ≤ M.map φ
  swap
  · refine ⟨{K}, by simpa using hpow _, fun M hM => ⟨K, rfl, 1, hKrep M hM.1 ?_⟩⟩
    by_contra hc; exact h2 ⟨M, hM.1, hM.2.1, hM.2.2, hc⟩
  obtain ⟨M₁, hM₁, ht₁, hp₁, hna₁⟩ := h2
  have hfact : Nat.factorial n ≤ t ^ 6 := by
    have hcard := bochert _ hp₁ hna₁
    rw [Subgroup.card_map_of_injective hφ] at hcard
    have hA : Nat.factorial n ≤ 2 * Nat.card A := by
      have e := two_mul_nat_card_alternatingGroup (α := Fin n)
      rw [Nat.card_perm, Nat.card_fin] at e
      rw [← e]
      have : Nat.card (alternatingGroup (Fin n)) ≤ Nat.card φ.range :=
        Subgroup.card_le_of_le hle
      have h' : Nat.card φ.range = Nat.card A :=
        Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv.symm
      omega
    have hmul := Subgroup.card_mul_index M₁
    rw [ht₁] at hmul
    have hpos : 0 < Nat.card M₁ := Nat.card_pos
    have h1 : Nat.card M₁ * Nat.factorial ((n + 1) / 2) ≤ Nat.card M₁ * (2 * t) := by
      calc _ ≤ Nat.factorial n := hcard
        _ ≤ 2 * Nat.card A := hA
        _ = _ := by rw [← hmul]; ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hpos
    exact factorial_le_pow_six_of_half hn (h2.trans (by nlinarith))
  obtain ⟨R₀, hR₀, hR₀P⟩ := hcount n hn5 φ.range hle
  obtain ⟨τ, hτ⟩ := exists_transversal hn3 φ.range hle
  let F0 : Subgroup (Equiv.Perm (Fin n)) → Subgroup A := fun r => r.comap φ
  let F1 : Subgroup (Equiv.Perm (Fin n)) → Subgroup A :=
    fun r => (r.map (MulAut.conj τ).toMonoidHom).comap φ
  refine ⟨(F0 '' R₀) ∪ (F1 '' R₀) ∪ {K}, ?_, fun M hM => ?_⟩
  · haveI : Finite (Subgroup (Equiv.Perm (Fin n))) :=
      Finite.of_injective (fun H => (H : Set (Equiv.Perm (Fin n)))) SetLike.coe_injective
    have hfin : R₀.Finite := Set.toFinite _
    have e1 : Nat.card ↥((F0 '' R₀) ∪ (F1 '' R₀) ∪ {K}) ≤ 2 * Nat.card R₀ + 1 := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      have a := Set.ncard_union_le (F0 '' R₀ ∪ F1 '' R₀) {K}
      have b := Set.ncard_union_le (F0 '' R₀) (F1 '' R₀)
      have c := Set.ncard_image_le (f := F0) hfin
      have d := Set.ncard_image_le (f := F1) hfin
      simp only [Set.ncard_singleton] at a
      omega
    have e2 : Nat.card R₀ ≤ t ^ (6 * C₁) := by
      refine hR₀.trans ?_
      rw [pow_mul]; exact Nat.pow_le_pow_left hfact _
    have e3 : t ^ (6 * C₁ + 2) = t ^ (6 * C₁) * (t * t) := by ring
    have e4 : 4 ≤ t * t := Nat.mul_le_mul ht2 ht2
    have := hpow (6 * C₁)
    rw [e3]
    nlinarith
  · by_cases hal : alternatingGroup (Fin n) ≤ M.map φ
    · exact ⟨K, Or.inr rfl, 1, hKrep M hM.1 hal⟩
    · obtain ⟨r, hr, g, hg⟩ := hR₀P _ ⟨⟨Subgroup.map_le_range φ M,
        isCoatom_map_subgroupOf_range φ hφ M hM.1⟩, hM.2.2, hal⟩
      obtain ⟨a, ⟨x, rfl⟩, hg'⟩ := hτ g
      have hMeq : (M.map φ).comap φ = M := Subgroup.comap_map_eq_self_of_injective hφ M
      rcases hg' with rfl | rfl
      · refine ⟨F0 r, Or.inl (Or.inl ⟨r, hr, rfl⟩), x, ?_⟩
        rw [← hMeq, ← hg, comap_map_conj]
      · refine ⟨F1 r, Or.inl (Or.inr ⟨r, hr, rfl⟩), x, ?_⟩
        have : r.map (MulAut.conj (φ x * τ)).toMonoidHom =
            (r.map (MulAut.conj τ).toMonoidHom).map (MulAut.conj (φ x)).toMonoidHom := by
          rw [Subgroup.map_map]
          congr 1
        rw [← hMeq, ← hg, this, comap_map_conj]

end NikolovSegal.MS
