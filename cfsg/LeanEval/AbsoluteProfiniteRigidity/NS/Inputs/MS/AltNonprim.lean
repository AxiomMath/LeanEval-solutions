module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Defs
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer

/-!
# Mann–Shalev growth: non-primitive maximal subgroups of almost simple groups with socle `Alt n`

Abstract machinery: stabilizers of "structures" (subsets, block systems) on `Fin n`.
-/

@[expose] public section

namespace NikolovSegal.MS

open scoped Pointwise

universe u

section index

variable {n : ℕ} {A : Type u} [Group A] [Finite A]

/-- A subgroup of `A ≤ Sym n` (`A ⊇ Alt n`, `n ≥ 5`) not containing `Alt n` in its image
has index `≥ n`: `Alt n` acts faithfully on the cosets. -/
theorem le_index_of_not_alt_le (hn : 5 ≤ n) (φ : A →* Equiv.Perm (Fin n))
    (hφ : Function.Injective φ) (hle : alternatingGroup (Fin n) ≤ φ.range) (M : Subgroup A)
    (hM : ¬ alternatingGroup (Fin n) ≤ M.map φ) : n ≤ M.index := by
  classical
  by_contra hlt
  replace hlt := not_le.mp hlt
  let H : Subgroup A := (alternatingGroup (Fin n)).comap φ
  let ψ : H →* alternatingGroup (Fin n) := (φ.comp H.subtype).codRestrict _ (fun h => h.2)
  have hψ : Function.Bijective ψ := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply hφ
      exact congrArg Subtype.val hab
    · intro s
      obtain ⟨g, hg⟩ := hle (show s.1 ∈ alternatingGroup (Fin n) from s.2)
      exact ⟨⟨g, by show φ g ∈ alternatingGroup (Fin n); rw [hg]; exact s.2⟩, Subtype.ext hg⟩
  let e : H ≃* alternatingGroup (Fin n) := MulEquiv.ofBijective ψ hψ
  haveI : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa using hn)
  haveI : IsSimpleGroup H := e.isSimpleGroup
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let f : H →* Equiv.Perm (A ⧸ M) := MulAction.toPermHom H (A ⧸ M)
  have hker : f.ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h | h
    · exact h
    · exfalso
      apply hM
      intro s hs
      obtain ⟨g, rfl⟩ := hle hs
      have hgH : g ∈ H := hs
      have hk : (⟨g, hgH⟩ : H) ∈ f.ker := by rw [h]; trivial
      rw [MonoidHom.mem_ker] at hk
      have h1 := congrArg (fun p : Equiv.Perm (A ⧸ M) => p ((1 : A) : A ⧸ M)) hk
      simp only [f, MulAction.toPermHom_apply, MulAction.toPerm_apply] at h1
      change ((g • (1 : A) : A) : A ⧸ M) = ((1 : A) : A ⧸ M) at h1
      rw [smul_eq_mul, mul_one, QuotientGroup.eq, mul_one] at h1
      exact ⟨g, (inv_mem_iff).mp h1, rfl⟩
  have hinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp hker
  have h1 : Nat.card H ≤ Nat.card (Equiv.Perm (A ⧸ M)) := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_perm, Nat.card_congr e.toEquiv] at h1
  have h2 : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
    have := two_mul_nat_card_alternatingGroup (α := Fin n)
    rw [Nat.card_perm] at this
    simpa using this
  have h3 : Nat.card (A ⧸ M) = M.index := rfl
  rw [h3] at h1
  have h4 : M.index.factorial ≤ (n - 1).factorial := Nat.factorial_le (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h4
  have h5 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have : 0 < m.factorial := Nat.factorial_pos m
  nlinarith

end index

section reps

variable {n : ℕ} {A : Type u} [Group A]

/-- Abstract class-count: if `Alt n` moves every "structure" in the families `Q j`, and is
transitive on each `Q j`, then the maximal subgroups of `A ≤ Sym n` whose image stabilizes a
structure lie in at most `card κ` conjugacy classes. -/
theorem exists_reps_of_stabilizer (φ : A →* Equiv.Perm (Fin n))
    (hle : alternatingGroup (Fin n) ≤ φ.range)
    {X : Type*} [MulAction (Equiv.Perm (Fin n)) X] {κ : Type*} [Finite κ] (Q : κ → Set X)
    (hmove : ∀ j, ∀ P ∈ Q j, ¬ alternatingGroup (Fin n) ≤ MulAction.stabilizer _ P)
    (htrans : ∀ j, ∀ P ∈ Q j, ∀ P' ∈ Q j, ∃ σ ∈ alternatingGroup (Fin n), σ • P = P')
    (t : ℕ) :
    ∃ R : Set (Subgroup A), Nat.card R ≤ Nat.card κ ∧
      HasClassReps {M : Subgroup A | IsCoatom M ∧ M.index = t ∧
        ∃ j, ∃ P ∈ Q j, M.map φ ≤ MulAction.stabilizer _ P} R := by
  classical
  let S : X → Subgroup A := fun P => (MulAction.stabilizer (Equiv.Perm (Fin n)) P).comap φ
  let rep : κ → Subgroup A := fun j => if h : (Q j).Nonempty then S h.some else ⊥
  refine ⟨Set.range rep, ?_, ?_⟩
  · exact Nat.card_le_card_of_surjective (Set.rangeFactorization rep)
      Set.rangeFactorization_surjective
  · rintro M ⟨hM, -, j, P, hP, hle'⟩
    have hMS : M ≤ S P := Subgroup.map_le_iff_le_comap.mp hle'
    have hSne : S P ≠ ⊤ := by
      intro h
      apply hmove j P hP
      intro s hs
      obtain ⟨g, rfl⟩ := hle hs
      have : g ∈ S P := h ▸ Subgroup.mem_top g
      exact this
    have hMeq : M = S P := by
      by_contra hne
      exact hSne (hM.2 _ (lt_of_le_of_ne hMS hne))
    have hne : (Q j).Nonempty := ⟨P, hP⟩
    obtain ⟨σ, hσ, hσP⟩ := htrans j _ hne.some_mem P hP
    obtain ⟨g, rfl⟩ := hle hσ
    refine ⟨rep j, ⟨j, rfl⟩, g, ?_⟩
    simp only [rep, dif_pos hne]
    rw [hMeq]
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, S,
      Subgroup.mem_comap, MulAction.mem_stabilizer_iff, map_mul, map_inv]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [map_mul, map_inv]
      rw [← hσP, smul_smul, inv_mul_cancel_right, mul_smul, hy]
    · intro hx
      refine ⟨g⁻¹ * x * g, ?_, by group⟩
      simp only [map_mul, map_inv]
      have hx' : φ x • (φ g • hne.some) = φ g • hne.some := by rw [hσP]; exact hx
      rw [mul_smul, mul_smul, hx', inv_smul_smul]

end reps

section combin

variable {n : ℕ}

theorem HasClassReps.mono {A : Type u} [Group A] {F F' R : Set (Subgroup A)} (h : HasClassReps F' R)
    (hF : F ⊆ F') : HasClassReps F R := fun M hM => h M (hF hM)

theorem exists_not_mem_finset (s : Finset (Fin n)) (h : s.card < n) : ∃ w, w ∉ s := by
  by_contra hc
  have hs : s = Finset.univ := Finset.eq_univ_of_forall (fun x => by
    by_contra hx; exact hc ⟨x, hx⟩)
  simp [hs] at h

/-- A 3-cycle-like even permutation sending `a` to `b` and fixing `e`. -/
theorem exists_even_perm {a b e : Fin n} (hn : 4 ≤ n) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) :
    ∃ c ∈ alternatingGroup (Fin n), c a = b ∧ c e = e := by
  obtain ⟨w, hw⟩ := exists_not_mem_finset ({a, b, e} : Finset (Fin n))
    (lt_of_le_of_lt Finset.card_le_three (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨hwa, hwb, hwe⟩ := hw
  refine ⟨Equiv.swap a b * Equiv.swap b w, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab,
      Equiv.Perm.sign_swap (Ne.symm hwb)]
    decide
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hwa)]
    exact Equiv.swap_apply_left a b
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne heb (Ne.symm hwe),
      Equiv.swap_apply_of_ne_of_ne hea heb]

/-- Parity correction: if `σ • P = P'` and an odd permutation fixes `P'`, some even one maps
`P` to `P'`. -/
theorem exists_mem_alt_smul {α : Type*} [Fintype α] [DecidableEq α] {X : Type*}
    [MulAction (Equiv.Perm α) X] {P P' : X} {σ τ : Equiv.Perm α} (h : σ • P = P')
    (hτ : τ • P' = P') (hs : Equiv.Perm.sign τ = -1) :
    ∃ ρ ∈ alternatingGroup α, ρ • P = P' := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · exact ⟨σ, Equiv.Perm.mem_alternatingGroup.mpr h1, h⟩
  · refine ⟨τ * σ, ?_, by rw [mul_smul, h, hτ]⟩
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, hs, h1]
    decide

theorem exists_perm_smul_set_eq {O O' : Set (Fin n)} (h : O.ncard = O'.ncard) :
    ∃ σ : Equiv.Perm (Fin n), σ • O = O' := by
  classical
  have h1 : Nat.card O = Nat.card O' := by rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]; exact h
  obtain ⟨e⟩ : Nonempty (O ≃ O') :=
    ⟨(Finite.equivFin O).trans ((finCongr h1).trans (Finite.equivFin O').symm)⟩
  refine ⟨Equiv.extendSubtype e, ?_⟩
  apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
  · rintro _ ⟨x, hx, rfl⟩
    have := Equiv.extendSubtype_apply_of_mem e x hx
    show Equiv.extendSubtype e x ∈ O'
    rw [this]
    exact (e ⟨x, hx⟩).2
  · rw [Set.ncard_smul_set, h]

theorem swap_smul_set {x y : Fin n} {O : Set (Fin n)} (h : x ∈ O ↔ y ∈ O) :
    Equiv.swap x y • O = O := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [Equiv.Perm.smul_def, Equiv.swap_inv]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact h.symm
  · subst h2; exact h
  · exact Iff.rfl

theorem exists_swap_stab (hn : 3 ≤ n) {O : Set (Fin n)} (h1 : O.Nonempty) (h2 : Oᶜ.Nonempty) :
    ∃ x y, x ≠ y ∧ (x ∈ O ↔ y ∈ O) := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨z, hz⟩ := h2
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  obtain ⟨w, hw⟩ := exists_not_mem_finset ({x, z} : Finset (Fin n))
    (lt_of_le_of_lt Finset.card_le_two (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  by_cases hwO : w ∈ O
  · exact ⟨x, w, Ne.symm hw.1, ⟨fun _ => hwO, fun _ => hx⟩⟩
  · exact ⟨z, w, Ne.symm hw.2, ⟨fun h => absurd h hz, fun h => absurd h hwO⟩⟩

theorem not_alt_le_stab_set (hn : 4 ≤ n) {O : Set (Fin n)} (h1 : O.Nonempty) (h2 : Oᶜ.Nonempty) :
    ¬ alternatingGroup (Fin n) ≤ MulAction.stabilizer (Equiv.Perm (Fin n)) O := by
  intro hO
  obtain ⟨x, hx⟩ := h1
  obtain ⟨z, hz⟩ := h2
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  obtain ⟨e, he⟩ := exists_not_mem_finset ({x, z} : Finset (Fin n))
    (lt_of_le_of_lt Finset.card_le_two (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  obtain ⟨c, hc, hcx, -⟩ := exists_even_perm (a := x) (b := z) (e := e) hn hxz he.1 he.2
  have := hO hc
  rw [MulAction.mem_stabilizer_iff] at this
  apply hz
  rw [← this]
  exact ⟨x, hx, hcx⟩

theorem subset_case {A : Type u} [Group A] (hn : 7 ≤ n) (φ : A →* Equiv.Perm (Fin n))
    (hle : alternatingGroup (Fin n) ≤ φ.range) (t : ℕ) :
    ∃ R : Set (Subgroup A), Nat.card R ≤ n + 1 ∧
      HasClassReps {M : Subgroup A | IsCoatom M ∧ M.index = t ∧
        ∃ O : Set (Fin n), O.Nonempty ∧ Oᶜ.Nonempty ∧
          M.map φ ≤ MulAction.stabilizer _ O} R := by
  classical
  let Q : Fin (n + 1) → Set (Set (Fin n)) := fun j =>
      {O | O.ncard = j.val ∧ O.Nonempty ∧ Oᶜ.Nonempty}
  have hmove : ∀ j, ∀ P ∈ Q j, ¬ alternatingGroup (Fin n) ≤ MulAction.stabilizer _ P := by
    rintro j O ⟨-, h1, h2⟩ hO
    obtain ⟨x, hx⟩ := h1
    obtain ⟨z, hz⟩ := h2
    have hxz : x ≠ z := fun h => hz (h ▸ hx)
    obtain ⟨e, he⟩ := exists_not_mem_finset ({x, z} : Finset (Fin n))
      (lt_of_le_of_lt Finset.card_le_two (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    obtain ⟨c, hc, hcx, -⟩ := exists_even_perm (a := x) (b := z) (e := e) (by omega) hxz he.1 he.2
    have := hO hc
    rw [MulAction.mem_stabilizer_iff] at this
    apply hz
    rw [← this]
    exact ⟨x, hx, hcx⟩
  have htrans : ∀ j, ∀ P ∈ Q j, ∀ P' ∈ Q j, ∃ σ ∈ alternatingGroup (Fin n), σ • P = P' := by
    rintro j O ⟨hj, h1, h2⟩ O' ⟨hj', h1', h2'⟩
    obtain ⟨σ, hσ⟩ := exists_perm_smul_set_eq (O := O) (O' := O') (by rw [hj, hj'])
    obtain ⟨x, y, hxy, hxy'⟩ := exists_swap_stab (by omega) h1' h2'
    exact exists_mem_alt_smul hσ (swap_smul_set hxy') (Equiv.Perm.sign_swap hxy)

  obtain ⟨R, hR, hRc⟩ := exists_reps_of_stabilizer φ hle Q hmove htrans t
  refine ⟨R, by simpa using hR, hRc.mono ?_⟩
  rintro M ⟨hM, ht, O, h1, h2, h3⟩
  refine ⟨hM, ht, ⟨O.ncard, ?_⟩, O, ⟨rfl, h1, h2⟩, h3⟩
  have : O.ncard ≤ n := by
    have := Set.ncard_le_ncard (Set.subset_univ O)
    simpa using this
  omega

end combin

section partition

variable {n : ℕ}

theorem nat_card_eq_mul_of_fibers {α β : Type*} [Finite α] [Finite β] (f : α → β) {k : ℕ}
    (h : ∀ b, Nat.card {x // f x = b} = k) : Nat.card α = Nat.card β * k := by
  classical
  haveI := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp [h, Nat.card_eq_fintype_card]

theorem exists_perm_of_fibers {α β β' : Type*} [Finite α] [Finite β] [Finite β'] (f : α → β)
    (f' : α → β') {k : ℕ} (hk : 0 < k) (h : ∀ b, Nat.card {x // f x = b} = k)
    (h' : ∀ b, Nat.card {x // f' x = b} = k) :
    ∃ (σ : Equiv.Perm α) (e : β ≃ β'), ∀ x, f' (σ x) = e (f x) := by
  have h1 := nat_card_eq_mul_of_fibers f h
  have h2 := nat_card_eq_mul_of_fibers f' h'
  have h3 : Nat.card β = Nat.card β' := Nat.eq_of_mul_eq_mul_right hk (h1.symm.trans h2)
  let e₀ : β ≃ β' := (Finite.equivFin β).trans ((finCongr h3).trans (Finite.equivFin β').symm)
  let e₁ : ∀ b, {x // f x = b} ≃ {x // f' x = e₀ b} := fun b =>
    (Finite.equivFin _).trans ((finCongr ((h b).trans (h' (e₀ b)).symm)).trans
      (Finite.equivFin _).symm)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongr e₀ e₁).trans
    (Equiv.sigmaFiberEquiv f')), e₀, fun x => ?_⟩
  exact (e₁ (f x) ⟨x, rfl⟩).2

theorem exists_perm_smul_partition_eq {α : Type*} [Finite α] {P P' : Set (Set α)}
    (hP : ∀ x, ∃! b, b ∈ P ∧ x ∈ b) (hP' : ∀ x, ∃! b, b ∈ P' ∧ x ∈ b)
    {k : ℕ} (hk : 0 < k) (hkP : ∀ b ∈ P, b.ncard = k) (hkP' : ∀ b ∈ P', b.ncard = k) :
    ∃ σ : Equiv.Perm α, σ • P = P' := by
  classical
  let f : α → P := fun x => ⟨Classical.choose (hP x).exists,
      (Classical.choose_spec (hP x).exists).1⟩
  let f' : α → P' :=
    fun x => ⟨Classical.choose (hP' x).exists, (Classical.choose_spec (hP' x).exists).1⟩
  have hf : ∀ x (b : P), x ∈ b.1 ↔ f x = b := by
    intro x b
    constructor
    · intro hx
      exact Subtype.ext ((hP x).unique (Classical.choose_spec (hP x).exists) ⟨b.2, hx⟩)
    · intro h
      rw [← h]
      exact (Classical.choose_spec (hP x).exists).2
  have hf' : ∀ x (b : P'), x ∈ b.1 ↔ f' x = b := by
    intro x b
    constructor
    · intro hx
      exact Subtype.ext ((hP' x).unique (Classical.choose_spec (hP' x).exists) ⟨b.2, hx⟩)
    · intro h
      rw [← h]
      exact (Classical.choose_spec (hP' x).exists).2
  have hfib : ∀ b : P, Nat.card {x // f x = b} = k := by
    intro b
    rw [← hkP b.1 b.2, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => (hf x b).symm))
  have hfib' : ∀ b : P', Nat.card {x // f' x = b} = k := by
    intro b
    rw [← hkP' b.1 b.2, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => (hf' x b).symm))
  haveI : Finite P := Finite.of_surjective f (fun b => by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := b.1) (by rw [hkP b.1 b.2]; omega)
    exact ⟨x, ((hf x b).mp hx)⟩)
  haveI : Finite P' := Finite.of_surjective f' (fun b => by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := b.1) (by rw [hkP' b.1 b.2]; omega)
    exact ⟨x, ((hf' x b).mp hx)⟩)
  obtain ⟨σ, e, hσ⟩ := exists_perm_of_fibers f f' hk hfib hfib'
  have key : ∀ b : P, σ • b.1 = (e b).1 := by
    intro b
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def, hf, hf']
    have := hσ (σ⁻¹ z)
    rw [show σ (σ⁻¹ z) = z from by simp] at this
    rw [this, e.apply_eq_iff_eq]
  refine ⟨σ, Set.ext fun c' => ⟨?_, fun hc' => ?_⟩⟩
  · rintro ⟨c, hc, rfl⟩
    have := key ⟨c, hc⟩
    change σ • c ∈ P'
    rw [this]
    exact (e ⟨c, hc⟩).2
  · refine ⟨(e.symm ⟨c', hc'⟩).1, (e.symm ⟨c', hc'⟩).2, ?_⟩
    change σ • (e.symm ⟨c', hc'⟩).1 = c'
    rw [key]
    simp

/-- `P` is a partition of `Fin n` into blocks of size `k`, `1 < k < n`. -/
def IsEqPartition (P : Set (Set (Fin n))) (k : ℕ) : Prop :=
  (∀ x, ∃! b, b ∈ P ∧ x ∈ b) ∧ (∀ b ∈ P, b.ncard = k) ∧ 2 ≤ k ∧ k < n

theorem IsEqPartition.exists_swap {P : Set (Set (Fin n))} {k : ℕ} (hP : IsEqPartition P k) :
    ∃ x y : Fin n, x ≠ y ∧ Equiv.swap x y • P = P := by
  obtain ⟨hP1, hP2, hk2, hkn⟩ := hP
  let x : Fin n := ⟨0, by omega⟩
  obtain ⟨b₀, ⟨hb₀, hxb₀⟩, huniq⟩ := hP1 x
  obtain ⟨y, hy, hyx⟩ := Set.exists_ne_of_one_lt_ncard (by rw [hP2 b₀ hb₀]; omega) x
  refine ⟨x, y, hyx.symm, ?_⟩
  have key : ∀ b ∈ P, Equiv.swap x y • b = b := by
    intro b hb
    by_cases hbb : b = b₀
    · subst hbb; exact swap_smul_set ⟨fun _ => hy, fun _ => hxb₀⟩
    · apply swap_smul_set
      have h1 : x ∉ b := fun h => hbb (huniq b ⟨hb, h⟩)
      have h2 : y ∉ b := fun h => hbb ((hP1 y).unique ⟨hb, h⟩ ⟨hb₀, hy⟩)
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  ext c
  constructor
  · rintro ⟨b, hb, rfl⟩
    change Equiv.swap x y • b ∈ P
    rw [key b hb]; exact hb
  · intro hc; exact ⟨c, hc, key c hc⟩

theorem IsEqPartition.not_alt_le (hn : 4 ≤ n) {P : Set (Set (Fin n))} {k : ℕ}
    (hP : IsEqPartition P k) :
    ¬ alternatingGroup (Fin n) ≤ MulAction.stabilizer (Equiv.Perm (Fin n)) P := by
  intro hle
  obtain ⟨hP1, hP2, hk2, hkn⟩ := hP
  let x : Fin n := ⟨0, by omega⟩
  obtain ⟨b₀, ⟨hb₀, hxb₀⟩, huniq⟩ := hP1 x
  obtain ⟨y, hy, hyx⟩ := Set.exists_ne_of_one_lt_ncard (by rw [hP2 b₀ hb₀]; omega) x
  have hz : ∃ z, z ∉ b₀ := by
    by_contra h
    have : b₀ = Set.univ := Set.eq_univ_of_forall (fun z => by by_contra hz; exact h ⟨z, hz⟩)
    have h2 := hP2 b₀ hb₀
    rw [this, Set.ncard_univ] at h2
    simp at h2
    omega
  obtain ⟨z, hzb⟩ := hz
  have hyz : y ≠ z := fun h => hzb (h ▸ hy)
  have hxz : x ≠ z := fun h => hzb (h ▸ hxb₀)
  obtain ⟨c, hc, hcy, hcx⟩ := exists_even_perm (a := y) (b := z) (e := x) hn hyz hyx.symm hxz
  have hcP : c • P = P := MulAction.mem_stabilizer_iff.mp (hle hc)
  have h1 : c • b₀ ∈ P := hcP ▸ Set.smul_mem_smul_set hb₀
  have h2 : c • b₀ = b₀ := (hP1 x).unique ⟨h1, ⟨x, hxb₀, hcx⟩⟩ ⟨hb₀, hxb₀⟩
  apply hzb
  rw [← h2]
  exact ⟨y, hy, hcy⟩

theorem partition_case {A : Type u} [Group A] (hn : 7 ≤ n) (φ : A →* Equiv.Perm (Fin n))
    (hle : alternatingGroup (Fin n) ≤ φ.range) (t : ℕ) :
    ∃ R : Set (Subgroup A), Nat.card R ≤ n ∧
      HasClassReps {M : Subgroup A | IsCoatom M ∧ M.index = t ∧
        ∃ (P : Set (Set (Fin n))) (k : ℕ), IsEqPartition P k ∧
          M.map φ ≤ MulAction.stabilizer _ P} R := by
  classical
  let Q : Fin n → Set (Set (Set (Fin n))) := fun j => {P | IsEqPartition P j.val}
  have hmove : ∀ j, ∀ P ∈ Q j, ¬ alternatingGroup (Fin n) ≤ MulAction.stabilizer _ P :=
    fun j P hP => IsEqPartition.not_alt_le (by omega) (show IsEqPartition P j.val from hP)
  have htrans : ∀ j, ∀ P ∈ Q j, ∀ P' ∈ Q j, ∃ σ ∈ alternatingGroup (Fin n), σ • P = P' := by
    intro j P hP P' hP'
    obtain ⟨σ, hσ⟩ := exists_perm_smul_partition_eq hP.1 hP'.1 (k := j.val)
      (by have := hP.2.2.1; omega) hP.2.1 hP'.2.1
    obtain ⟨x, y, hxy, hxy'⟩ := IsEqPartition.exists_swap (show IsEqPartition P' j.val from hP')
    exact exists_mem_alt_smul hσ hxy' (Equiv.Perm.sign_swap hxy)
  obtain ⟨R, hR, hRc⟩ := exists_reps_of_stabilizer φ hle Q hmove htrans t
  refine ⟨R, by simpa using hR, hRc.mono ?_⟩
  rintro M ⟨hM, ht, P, k, hPk, h3⟩
  exact ⟨hM, ht, ⟨k, hPk.2.2.2⟩, P, hPk, h3⟩

end partition

section extract

variable {n : ℕ}

theorem stab_of_orbit {H : Subgroup (Equiv.Perm (Fin n))} (x : Fin n) :
    H ≤ MulAction.stabilizer (Equiv.Perm (Fin n)) (MulAction.orbit H x) := by
  intro m hm
  rw [MulAction.mem_stabilizer_iff]
  exact MulAction.smul_orbit (⟨m, hm⟩ : H) x

theorem stab_of_blocks {H : Subgroup (Equiv.Perm (Fin n))} (B : Set (Fin n)) :
    H ≤ MulAction.stabilizer (Equiv.Perm (Fin n)) {b : Set (Fin n) | ∃ g : H, b = g • B} := by
  intro m hm
  rw [MulAction.mem_stabilizer_iff]
  have hsm : ∀ (g : H) (s : Set (Fin n)), (g : Equiv.Perm (Fin n)) • s = g • s := fun _ _ => rfl
  ext b
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨⟨m, hm⟩ * h, ?_⟩
    rw [mul_smul, ← hh]
    exact (smul_inv_smul m b).symm
  · rintro ⟨h, rfl⟩
    refine ⟨⟨m, hm⟩⁻¹ * h, ?_⟩
    rw [mul_smul]
    rfl

/-- A non-preprimitive subgroup of `Sym n` stabilizes a proper nonempty subset or a partition
into equal blocks of size `1 < k < n`. -/
theorem exists_structure_of_not_preprimitive (H : Subgroup (Equiv.Perm (Fin n)))
    (h : ¬ MulAction.IsPreprimitive H (Fin n)) :
    (∃ O : Set (Fin n), O.Nonempty ∧ Oᶜ.Nonempty ∧ H ≤ MulAction.stabilizer _ O) ∨
    (∃ (P : Set (Set (Fin n))) (k : ℕ), IsEqPartition P k ∧ H ≤ MulAction.stabilizer _ P) := by
  by_cases hpt : MulAction.IsPretransitive H (Fin n)
  · right
    have : ∃ B : Set (Fin n), MulAction.IsBlock H B ∧ ¬ MulAction.IsTrivialBlock B := by
      by_contra hc
      apply h
      refine { toIsPretransitive := hpt, isTrivialBlock_of_isBlock := ?_ }
      intro B hB
      by_contra hB'
      exact hc ⟨B, hB, hB'⟩
    obtain ⟨B, hB, hnt⟩ := this
    rw [MulAction.IsTrivialBlock, not_or] at hnt
    obtain ⟨hns, hnu⟩ := hnt
    obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hns
    refine ⟨{b | ∃ g : H, b = g • B}, B.ncard, ⟨?_, ?_, ?_, ?_⟩, stab_of_blocks B⟩
    · intro x
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H a x
      refine ⟨g • B, ⟨⟨g, rfl⟩, ⟨a, ha, hg⟩⟩, ?_⟩
      rintro b ⟨⟨g', rfl⟩, hxb⟩
      exact (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.mp hB ⟨x, hxb, ⟨a, ha, hg⟩⟩)
    · rintro _ ⟨g, rfl⟩
      exact Set.ncard_smul_set g B
    · exact (Set.one_lt_ncard_iff).mpr ⟨a, b, ha, hb, hab⟩
    · have := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hnu)
      simpa using this
  · left
    obtain ⟨x, y, hxy⟩ : ∃ x y : Fin n, ∀ g : H, g • x ≠ y := by
      by_contra hc
      apply hpt
      refine ⟨fun x y => ?_⟩
      by_contra hc'
      exact hc ⟨x, y, fun g hg => hc' ⟨g, hg⟩⟩
    refine ⟨MulAction.orbit H x, ⟨x, MulAction.mem_orbit_self x⟩, ⟨y, fun hy => ?_⟩,
      stab_of_orbit x⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hy
    exact hxy g hg

end extract

end NikolovSegal.MS
