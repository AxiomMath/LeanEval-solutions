module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Reduction
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.AltNonprim
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.AltPrim
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Count
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.AutAlternating

/-!
# Mann–Shalev growth: alternating socles (deep leaf, CFSG for the primitive case)
-/

@[expose] public section

namespace NikolovSegal.MS

open NikolovSegal.RelComm

universe u

/-- A bound on `|A|` bounds the number of classes (take `R` = the family itself). -/
theorem classBoundT_of_card_le {B : ℕ} {S : Type u} [Group S]
    (h : ∀ (A : Type u) [Group A] [Finite A] (S' : Subgroup A), IsASSocle S' →
      Nonempty (S' ≃* S) → Nat.card A ≤ B) : ClassBoundT B S := by
  intro A _ _ S' hS hiso t
  refine ⟨Fam S' t, socleCountBound_of_card_le h A S' hS hiso t, fun M hM => ⟨M, hM, 1, ?_⟩⟩
  ext x
  simp

/-- The `t`-class bound is monotone in the exponent. -/
theorem ClassBoundT.mono {C C' : ℕ} {S : Type u} [Group S] (h : ClassBoundT C S)
    (hCC : C ≤ C') : ClassBoundT C' S := by
  intro A _ _ S' hS hiso t
  obtain ⟨R, hR, hRc⟩ := h A S' hS hiso t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨∅, by simp, fun M hM => ?_⟩
    exact absurd hM.2.2 (Subgroup.index_ne_zero_of_finite)
  · exact ⟨R, hR.trans (Nat.pow_le_pow_right ht hCC), hRc⟩

/-- **Leaf (Aut(Alt n) = Sym n).**  For `n ≥ 7`, an almost simple group `A` with socle
`S ≅ Alt n` embeds into `Sym n` with the socle mapping onto `Alt n`.  (An automorphism of
`Alt n`, `n ≠ 6`, is induced by conjugation in `Sym n`: it preserves the class of 3-cycles, e.g. as
the class of order-3 elements with the largest centralizer; then `A → Aut S ≅ Sym n` is injective
because the centralizer of `S` is trivial.) -/
theorem exists_perm_embedding {n : ℕ} (hn : 7 ≤ n) {A : Type u} [Group A] [Finite A]
    {S : Subgroup A} (hS : IsASSocle S) (e : S ≃* alternatingGroup (Fin n)) :
    ∃ φ : A →* Equiv.Perm (Fin n), Function.Injective φ ∧
      S.map φ = alternatingGroup (Fin n) := by
  haveI : S.Normal := hS.1
  have hn5 : 5 ≤ n := by omega
  have hn6 : n ≠ 6 := by omega
  let c : Equiv.Perm (Fin n) ≃* MulAut (alternatingGroup (Fin n)) :=
    MulEquiv.ofBijective (MulAut.conjNormal (H := alternatingGroup (Fin n)))
      (CFSG.GroupTheory.AutAlternating.aut_alternatingGroup_bijective_conj n hn5 hn6)
  have hinj : Function.Injective (MulAut.conjNormal (H := S)) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have : g ∈ Subgroup.centralizer (S : Set A) := by
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      have := congrArg (fun f : MulAut S => (f ⟨h, hh⟩ : A)) hg
      simp [MulAut.conjNormal_apply] at this
      rw [mul_inv_eq_iff_eq_mul] at this
      exact this.symm
    rw [hS.2.2.2] at this
    simpa using this
  let φ : A →* Equiv.Perm (Fin n) :=
    (c.symm : MulAut (alternatingGroup (Fin n)) →* _).comp
      ((MulAut.congr e : MulAut S →* _).comp (MulAut.conjNormal (H := S)))
  have hφ : Function.Injective φ :=
    c.symm.injective.comp ((MulAut.congr e).injective.comp hinj)
  have hs : ∀ s : S, φ (s : A) = ((e s : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) := by
    intro s
    have key : MulAut.congr e (MulAut.conjNormal (H := S) (s : A)) =
        c ((e s : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) := by
      refine MulEquiv.ext fun x => Subtype.ext ?_
      have h : MulAut.conjNormal (H := S) (s : A) = MulAut.conj s := by
        ext y; simp [MulAut.conjNormal_apply]
      simp only [c, MulEquiv.ofBijective_apply, MulAut.conjNormal_apply, MulAut.congr_apply, h,
        MulAut.conj_apply, MulEquiv.trans_apply, map_mul, map_inv, MulEquiv.apply_symm_apply, Subgroup.coe_mul,
        Subgroup.coe_inv]
    show c.symm (MulAut.congr e (MulAut.conjNormal (H := S) (s : A))) = _
    rw [key, MulEquiv.symm_apply_apply]
  refine ⟨φ, hφ, ?_⟩
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [show a = ((⟨a, ha⟩ : S) : A) from rfl, hs]
    exact (e ⟨a, ha⟩).2
  · intro hg
    refine ⟨((e.symm ⟨g, hg⟩ : S) : A), (e.symm ⟨g, hg⟩).2, ?_⟩
    rw [hs]
    simp

/-- **Sub-leaf (non-primitive maximal subgroups).**  Let `A` act faithfully on `Fin n` with image
`⊇ Alt n`, `n ≥ 7`.  The maximal subgroups of `A` of index `t` whose image is not primitive on
`Fin n` lie in `≤ t ^ 2` conjugacy classes.  (Such an `M` is the stabilizer of a `k`-subset
(`≤ n/2` classes) or of a partition into blocks of equal size (`≤ n` classes); and `t ≥ n`
since proper subgroups of `Alt n`, `n ≥ 5`, have index `≥ n`.) -/
theorem classBound_perm_nonprimitive {n : ℕ} (hn : 7 ≤ n) (A : Type u) [Group A] [Finite A]
    (φ : A →* Equiv.Perm (Fin n)) (hφ : Function.Injective φ)
    (hle : alternatingGroup (Fin n) ≤ φ.range) (t : ℕ) :
    ∃ R : Set (Subgroup A), Nat.card R ≤ t ^ 2 ∧
      HasClassReps {M : Subgroup A | IsCoatom M ∧ M.index = t ∧
        ¬ MulAction.IsPreprimitive (M.map φ) (Fin n)} R := by
  classical
  by_cases hF : ∃ M : Subgroup A, IsCoatom M ∧ M.index = t ∧
      ¬ MulAction.IsPreprimitive (M.map φ) (Fin n)
  swap
  · exact ⟨∅, by simp, fun M hM => absurd ⟨M, hM⟩ hF⟩
  obtain ⟨M₀, hM₀, ht, hp⟩ := hF
  have hnt : n ≤ t := by
    have : ¬ alternatingGroup (Fin n) ≤ M₀.map φ := by
      intro hal
      rcases exists_structure_of_not_preprimitive _ hp with ⟨O, h1, h2, hs⟩ | ⟨P, k, hP, hs⟩
      · exact not_alt_le_stab_set (by omega) h1 h2 (hal.trans hs)
      · exact hP.not_alt_le (by omega) (hal.trans hs)
    rw [← ht]
    exact le_index_of_not_alt_le (by omega) φ hφ hle M₀ this
  obtain ⟨R₁, h₁, hc₁⟩ := subset_case hn φ hle t
  obtain ⟨R₂, h₂, hc₂⟩ := partition_case hn φ hle t
  refine ⟨R₁ ∪ R₂, ?_, fun M hM => ?_⟩
  · have hu : Nat.card ↥(R₁ ∪ R₂) ≤ Nat.card R₁ + Nat.card R₂ := by
      simpa only [← Nat.card_coe_set_eq] using Set.ncard_union_le R₁ R₂
    have : n * n ≤ t * t := Nat.mul_le_mul hnt hnt
    nlinarith
  · rcases exists_structure_of_not_preprimitive _ hM.2.2 with ⟨O, h1, h2, hs⟩ | ⟨P, k, hP, hs⟩
    · obtain ⟨r, hr, g, hg⟩ := hc₁ M ⟨hM.1, hM.2.1, O, h1, h2, hs⟩
      exact ⟨r, Or.inl hr, g, hg⟩
    · obtain ⟨r, hr, g, hg⟩ := hc₂ M ⟨hM.1, hM.2.1, P, k, hP, hs⟩
      exact ⟨r, Or.inr hr, g, hg⟩

/-- **Sub-leaf (primitive maximal subgroups; CFSG).**  Same setting.  The maximal subgroups of `A`
of index `t` whose image is primitive on `Fin n` lie in `≤ t ^ C` conjugacy classes, for `n ≥ N₀`.
Proof: a primitive subgroup of `Sym n` not containing `Alt n` has order `< 4^n` (Praeger–Saxl),
so `t ≥ n!/(2·4^n) ≥ √(n!)`; the number of `Sym n`-classes of primitive subgroups is
`≤ n^{c log² n} ≤ (n!)^{C₁}` (Pyber, Maróti; CFSG); `A`-classes are at most twice the
`Sym n`-classes. -/
theorem classBound_perm_primitive (hgen : NikolovSegal.BoundedGenSimple.{0}) : ∃ N₀ C : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ (A : Type u) [Group A] [Finite A]
    (φ : A →* Equiv.Perm (Fin n)), Function.Injective φ → alternatingGroup (Fin n) ≤ φ.range →
    ∀ t : ℕ, ∃ R : Set (Subgroup A), Nat.card R ≤ t ^ C ∧
      HasClassReps {M : Subgroup A | IsCoatom M ∧ M.index = t ∧
        MulAction.IsPreprimitive (M.map φ) (Fin n)} R := by
  obtain ⟨C₁, hc⟩ := ONS.primMax_class_count hgen
  exact classBound_perm_primitive_of_max_leaves hc

/-- **Leaf (maximal subgroups of `Alt n`/`Sym n`, `t`-form).**  Let `A` be a finite group acting
faithfully on `Fin n` (`n` large) with image containing `Alt n` (so `A ≅ Alt n` or `Sym n`).  Then
the maximal subgroups of index `t` lie in `≤ t ^ C` conjugacy classes.
Proof: a maximal subgroup is the `A`-stabilizer of a `k`-subset (`≤ n/2` classes), of a partition
into blocks of equal size (`≤ n` classes), or is primitive (and `≠ Alt n`).  A primitive group has
order `< 4^n` (Praeger–Saxl) so `t ≥ n!/(2·4^n) ≥ √(n!)`, while the number of conjugacy
classes of primitive subgroups of `Sym n` is `≤ n^{c log² n} ≤ (n!)^{C₁}` (Pyber, Maróti;
CFSG); `A`-classes are at most twice the `Sym n`-classes. -/
theorem classBoundT_perm (hgen : NikolovSegal.BoundedGenSimple.{0}) : ∃ N₀ C : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ (A : Type u) [Group A] [Finite A]
    (φ : A →* Equiv.Perm (Fin n)), Function.Injective φ → alternatingGroup (Fin n) ≤ φ.range →
    ∀ t : ℕ, ∃ R : Set (Subgroup A), Nat.card R ≤ t ^ C ∧
      HasClassReps {M : Subgroup A | IsCoatom M ∧ M.index = t} R := by
  obtain ⟨N₁, C₁, hP⟩ := classBound_perm_primitive.{u} hgen
  refine ⟨max N₁ 7, max C₁ 2 + 1, fun n hn A _ _ φ hφ hle t => ?_⟩
  have h7 : 7 ≤ n := le_trans (le_max_right _ _) hn
  have h1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  by_cases ht : t ≤ 1
  · refine ⟨∅, by simp, fun M hM => ?_⟩
    exfalso
    have h0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have e := hM.2
    have : M.index = 1 := by omega
    exact hM.1.1 (Subgroup.index_eq_one.mp this)
  replace ht : 2 ≤ t := by omega
  obtain ⟨R₁, h₁, hc₁⟩ := classBound_perm_nonprimitive h7 A φ hφ hle t
  obtain ⟨R₂, h₂, hc₂⟩ := hP n h1 A φ hφ hle t
  refine ⟨R₁ ∪ R₂, ?_, fun M hM => ?_⟩
  · have hu : Nat.card ↥(R₁ ∪ R₂) ≤ Nat.card R₁ + Nat.card R₂ := by simpa only [← Nat.card_coe_set_eq] using Set.ncard_union_le R₁ R₂
    have a1 : t ^ 2 ≤ t ^ (max C₁ 2) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have a2 : t ^ C₁ ≤ t ^ (max C₁ 2) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have : t ^ (max C₁ 2 + 1) = t ^ (max C₁ 2) * t := pow_succ _ _
    nlinarith
  · by_cases hp : MulAction.IsPreprimitive (M.map φ) (Fin n)
    · obtain ⟨r, hr, g, hg⟩ := hc₂ M ⟨hM.1, hM.2, hp⟩
      exact ⟨r, Or.inr hr, g, hg⟩
    · obtain ⟨r, hr, g, hg⟩ := hc₁ M ⟨hM.1, hM.2, hp⟩
      exact ⟨r, Or.inl hr, g, hg⟩

/-- Alternating socles, large degree: reduction to `classBoundT_perm`. -/
theorem classBoundT_alt_large {N₀ C : ℕ}
    (hC : ∀ n : ℕ, N₀ ≤ n → ∀ (A : Type u) [Group A] [Finite A]
      (φ : A →* Equiv.Perm (Fin n)), Function.Injective φ → alternatingGroup (Fin n) ≤ φ.range →
      ∀ t : ℕ, ∃ R : Set (Subgroup A), Nat.card R ≤ t ^ C ∧
        HasClassReps {M : Subgroup A | IsCoatom M ∧ M.index = t} R)
    {n : ℕ} (hn : max N₀ 7 ≤ n) : ClassBoundT C (ULift.{u} (alternatingGroup (Fin n))) := by
  intro A _ _ S' hS hiso t
  obtain ⟨e⟩ := hiso
  obtain ⟨φ, hφ, hφS⟩ := exists_perm_embedding (le_trans (le_max_right _ _) hn) hS
    (e.trans MulEquiv.ulift)
  have hle : alternatingGroup (Fin n) ≤ φ.range := by
    rw [← hφS]; exact Subgroup.map_le_range _ _
  obtain ⟨R, hR, hRc⟩ := hC n (le_trans (le_max_left _ _) hn) A φ hφ hle t
  exact ⟨R, hR, fun M hM => hRc M ⟨hM.1, hM.2.2⟩⟩

/-- **Alternating socles.** For `A` almost simple with socle `≅ Alt n` (`n ≥ 5`; so `A = Alt n`,
`Sym n`, or one of the `n = 6` extensions), the maximal supplements of index `t` lie in at most
`t ^ C` conjugacy classes.  Proof: intransitive (`⌊n/2⌋` classes) and imprimitive (`≤ n` classes)
maximal subgroups; primitive ones: `|M| ≤ n^{1+log n}` (Praeger–Saxl / Babai / Maróti) so
`t ≥ n!/n^{1+log n}`, while the number of classes of primitive groups of degree `n` is
`≤ n^{c log² n}` (Pyber, Maróti); `n = 6` is a finite check. -/
theorem classBoundT_alt (hgen : NikolovSegal.BoundedGenSimple.{0}) : ∃ C : ℕ, ∀ n : ℕ, 5 ≤ n →
    ClassBoundT C (ULift.{u} (alternatingGroup (Fin n))) := by
  obtain ⟨N₀, C₂, hC⟩ := classBoundT_perm.{u} hgen
  set N := max N₀ 7 with hN
  set C₁ : ℕ := (Finset.range N).sup
    (fun n => Nat.card (MulAut (alternatingGroup (Fin n)))) with hC₁
  refine ⟨max C₁ C₂, fun n _ => ?_⟩
  by_cases hn : N ≤ n
  · exact (classBoundT_alt_large hC hn).mono (le_max_right _ _)
  · have hlt : n < N := not_le.mp hn
    refine (classBoundT_of_card_le (B := Nat.card (MulAut (alternatingGroup (Fin n)))) ?_).mono ?_
    · intro A _ _ S' hS hiso
      obtain ⟨e⟩ := hiso
      calc Nat.card A ≤ Nat.card (MulAut S') := card_le_card_mulAut_of_isASSocle hS
        _ = Nat.card (MulAut (alternatingGroup (Fin n))) :=
          Nat.card_congr (MulAut.congr (e.trans MulEquiv.ulift)).toEquiv
    · exact (Finset.le_sup (f := fun n => Nat.card (MulAut (alternatingGroup (Fin n))))
        (Finset.mem_range.mpr hlt)).trans (le_max_left _ _)

end NikolovSegal.MS
