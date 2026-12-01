module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Defs
public import Mathlib.Data.Finite.Perm
public import Mathlib.Tactic.NormNum
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Mann–Shalev growth: elementary reductions (all CFSG-free)

* classes → members: a conjugacy class of `M` of index `t` has `≤ t` members;
* `log₂ |S| ≤ t²` for a maximal supplement of index `t` (`S` embeds in `Sym(S/(M ∩ S))`);
* finite socles: `|A| ≤ |Aut S|`, hence `≤ 2^|A| ≤ t^|A|` subgroups.
-/

@[expose] public section

namespace NikolovSegal.MS

open NikolovSegal.RelComm

universe u

/-- A conjugacy class of a subgroup of index `t` has at most `t` members. -/
theorem card_fam_le_of_classReps {A : Type u} [Group A] [Finite A] (S : Subgroup A) (t : ℕ)
    (R : Set (Subgroup A)) (hR : HasClassReps (Fam S t) R) :
    Nat.card (Fam S t) ≤ t * Nat.card R := by
  classical
  haveI : Finite (Subgroup A) := Finite.of_injective (fun H : Subgroup A => (H : Set A))
    SetLike.coe_injective
  set R' : Set (Subgroup A) := {r | r ∈ R ∧ r.index = t} with hR'
  have hsub : R' ⊆ R := fun r hr => hr.1
  have hconj : ∀ (r : Subgroup A) (g h : A), h ∈ r →
      r.map (MulAut.conj (g * h)).toMonoidHom = r.map (MulAut.conj g).toMonoidHom := by
    intro r g h hh
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨h * y * h⁻¹, r.mul_mem (r.mul_mem hh hy) (r.inv_mem hh), by simp [mul_assoc]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨h⁻¹ * y * h, r.mul_mem (r.mul_mem (r.inv_mem hh) hy) hh, by simp [mul_assoc]⟩
  haveI : Finite R' := (Set.toFinite R')
  haveI := Fintype.ofFinite R'
  let F : (Σ r : R', A ⧸ r.1) → Subgroup A :=
    fun p => p.1.1.map (MulAut.conj p.2.out).toMonoidHom
  have hcov : Fam S t ⊆ Set.range F := by
    intro M hM
    obtain ⟨r, hrR, g, hg⟩ := hR M hM
    have hidx : r.index = t := by
      rw [← hM.2.2, ← hg]
      exact (Subgroup.index_map_equiv r (MulAut.conj g)).symm
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul r g
    refine ⟨⟨⟨r, hrR, hidx⟩, (g : A ⧸ r)⟩, ?_⟩
    show r.map (MulAut.conj (Quotient.out (g : A ⧸ r))).toMonoidHom = M
    rw [show Quotient.out (g : A ⧸ r) = g * h from hh, hconj r g h h.2, hg]
  have h1 : Nat.card (Fam S t) ≤ Nat.card (Σ r : R', A ⧸ r.1) :=
    (Nat.card_mono (Set.toFinite _) hcov).trans (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := F)))
  rw [Nat.card_sigma] at h1
  have h2 : ∀ r : R', Nat.card (A ⧸ r.1) = t := fun r => r.2.2
  simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  have h3 : Nat.card R' ≤ Nat.card R := Nat.card_mono (Set.toFinite _) hsub
  calc Nat.card (Fam S t) ≤ Fintype.card R' * t := h1
    _ = t * Nat.card R' := by rw [mul_comm, Nat.card_eq_fintype_card]
    _ ≤ t * Nat.card R := Nat.mul_le_mul_left _ h3

/-- Classes bound ⇒ count bound. -/
theorem socleCountBound_of_classBoundT {C : ℕ} {S : Type u} [Group S] (h : ClassBoundT C S) :
    SocleCountBound (C + 1) S := by
  intro A _ _ S' hS hiso t
  obtain ⟨R, hR, hRc⟩ := h A S' hS hiso t
  calc Nat.card (Fam S' t) ≤ t * Nat.card R := card_fam_le_of_classReps S' t R hRc
    _ ≤ t * t ^ C := Nat.mul_le_mul_left _ hR
    _ = t ^ (C + 1) := (pow_succ' t C).symm

/-- Core estimate: a coatom `M` supplementing a simple non-trivial `S'` has `log₂ |S'| + 1 ≤ [A:M]³`. -/
theorem log_card_add_one_le_index_pow {A : Type u} [Group A] [Finite A] {S' : Subgroup A}
    (hS : IsSimpleGroup S') {M : Subgroup A} (hMc : IsCoatom M) (hMsup : M ⊔ S' = ⊤) :
    Nat.log 2 (Nat.card S') + 1 ≤ M.index ^ 3 := by
  classical
  let φ : S' →* Equiv.Perm (A ⧸ M) := MulAction.toPermHom S' (A ⧸ M)
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases hS.eq_bot_or_eq_top_of_normal φ.ker with h | h
    · exact h
    · exfalso
      have hle : S' ≤ M := by
        intro s hs
        have hk : (⟨s, hs⟩ : S') ∈ φ.ker := by rw [h]; trivial
        have := congrArg (fun f : Equiv.Perm (A ⧸ M) => f ((1 : A) : A ⧸ M)) hk
        simpa [φ, MulAction.toPermHom, QuotientGroup.eq] using this
      rw [sup_eq_left.mpr hle] at hMsup
      exact hMc.1 hMsup
  have ht : 2 ≤ M.index := by
    have h1 : M.index ≠ 1 := fun h => hMc.1 (Subgroup.index_eq_one.mp h)
    have h0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  set t := M.index with htdef
  have hcardQ : Nat.card (A ⧸ M) = t := rfl
  have h1 : Nat.card S' ≤ t ^ t := by
    calc Nat.card S' ≤ Nat.card (Equiv.Perm (A ⧸ M)) := Nat.card_le_card_of_injective _ hinj
      _ = t.factorial := by
        rw [Nat.card_perm, hcardQ]
      _ ≤ t ^ t := Nat.factorial_le_pow t
  have h2 : Nat.card S' < 2 ^ (t * t) := by
    calc Nat.card S' ≤ t ^ t := h1
      _ < (2 ^ t) ^ t := Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by omega)
      _ = 2 ^ (t * t) := (pow_mul 2 t t).symm
  have h3 : Nat.log 2 (Nat.card S') < t * t := Nat.log_lt_of_lt_pow Nat.card_pos.ne' h2
  have h4 : t ^ 3 = t * t * t := by rw [pow_succ, pow_two]
  have h5 : t * t * 2 ≤ t * t * t := Nat.mul_le_mul_left _ ht
  have h6 : t * t ≤ t * t * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
  rw [h4]
  exact h3.trans_le (h6.trans h5)

/-- A maximal supplement `M` of index `t` has `t ≥ 2`, `M ∩ S` of index `t` in `S`, and `S`
acts faithfully on `S/(M∩S)`, so `|S| ≤ t! ≤ t ^ t`; hence `(log₂ |S| + 1) ≤ t ^ 3`. -/
theorem classBoundT_of_classBoundLog {C₀ : ℕ} {S : Type u} [Group S] (h : ClassBoundLog C₀ S) :
    ClassBoundT (3 * C₀) S := by
  intro A _ _ S' hS hiso t
  obtain ⟨R, hR, hRc⟩ := h A S' hS hiso
  obtain ⟨e⟩ := hiso
  have hcard : Nat.card S' = Nat.card S := Nat.card_congr e.toEquiv
  by_cases hF : (Fam S' t).Nonempty
  · obtain ⟨M, hMc, hMsup, hMt⟩ := hF
    have hlog := log_card_add_one_le_index_pow hS.2.1 hMc hMsup
    rw [hcard, hMt] at hlog
    refine ⟨R, hR.trans ?_, fun N hN => hRc N ⟨hN.1, hN.2.1⟩⟩
    calc (Nat.log 2 (Nat.card S) + 1) ^ C₀ ≤ (t ^ 3) ^ C₀ := Nat.pow_le_pow_left hlog _
      _ = t ^ (3 * C₀) := (pow_mul t 3 C₀).symm
  · refine ⟨∅, by simp, fun N hN => absurd ⟨N, hN⟩ hF⟩

/-- For an almost simple `A` with socle `S'`: `A` embeds into `Aut S'` (conjugation). -/
theorem card_le_card_mulAut_of_isASSocle {A : Type u} [Group A] [Finite A] {S : Subgroup A}
    (hS : IsASSocle S) : Nat.card A ≤ Nat.card (MulAut S) := by
  haveI : S.Normal := hS.1
  haveI : Finite (MulAut S) := Finite.of_injective (fun f : MulAut S => (f : S → S))
    DFunLike.coe_injective
  refine Nat.card_le_card_of_injective (MulAut.conjNormal (H := S)) ?_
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

/-- A bound on `|A|` bounds the count: at most `2 ^ |A|` subgroups, and `t ≥ 2` for a coatom. -/
theorem socleCountBound_of_card_le {B : ℕ} {S : Type u} [Group S]
    (h : ∀ (A : Type u) [Group A] [Finite A] (S' : Subgroup A), IsASSocle S' →
      Nonempty (S' ≃* S) → Nat.card A ≤ B) : SocleCountBound B S := by
  intro A _ _ S' hS hiso t
  have hA := h A S' hS hiso
  by_cases ht : 2 ≤ t
  · classical
    haveI : Finite (Subgroup A) := Finite.of_injective (fun H : Subgroup A => (H : Set A))
      SetLike.coe_injective
    haveI := Fintype.ofFinite A
    have h1 : Nat.card (Fam S' t) ≤ Nat.card (Set A) :=
      Nat.card_le_card_of_injective (fun M : Fam S' t => (M.1 : Set A))
        (fun a b hab => Subtype.ext (SetLike.coe_injective hab))
    rw [Nat.card_eq_fintype_card (α := Set A), Fintype.card_set, ← Nat.card_eq_fintype_card] at h1
    exact h1.trans ((Nat.pow_le_pow_left ht _).trans (Nat.pow_le_pow_right (by omega) hA))
  · have : Fam S' t = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun M hM => ?_
      obtain ⟨hc, -, hi⟩ := hM
      rcases Nat.lt_or_ge t 1 with h0 | h0
      · have : t = 0 := by omega
        subst this
        exact Subgroup.index_ne_zero_of_finite hi
      · have : t = 1 := by omega
        subst this
        exact hc.1 (Subgroup.index_eq_one.mp hi)
    rw [this]
    simp

/-- The count bound is monotone in the exponent. -/
theorem SocleCountBound.mono {C C' : ℕ} {S : Type u} [Group S] (h : SocleCountBound C S)
    (hCC : C ≤ C') : SocleCountBound C' S := by
  intro A _ _ S' hS hiso t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · -- `Fam S' 0 = ∅` in a finite group
    have : Fam S' 0 = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun M hM => ?_
      exact Subgroup.index_ne_zero_of_finite hM.2.2
    rw [this]
    simp
  · exact (h A S' hS hiso t).trans (Nat.pow_le_pow_right ht hCC)

/-- The logarithmic class bound is monotone in the exponent. -/
theorem ClassBoundLog.mono {C C' : ℕ} {S : Type u} [Group S] (h : ClassBoundLog C S)
    (hCC : C ≤ C') : ClassBoundLog C' S := by
  intro A _ _ S' hS hiso
  obtain ⟨R, hR, hRc⟩ := h A S' hS hiso
  exact ⟨R, hR.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hCC), hRc⟩

/-- The count bound transfers along isomorphisms. -/
theorem SocleCountBound.of_mulEquiv {C : ℕ} {S T : Type u} [Group S] [Group T] (e : S ≃* T)
    (h : SocleCountBound C S) : SocleCountBound C T :=
  fun A _ _ S' hS ⟨f⟩ t => h A S' hS ⟨f.trans e.symm⟩ t

end NikolovSegal.MS
