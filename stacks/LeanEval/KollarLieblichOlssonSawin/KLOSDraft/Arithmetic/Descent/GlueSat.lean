module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.QuotientGroup.Basic

set_option maxSynthPendingDepth 3

/-!
# Saturation of a subgroup of a finitely generated abelian group

For `S ≤ Q` with `Q` finitely generated, the saturation `S' = {z | ∃ n > 0, n • z ∈ S}` has a
uniform exponent (`n₀ • S' ≤ S`) and `Q ⧸ S'` is finitely generated and torsion free.  Used to pass from
the numerical-class group `Q` to `Q' = Q / sat(Ψ(π^*Pic U_K))` in the Shioda–Tate assembly.
-/

@[expose] public noncomputable section

namespace KLOS.Descent.Glue

/-- The saturation of `S`: the elements having a positive multiple in `S`. -/
def satSubgroup {Q : Type*} [AddCommGroup Q] (S : AddSubgroup Q) : AddSubgroup Q where
  carrier := {z | ∃ n : ℕ, 0 < n ∧ n • z ∈ S}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have e1 : (m * n) • a = n • (m • a) := by rw [mul_comm, mul_smul]
    have e2 : (m * n) • b = m • (n • b) := mul_smul _ _ _
    rw [smul_add, e1, e2]
    exact S.add_mem (S.nsmul_mem ha n) (S.nsmul_mem hb m)
  neg_mem' := by
    rintro a ⟨m, hm, ha⟩
    exact ⟨m, hm, by rw [smul_neg]; exact S.neg_mem ha⟩

theorem le_satSubgroup {Q : Type*} [AddCommGroup Q] (S : AddSubgroup Q) : S ≤ satSubgroup S :=
  fun z hz => ⟨1, one_pos, by simpa using hz⟩

theorem noZeroSMulDivisors_quot_sat {Q : Type*} [AddCommGroup Q] (S : AddSubgroup Q) :
    NoZeroSMulDivisors ℤ (Q ⧸ satSubgroup S) := by
  refine ⟨fun {n x} h => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl rfl
  right
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨m, hm, hmz⟩ := h
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨m * n.natAbs, Nat.mul_pos hm (Int.natAbs_pos.2 hn), ?_⟩
    have hmz' : m • (n • z) ∈ S := by simpa using hmz
    rw [mul_smul]
    rcases Int.eq_nat_or_neg n with ⟨a, rfl | rfl⟩
    · simpa [Int.natAbs_natCast] using hmz'
    · have : m • ((-(a : ℤ)) • z) = -(m • (a • z)) := by simp
      rw [this] at hmz'
      simpa [Int.natAbs_neg, Int.natAbs_natCast] using S.neg_mem hmz'

theorem exists_uniform_sat {Q : Type*} [AddCommGroup Q] [AddGroup.FG Q] (S : AddSubgroup Q) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ z ∈ satSubgroup S, n₀ • z ∈ S := by
  haveI : Module.Finite ℤ Q := Module.Finite.iff_addGroup_fg.2 inferInstance
  haveI : IsNoetherian ℤ Q := isNoetherian_of_isNoetherianRing_of_finite ℤ Q
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (satSubgroup S).toIntSubmodule
  have hmem : ∀ z ∈ t, ∃ n : ℕ, 0 < n ∧ n • z ∈ S := fun z hz => by
    have : z ∈ (satSubgroup S).toIntSubmodule := ht ▸ Submodule.subset_span hz
    exact this
  choose! n hn hnS using hmem
  refine ⟨∏ z ∈ t, n z, Finset.prod_pos hn, ?_⟩
  intro z hz
  have hz' : z ∈ Submodule.span ℤ (t : Set Q) := by
    rw [ht]; exact hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
  · intro x hx
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n hx
    rw [hc, mul_comm, mul_smul]
    exact S.nsmul_mem (hnS x hx) c
  · simp
  · intro x y _ _ hx hy
    rw [smul_add]; exact S.add_mem hx hy
  · intro a x _ hx
    rw [smul_comm]
    exact (by simpa using S.zsmul_mem hx a)

end KLOS.Descent.Glue

end
