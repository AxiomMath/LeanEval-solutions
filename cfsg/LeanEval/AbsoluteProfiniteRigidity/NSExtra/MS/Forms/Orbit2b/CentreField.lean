module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.RedComm
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b.Core

/-!
# O2b: the centres in `ctr2b P` are finite fields

BLUEPRINT-MSForms.md §3, node O2b.  A centre `C ∈ ctr2b P` is `commCenter H` for a semisimple `H`
with no nontrivial central idempotent and non-scalar; it is commutative, reduced and finite
(`commCenter_isRedComm`).  A power of any nonzero element is a nontrivial idempotent unless it is
`1`, which forces invertibility inside `C` (finite reduced commutative ring without nontrivial
idempotents is a finite field, Wedderburn / Artinian reduced local ring).

## Main results
* `ctr2b_inv`: every nonzero `X ∈ C` has an inverse `Y ∈ C`.
* `ctr2b_field_model`: `C` is `K`-algebra isomorphic to an abstract finite field `E`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- Nonzero elements of a centre in `ctr2b P` are invertible in the centre. -/
theorem ctr2b_inv {P : Subgroup (GL ι K)} {C : Subalgebra K (Matrix ι ι K)} (hC : C ∈ ctr2b P)
    {X : Matrix ι ι K} (hX : X ∈ C) (h0 : X ≠ 0) : ∃ Y ∈ C, Y * X = 1 := by
  obtain ⟨H, hHP, hss, hid, hsc, rfl⟩ := hC
  have hred := commCenter_isRedComm hss
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1
    (not_injective_infinite_finite (fun n : ℕ => X ^ n))
  -- `X ^ a' = X ^ (a' + n)` for some `n > 0` and all `a' ≥ a`
  obtain ⟨a, n, hn, hshift⟩ : ∃ a n : ℕ, 0 < n ∧ X ^ a = X ^ (a + n) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b - a, by omega, by simpa [show a + (b - a) = b by omega] using hab⟩
    · exact ⟨b, a - b, by omega, by simpa [show b + (a - b) = a by omega] using hab.symm⟩
  have h1 : ∀ k, a ≤ k → X ^ k = X ^ (k + n) := by
    intro k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show a + t + n = (a + n) + t by ring, pow_add X a t, pow_add X (a + n) t, ← hshift]
  have h2 : ∀ k, a ≤ k → ∀ j, X ^ k = X ^ (k + n * j) := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih => rw [ih, show k + n * (j + 1) = (k + n * j) + n by ring]; exact h1 _ (by omega)
  set k := n * (a + 1) with hk
  have hka : a ≤ k := by nlinarith
  have hidem : X ^ k * X ^ k = X ^ k := by
    rw [← pow_add, show k + k = k + n * (a + 1) by rw [hk]]
    exact (h2 k hka (a + 1)).symm
  have hmem : X ^ k ∈ commCenter H := Subalgebra.pow_mem _ hX k
  have hk1 : 0 < k := by positivity
  by_cases he0 : X ^ k = 0
  · exact absurd (hred.2 X hX k he0) h0
  by_cases he1 : X ^ k = 1
  · refine ⟨X ^ (k - 1), Subalgebra.pow_mem _ hX _, ?_⟩
    rw [← pow_succ, show k - 1 + 1 = k by omega, he1]
  · exact absurd ⟨X ^ k, hmem, hidem, he0, he1⟩ hid

/-- A centre in `ctr2b P` is `K`-isomorphic to an abstract finite field. -/
theorem ctr2b_field_model {P : Subgroup (GL ι K)} {C : Subalgebra K (Matrix ι ι K)}
    (hC : C ∈ ctr2b P) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E), Finite E ∧ Nonempty (E ≃ₐ[K] C) := by
  have hcomm : ∀ x y : C, x * y = y * x := by
    obtain ⟨H, hHP, hss, hid, hsc, rfl⟩ := hC
    intro x y
    exact Subtype.ext ((commCenter_isRedComm hss).1 x.1 x.2 y.1 y.2)
  have hnt : ∃ x y : C, x ≠ y := by
    obtain ⟨H, hHP, hss, hid, hsc, rfl⟩ := hC
    refine ⟨0, 1, fun h => ?_⟩
    have h10 : (1 : Matrix ι ι K) = 0 := (congrArg Subtype.val h).symm
    apply hsc
    intro X _
    refine ⟨0, ?_⟩
    rw [zero_smul]
    haveI := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _
  have hfield : IsField C := by
    refine ⟨hnt, hcomm, fun {a} ha => ?_⟩
    obtain ⟨Y, hY, hYa⟩ := ctr2b_inv hC a.2 (fun h => ha (Subtype.ext h))
    exact ⟨⟨Y, hY⟩, by rw [hcomm]; exact Subtype.ext hYa⟩
  exact ⟨C, hfield.toField, inferInstance, inferInstance, ⟨AlgEquiv.refl⟩⟩

end NikolovSegal.MS.Forms
