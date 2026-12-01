module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Expand2

set_option maxSynthPendingDepth 3

/-!
# Hodge leaf: the recurrence and the polynomial expansion
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsProper f]

/-- `E A a h = (A^a · H^h · M^{rest})`. -/
def E (f : X ⟶ Spec (.of k)) [IsProper f] (n : ℕ) (hn : topologicalKrullDim X ≤ n)
    (A H M : Inv X) (a h : ℕ) : ℤ := inum f n hn (![A, H, M] ∘ lab n a h)

theorem E_rec (n : ℕ) (hn : topologicalKrullDim X ≤ n) (A H M Hm : Inv X) (m : ℕ)
    (hA : Nonempty ((A.1) ≅ (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
        (X.ringCatSheaf.2)⟩).obj M.1).obj Hm.1)))
    (hHm : Hm.1 = Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H.1
      (m : ℤ))
    (a h : ℕ) (hah : a + h + 1 ≤ n) :
    E f n hn A H M (a + 1) h = m * E f n hn A H M a (h + 1) + E f n hn A H M a h := by
  obtain ⟨e⟩ := hA
  have ha : a < n := by omega
  set Ls : Fin n → Inv X := ![A, H, M] ∘ lab n (a + 1) h with hLs
  have hLsj : Ls ⟨a, ha⟩ = A := by simp [hLs, lab]
  have h1 := inum_split (f := f) n hn Ls ⟨a, ha⟩ M Hm (by rw [hLsj]; exact e)
  have hupM : Function.update Ls ⟨a, ha⟩ M = ![A, H, M] ∘ labW n a h 0 := by
    rw [labW_zero n a h ha]
    funext t
    by_cases ht : t = ⟨a, ha⟩
    · subst ht; unfold Function.update; simp
    · have h' : t.val ≠ a := fun e' => ht (Fin.ext e')
      simp only [hLs, Function.comp_apply]
      unfold Function.update
      simp [ht]
  have hupH : Function.update Ls ⟨a, ha⟩ H = ![A, H, M] ∘ lab n a (h + 1) := by
    funext t
    by_cases ht : t = ⟨a, ha⟩
    · subst ht; unfold Function.update; simp [lab]
    · have h' : t.val ≠ a := fun e' => ht (Fin.ext e')
      simp only [hLs, Function.comp_def]
      unfold Function.update
      simp only [ht, dite_false, lab]
      split_ifs <;> first | rfl | omega
  have h2 := inum_tpow (f := f) n hn (Function.update Ls ⟨a, ha⟩ H) ⟨a, ha⟩ m Hm
    (by rw [hHm]; unfold Function.update; simp <;> rfl)
  rw [Function.update_idem, hupH] at h2
  have h3 := inum_labW (f := f) n hn A H M a h hah 0 (Nat.zero_le _)
  rw [labW_self] at h3
  unfold E
  rw [h1, hupM, h3, h2]
  ring

end KLOS.P648.Hodge

end
