module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Defs

set_option maxSynthPendingDepth 3

/-!
# Hodge leaf of book 6.4.8 (6.4.3.4): the main argument
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- **Book 6.4.3.4** for bundled sheaves, with a class `Good` of admissible test curves (supplied
by Bertini curves): if `a·deg_L = b·deg_{L'}` on curves missing the
codimension-two set `B`, then on all curves. -/
theorem degree_proportional_gen (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L L' : Inv X) (a b : ℕ) (B : Set X)
    (hB : IsCodimTwo B) (Good : X → Prop)
    (hcurve : ∀ A : Inv X, Scheme.Modules.IsAmple X A.1 → ∃ c : X, height c = 1 ∧
      Disjoint (closure {c}) B ∧ Good c ∧ ∃ N μ : ℕ, 0 < N ∧ 0 < μ ∧
      ∀ M : Inv X, (μ : ℤ) * cdeg f M c = N * inum f (d + 1) hdX.le (fam A M (d + 1) d))
    (h : ∀ c : X, height c = 1 → Disjoint (closure {c}) B → Good c →
      (a : ℤ) * cdeg f L c = b * cdeg f L' c) :
    ∀ c : X, height c = 1 → (a : ℤ) * cdeg f L c = b * cdeg f L' c := by
  obtain ⟨M, hM⟩ := exists_diff (f := f) a b L L'
  obtain ⟨H, hHi, hH⟩ := NPVar.exists_ample hX
  let H' : Inv X := ⟨H, hHi⟩
  obtain ⟨A, P, ⟨m₀, hA⟩, hc1, hc2, hev⟩ := exists_expansion (f := f) d hd1 hdX H' M hH
  have hroot : ∀ m ≥ m₀, P.IsRoot (m : ℤ) := by
    intro m hm
    obtain ⟨c, hc, hdis, hgood, N, μ, hN, hμ, hcN⟩ := hcurve (A m) (hA m hm)
    have h0 : cdeg f M c = 0 := by
      rw [hM c hc]; linarith [h c hc hdis hgood]
    have := hcN M
    rw [h0, mul_zero] at this
    have h3 : inum f (d + 1) hdX.le (fam (A m) M (d + 1) d) = 0 := by
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd h (by exact_mod_cast hN.ne')
      · exact h
    rw [hev m] at h3
    exact h3
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + m₀ : ℕ) : ℤ))
    · intro x y hxy; simpa using hxy
    · intro n; exact hroot _ (by omega)
  have h1 : inum f (d + 1) hdX.le (fam H' M (d + 1) d) = 0 := by rw [← hc1, hP]; simp
  have h2 : inum f (d + 1) hdX.le (fam H' M (d + 1) (d - 1)) = 0 := by
    have : (d : ℤ) * inum f (d + 1) hdX.le (fam H' M (d + 1) (d - 1)) = 0 := by
      rw [← hc2, hP]; simp
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by exact_mod_cast (by omega : d ≠ 0))
    · exact h
  intro c hc
  have := numTrivial_of_zero d hd1 hdX hX H' M hH h1 h2 c hc
  rw [hM c hc] at this
  linarith

/-- **Book 6.4.3.4** for bundled sheaves. -/
theorem degree_proportional (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L L' : Inv X) (a b : ℕ) (B : Set X)
    (hB : IsCodimTwo B)
    (h : ∀ c : X, height c = 1 → Disjoint (closure {c}) B →
      (a : ℤ) * cdeg f L c = b * cdeg f L' c) :
    ∀ c : X, height c = 1 → (a : ℤ) * cdeg f L c = b * cdeg f L' c :=
  degree_proportional_gen hX d hd1 hdX L L' a b B hB (fun _ => True)
    (fun A hA => by
      obtain ⟨c, hc, hdis, N, μ, hN, hμ, hcN⟩ := exists_curve d hd1 hdX hX A hA B hB
      exact ⟨c, hc, hdis, trivial, N, μ, hN, hμ, hcN⟩)
    (fun c hc hd _ => h c hc hd)

/-- **Variant needed by the ampleness step of 6.4.8**: only curves missing `B` and lying in no
member of the pencil `𝒟` are tested. -/
theorem proportional_of_curves_in_general_position (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (M L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (a b : ℕ)
    (𝒟 : Set (Set (CodimOne X))) (B : Set X) (hB : IsTPencilWith 𝒟 B)
    (h : ∀ c : X, height c = 1 → Disjoint (closure {c}) B → (∀ D ∈ 𝒟, c ∉ tSupp D) →
      (a : ℤ) * cycleDegree k f M c = b * cycleDegree k f L c) :
    ∀ c : X, height c = 1 → (a : ℤ) * cycleDegree k f M c = b * cycleDegree k f L c :=
  degree_proportional_gen hX d hd1 hdX ⟨M, inferInstance⟩ ⟨L, inferInstance⟩ a b B hB.codimTwo
    (fun c => ∀ D ∈ 𝒟, c ∉ tSupp D)
    (fun A hA => exists_curve_pencil d hd1 hdX hX A hA 𝒟 B hB) h

end KLOS.P648.Hodge

end
