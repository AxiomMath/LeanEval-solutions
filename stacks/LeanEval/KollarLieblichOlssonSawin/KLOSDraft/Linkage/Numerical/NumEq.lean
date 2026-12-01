module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.DivisorLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.NumEqProof.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.TopQueries
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.SimTransport

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Numerical equivalence of ample prime divisors and its topological recognition
(book 8.9.9.3, 8.9.9.4, T-8.9.10)

* `NPred Q3 Q4 X d H D₁ D₂`: the topological predicate `N^X_H(D₁, D₂)` of book 8.9.9.3(2): for
  every closed `B` of codimension `≥ 2` there is an `H`-isci curve `A` avoiding `B`, not inside
  `D₁, D₂`, with `Q3(A, D_i)` and `Q4(A ∩ D₁, A ∩ D₂)`.
* `degEqAt_iff_npred` (8.9.9.3), `ampleDegEq_iff` (8.9.9.4), `ampleDegEq_transport` (T-8.9.10).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

/-- The topological predicate `N^X_H(D₁, D₂)`. -/
def NPred (Q3 : ∀ Z : Scheme.{u}, Z → Z → Prop) (Q4 : ∀ Z : Scheme.{u}, Set Z → Set Z → Prop)
    (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] (d : ℕ) (H D₁ D₂ : CodimOne X) :
    Prop :=
  ∀ B : Set X, IsCodimTwo B → ∃ a : X, IsHIsci d H a ∧ Disjoint (closure {a}) B ∧
    ¬ closure {a} ⊆ closure {D₁.1} ∧ ¬ closure {a} ⊆ closure {D₂.1} ∧
    Q3 X a D₁.1 ∧ Q3 X a D₂.1 ∧ Q4 X (closure {a} ∩ closure {D₁.1}) (closure {a} ∩ closure {D₂.1})

theorem IsCodimTwo.union {X : Scheme.{u}} {A B : Set X} (hA : IsCodimTwo A) (hB : IsCodimTwo B) :
    IsCodimTwo (A ∪ B) :=
  ⟨hA.1.union hB.1, fun b hb => hb.elim (hA.2 b) (hB.2 b)⟩

section Topo

variable {X Y : Scheme.{u}}

/-- `IsCodimTwo` is transported by a homeomorphism. -/
theorem isCodimTwo_image_iff (φ : X ≃ₜ Y) (B : Set X) : IsCodimTwo B ↔ IsCodimTwo (φ '' B) := by
  have hc : ∀ x : X, coheight (φ x) = coheight x := fun x => coheight_orderIso (homeoOrderIso φ) x
  unfold IsCodimTwo
  rw [φ.isClosed_image]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro h _ ⟨b, hb, rfl⟩
    rw [hc]; exact h b hb
  · intro h b hb
    rw [← hc]; exact h _ ⟨b, hb, rfl⟩

end Topo

section Single

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- **Claim 8.9.9.3.** For ample prime `D₁, D₂, H`: `(D₁·H^d) = (D₂·H^d)` iff `N^X_H(D₁, D₂)`. -/
theorem degEqAt_iff_npred {r : ℕ} {Q3 : ∀ Z : Scheme.{u}, Z → Z → Prop}
    {Q4 : ∀ Z : Scheme.{u}, Set Z → Set Z → Prop} (hQ : TopQueries r Q3 Q4) (hX : NPVar X k f)
    (hr : AdmissibleAt r k) (d : ℕ) (hrd : r + 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (H D₁ D₂ : CodimOne X) (hH : IsAmpleDiv (primeDiv H)) (hD₁ : IsAmpleDiv (primeDiv D₁))
    (hD₂ : IsAmpleDiv (primeDiv D₂)) :
    DegEqAt f d H D₁ D₂ ↔ NPred Q3 Q4 X d H D₁ D₂ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨S, hS, hSsing⟩ := exists_singLocus hX
  constructor
  · intro h B hB
    obtain ⟨a, ha, hdisj, hp₁, hp₂, hr₁, hr₂, hiso⟩ :=
      exists_isci_of_degEqAt hX d hd1 hdX H hH D₁ D₂ (S ∪ B) (hS.union hB)
        (fun x hx => Or.inl (hSsing x hx)) h
    have hreg : ∀ x ∈ closure {a}, IsRegPt x := fun x hx => by
      by_contra hn
      exact Set.disjoint_left.mp hdisj hx (Or.inl (hSsing x hn))
    refine ⟨a, ha, hdisj.mono_right Set.subset_union_right, hp₁, hp₂, ?_, ?_, ?_⟩
    · exact (hQ.interp3 hX hr d hrd hdX H D₁ hH a ha hD₁ hp₁ fun x hx => hreg x hx.1).mpr hr₁
    · exact (hQ.interp3 hX hr d hrd hdX H D₂ hH a ha hD₂ hp₂ fun x hx => hreg x hx.1).mpr hr₂
    · exact (hQ.interp4 hX hr d hrd hdX H D₁ D₂ hH a ha hD₁ hD₂ hp₁ hp₂ (fun x hx => hreg x hx.1)
        hr₁ hr₂).mpr hiso
  · intro h
    obtain ⟨a, ha, hdisj, hp₁, hp₂, q₁, q₂, q4⟩ := h S hS
    have hreg : ∀ x ∈ closure {a}, IsRegPt x := fun x hx => by
      by_contra hn
      exact Set.disjoint_left.mp hdisj hx (hSsing x hn)
    have hr₁ := (hQ.interp3 hX hr d hrd hdX H D₁ hH a ha hD₁ hp₁ fun x hx => hreg x hx.1).mp q₁
    have hr₂ := (hQ.interp3 hX hr d hrd hdX H D₂ hH a ha hD₂ hp₂ fun x hx => hreg x hx.1).mp q₂
    exact degEqAt_of_isci hX d hd1 hdX H hH D₁ D₂ a ha hreg hp₁ hp₂ hr₁ hr₂
      ((hQ.interp4 hX hr d hrd hdX H D₁ D₂ hH a ha hD₁ hD₂ hp₁ hp₂ (fun x hx => hreg x hx.1)
        hr₁ hr₂).mp q4)

/-- **Claim 8.9.9.4** (Hodge index 6.4.3.2 + Bertini). For ample prime `D₁, D₂`: numerical
equivalence against all ample sheaves is equivalent to equal `(D_i·H^d)` for all ample prime `H`. -/
theorem ampleDegEq_iff (hX : NPVar X k f) (d : ℕ) (hd : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (D₁ D₂ : CodimOne X)
    (hD₁ : IsAmpleDiv (primeDiv D₁)) (hD₂ : IsAmpleDiv (primeDiv D₂)) :
    AmpleDegEq f d D₁ D₂ ↔ ∀ H : CodimOne X, IsAmpleDiv (primeDiv H) → DegEqAt f d H D₁ D₂ := by
  constructor
  · intro h H hH L _ m hm hcl
    exact h L (isAmple_of_hasDivClass hX hH L m hm hcl)
  · intro h L _ hL
    obtain ⟨n, H, P, hPi, hn, hH, hP, hcl⟩ := exists_prime_of_ample hX d hd hdX L hL
    have h1 := h H hH P 1 le_rfl hcl
    rw [degree_tensorPower _ f d L n P hP D₁, degree_tensorPower _ f d L n P hP D₂] at h1
    exact mul_left_cancel₀ (pow_ne_zero d (by exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < n).ne' : (n : ℤ) ≠ 0)) h1

end Single

section Pair

variable {X Y : Scheme.{u}} {k l : Type u} [Field k] [Field l] {f : X ⟶ Spec (.of k)}
  {g : Y ⟶ Spec (.of l)} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
  [IsLocallyNoetherian Y] [IsProper f] [IsProper g]

theorem closure_eq_iInter_map (φ : X ≃ₜ Y) (a : X) {d : ℕ} (s : Fin d → CodimOne X) :
    closure {a} = ⋂ i, closure {(s i).1} ↔
      closure {φ a} = ⋂ i, closure {(codimOneEquiv φ (s i)).1} := by
  have h : ∀ x : X, closure {φ x} = φ '' closure {x} := fun x => by
    rw [← Set.image_singleton, φ.image_closure]
  simp only [codimOneEquiv_apply, h]
  rw [← Set.image_iInter φ.bijective, Function.Injective.image_injective φ.injective |>.eq_iff]

/-- `IsHIsci` is transported by `φ` (T-8.1.2 for `~sa`; order isomorphism for heights). -/
theorem isHIsci_map (hX : NPVar X k f) (hY : NPVar Y l g) (d : ℕ) (hd : 2 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) (H : CodimOne X) (a : X) :
    IsHIsci d H a ↔ IsHIsci d (codimOneEquiv φ H) (φ a) := by
  have hh : height (φ a) = height a := height_orderIso (homeoOrderIso φ) a
  unfold IsHIsci
  rw [hh]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨s, hs, hcl⟩
    refine ⟨fun i => codimOneEquiv φ (s i), fun i => ?_, (closure_eq_iInter_map φ a s).mp hcl⟩
    exact (sim_transport hX hY d hd hdX φ (s i) H).2.mp (hs i)
  · rintro ⟨t, ht, hcl⟩
    refine ⟨fun i => (codimOneEquiv φ).symm (t i), fun i => ?_, ?_⟩
    · refine (sim_transport hX hY d hd hdX φ _ H).2.mpr ?_
      simpa using ht i
    · refine (closure_eq_iInter_map φ a _).mpr ?_
      simpa using hcl

/-- The topological predicate `N` is transported by `φ`. -/
theorem npred_transport {r : ℕ} {Q3 : ∀ Z : Scheme.{u}, Z → Z → Prop}
    {Q4 : ∀ Z : Scheme.{u}, Set Z → Set Z → Prop} (hQ : TopQueries r Q3 Q4) (hX : NPVar X k f)
    (hY : NPVar Y l g) (hr : Admissible r k l) (d : ℕ) (hrd : r + 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) (H D₁ D₂ : CodimOne X) :
    NPred Q3 Q4 X d H D₁ D₂ ↔
      NPred Q3 Q4 Y d (codimOneEquiv φ H) (codimOneEquiv φ D₁) (codimOneEquiv φ D₂) := by
  have hd2 : 2 ≤ d := by have := hr.one_le; omega
  obtain ⟨hT3, hT4⟩ := hQ.transport hX hY hr d hrd hdX φ
  have hcl : ∀ x : X, closure {φ x} = φ '' closure {x} := fun x => by
    rw [← Set.image_singleton, φ.image_closure]
  -- the matrix of `NPred` is transported pointwise
  have key : ∀ (a : X) (B : Set X),
      (IsHIsci d H a ∧ Disjoint (closure {a}) B ∧
        ¬ closure {a} ⊆ closure {D₁.1} ∧ ¬ closure {a} ⊆ closure {D₂.1} ∧
        Q3 X a D₁.1 ∧ Q3 X a D₂.1 ∧
        Q4 X (closure {a} ∩ closure {D₁.1}) (closure {a} ∩ closure {D₂.1})) ↔
      (IsHIsci d (codimOneEquiv φ H) (φ a) ∧ Disjoint (closure {φ a}) (φ '' B) ∧
        ¬ closure {φ a} ⊆ closure {(codimOneEquiv φ D₁).1} ∧
        ¬ closure {φ a} ⊆ closure {(codimOneEquiv φ D₂).1} ∧
        Q3 Y (φ a) (codimOneEquiv φ D₁).1 ∧ Q3 Y (φ a) (codimOneEquiv φ D₂).1 ∧
        Q4 Y (closure {φ a} ∩ closure {(codimOneEquiv φ D₁).1})
          (closure {φ a} ∩ closure {(codimOneEquiv φ D₂).1})) := by
    intro a B
    simp only [codimOneEquiv_apply, hcl]
    rw [isHIsci_map hX hY d hd2 hdX φ H a, Set.disjoint_image_iff φ.injective,
      Set.image_subset_image_iff φ.injective, Set.image_subset_image_iff φ.injective,
      ← hT3 a D₁.1, ← hT3 a D₂.1, ← Set.image_inter φ.injective, ← Set.image_inter φ.injective,
      ← hT4]
  constructor
  · intro h B' hB'
    obtain ⟨a, ha⟩ := h (φ ⁻¹' B') ((isCodimTwo_image_iff φ _).mpr (by
      rwa [Set.image_preimage_eq _ φ.surjective]))
    refine ⟨φ a, ?_⟩
    have := (key a (φ ⁻¹' B')).mp ha
    rwa [Set.image_preimage_eq _ φ.surjective] at this
  · intro h B hB
    obtain ⟨a', ha'⟩ := h (φ '' B) ((isCodimTwo_image_iff φ B).mp hB)
    refine ⟨φ.symm a', ?_⟩
    rw [key]
    simpa using ha'

/-- **T-8.9.10.** `|X|` determines numerical equivalence of ample prime divisors. -/
theorem ampleDegEq_transport (hX : NPVar X k f) (hY : NPVar Y l g) {r : ℕ}
    (hr : Admissible r k l) (d : ℕ) (hrd : r + 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) (D₁ D₂ : CodimOne X)
    (hD₁ : IsAmpleDiv (primeDiv D₁)) (hD₂ : IsAmpleDiv (primeDiv D₂)) :
    AmpleDegEq f d D₁ D₂ ↔ AmpleDegEq g d (codimOneEquiv φ D₁) (codimOneEquiv φ D₂) := by
  have hd2 : 2 ≤ d := by have := hr.one_le; omega
  have hd1 : 1 ≤ d := by omega
  have hdY : topologicalKrullDim Y = (d + 1 : ℕ) := by
    rw [← topologicalKrullDim_eq_of_homeomorph φ]; exact hdX
  obtain ⟨Q3, Q4, hQ⟩ := exists_topQueries.{u} r
  have hD₁' := (sim_transport hX hY d hd2 hdX φ D₁ D₁).1.mp hD₁
  have hD₂' := (sim_transport hX hY d hd2 hdX φ D₂ D₂).1.mp hD₂
  rw [ampleDegEq_iff hX d hd1 hdX D₁ D₂ hD₁ hD₂, ampleDegEq_iff hY d hd1 hdY _ _ hD₁' hD₂']
  constructor
  · intro h H' hH'
    set H := (codimOneEquiv φ).symm H' with hHdef
    have hH' : H' = codimOneEquiv φ H := by simp [hHdef]
    have hH : IsAmpleDiv (primeDiv H) := (sim_transport hX hY d hd2 hdX φ H H).1.mpr (by rwa [← hH'])
    have h1 := (degEqAt_iff_npred hQ hX hr.left d hrd hdX H D₁ D₂ hH hD₁ hD₂).mp (h H hH)
    rw [hH']
    exact (degEqAt_iff_npred hQ hY hr.right d hrd hdY _ _ _ (by rwa [← hH']) hD₁' hD₂').mpr
      ((npred_transport hQ hX hY hr d hrd hdX φ H D₁ D₂).mp h1)
  · intro h H hH
    have hH' := (sim_transport hX hY d hd2 hdX φ H H).1.mp hH
    have h1 := (degEqAt_iff_npred hQ hY hr.right d hrd hdY _ _ _ hH' hD₁' hD₂').mp
      (h _ hH')
    exact (degEqAt_iff_npred hQ hX hr.left d hrd hdX H D₁ D₂ hH hD₁ hD₂).mpr
      ((npred_transport hQ hX hY hr d hrd hdX φ H D₁ D₂).mpr h1)

end Pair

end KLOS

end
