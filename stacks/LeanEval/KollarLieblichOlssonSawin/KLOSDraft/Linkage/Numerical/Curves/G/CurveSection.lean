module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.CurveFacts

set_option maxSynthPendingDepth 3

/-!
# GA: `exists_curve_section` (book 8.9.4 = Thm 8.9.3 + Serre)

Let `C = ⋃ closure{c i}` (reduced), apply `exists_sections_curve` to `j^*L` on `C` with a finite
exceptional set `Σ'` (preimages of `Sg`, of `(Sing X ∪ B) ∩ C`, and the generic points), lift the
section to `X` by Serre surjectivity, and transfer all the conclusions.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.GProofs

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem exists_curve_section (hX : NPVar X k f)
    (hdim : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    {ι : Type} [Finite ι] [Nonempty ι]
    (c : ι → X) (hc : ∀ i, height (c i) = 1) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hLa : Scheme.Modules.IsAmple X L)
    (hdeg : ∀ i j, cycleDegree k f L (c i) = cycleDegree k f L (c j))
    (Sg : Set X) (hSg : Sg.Finite) (B : Set X) (hB : IsClosed B)
    (hBc : ∀ i, ¬ closure {c i} ⊆ B) (M₀ : ℕ) :
    ∃ M : ℕ, M₀ ≤ M ∧ 0 < M ∧ ∃ t : Γ(Nt L M, ⊤),
      (∀ x ∈ Sg, x ∉ zl L M t) ∧
      (∀ i, c i ∉ zl L M t) ∧
      (∀ i, ∀ x ∈ closure {c i} ∩ zl L M t, IsRegPt x) ∧
      (∀ i, closure {c i} ∩ zl L M t ∩ B = ∅) ∧
      (∀ i, (closure {c i} ∩ zl L M t).Nonempty ∧ (closure {c i} ∩ zl L M t).Finite) ∧
      (∀ i, IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt (c i)).subschemeι
        (Stacks.Chow.zeroSchemeOfSection X (Nt L M) t).subschemeι)) ∧
      (∀ i j, KIsoPts f (closure {c i} ∩ zl L M t) (closure {c j} ∩ zl L M t)) := by
  haveI := hX.charZero
  haveI : CompactSpace X := compactSpace_of_isProjectiveHom hX.proj
  haveI : IsNoetherian X := {}
  obtain ⟨S, hS, hSreg⟩ := exists_singLocus hX
  have hcS : ∀ i, c i ∉ S := fun i => not_mem_codimTwo hdim hS (hc i)
  have hcB : ∀ i, c i ∉ B := fun i h => hBc i (hB.closure_subset_iff.2 (by simpa using h))
  have hD : IsClosed (S ∪ B) := hS.1.union hB
  have hcD : ∀ i, c i ∉ S ∪ B := fun i h => h.elim (hcS i) (hcB i)
  have hDfin : ∀ i, ((S ∪ B) ∩ closure {c i}).Finite := fun i =>
    finite_inter_closure hD (hc i) (hcD i)
  obtain ⟨I, c', hIred, hIcur, hIsupp, hIc, hIcoh, hIgen⟩ := exists_curveIdeal c hc
  haveI : IsProper (I.subschemeι ≫ f) := inferInstance
  haveI hinvC : SheafOfModules.IsInvertible I.subscheme.presheaf I.subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback I.subschemeι).obj L) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ L
  have hLC := isAmple_pullback I.subschemeι L hLa
  have hjinj : Function.Injective I.subschemeι := I.subschemeι.isEmbedding.injective
  let Sg' : Set I.subscheme := I.subschemeι ⁻¹' Sg ∪
    (⋃ i, I.subschemeι ⁻¹' ((S ∪ B) ∩ closure {c i})) ∪ Set.range c'
  have hSg' : Sg'.Finite :=
    ((hSg.preimage hjinj.injOn).union
      (Set.finite_iUnion fun i => (hDfin i).preimage hjinj.injOn)).union (Set.finite_range c')
  obtain hinf := exists_sections_curve (fC := I.subschemeι ≫ f) (C := I.subscheme)
    (fun x hx => hIcur x hx) ((Scheme.Modules.pullback I.subschemeι).obj L) hLC Sg' hSg'
  haveI := hIred
  obtain ⟨M₁, hM₁⟩ := exists_lift_avoiding f hX.charZero L hLa I Sg hSg
  obtain ⟨m, ⟨hm0, K, hKf, hKa, hKfin, hKsep, hKinv, s, hdisj, hcomp⟩, hmgt⟩ :=
    hinf.exists_gt (max M₀ M₁)
  obtain ⟨φ, -, hφ⟩ := exists_sectionEquiv I.subschemeι L m
  obtain ⟨t, htres, htSg⟩ := hM₁ m (le_trans (le_max_right _ _) hmgt.le) (φ s)
  have hZ : Stacks.Chow.zeroSchemeOfSection I.subscheme (Stacks.Ample.tensorPowModule
      I.subscheme ((Scheme.Modules.pullback I.subschemeι).obj L) m) s =
      (Stacks.Chow.zeroSchemeOfSection X (Nt L m) t).comap I.subschemeι := by
    rw [hφ s, ← htres]; exact zeroScheme_resSec _ _ _
  have hsupp : ∀ y : I.subscheme, y ∈ ((Stacks.Chow.zeroSchemeOfSection I.subscheme
      (Stacks.Ample.tensorPowModule I.subscheme ((Scheme.Modules.pullback I.subschemeι).obj L) m)
      s).support : Set I.subscheme) ↔ I.subschemeι y ∈ zl L m t := by
    intro y
    rw [hZ]
    simp [zl, Scheme.IdealSheafData.support_comap]
  set Zsupp : Set I.subscheme := ((Stacks.Chow.zeroSchemeOfSection I.subscheme
    (Stacks.Ample.tensorPowModule I.subscheme ((Scheme.Modules.pullback I.subschemeι).obj L) m)
    s).support : Set I.subscheme) with hZsupp
  have hrange : Set.range I.subschemeι = ⋃ i, closure {c i} := by
    rw [Scheme.IdealSheafData.range_subschemeι, hIsupp]
  have hcl : ∀ i, closure {c i} ⊆ Set.range I.subschemeι := fun i => by
    rw [hrange]; exact Set.subset_iUnion (fun i => closure {c i}) i
  have hpre : ∀ i, I.subschemeι ⁻¹' closure {c i} = closure {c' i} := fun i => by
    rw [← hIc i]; exact preimage_closure _ _
  have hA : ∀ i, closure {c i} ∩ zl L m t = I.subschemeι '' (closure {c' i} ∩ Zsupp) := by
    intro i; ext x; constructor
    · rintro ⟨hx, hxz⟩
      obtain ⟨y, rfl⟩ := hcl i hx
      exact ⟨y, ⟨by rw [← hpre i]; exact hx, (hsupp y).2 hxz⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyz⟩, rfl⟩
      exact ⟨by rw [← hpre i] at hy; exact hy, (hsupp y).1 hyz⟩
  have hav : ∀ i, ∀ y ∈ closure {c' i} ∩ Zsupp, I.subschemeι y ∉ S ∪ B := by
    intro i y hy hyD
    refine Set.disjoint_left.1 hdisj hy.2 (Or.inl (Or.inl (Or.inr ?_)))
    exact Set.mem_iUnion.2 ⟨i, ⟨hyD, by rw [← hpre i] at hy; exact hy.1⟩⟩
  have hgen : ∀ i, c' i ∉ Zsupp := fun i h =>
    Set.disjoint_left.1 hdisj h (Or.inl (Or.inr ⟨i, rfl⟩))
  have hcard : ∀ i, ((closure {c i} ∩ zl L m t).ncard * Module.finrank k K : ℤ) =
      m * cycleDegree k f L (c i) := by
    intro i
    have h := (hcomp (c' i) (hIcoh i)).2.2.2
    rw [cycleDegree_pullback (f := f) I L (c' i) (by rw [hIc i]; exact hc i), hIc i] at h
    rw [hA i, Set.ncard_image_of_injective _ hjinj]
    exact h
  have hfin : ∀ i, (closure {c i} ∩ zl L m t).Finite := fun i => by
    rw [hA i]; exact (hcomp (c' i) (hIcoh i)).2.1.image _
  have hres : ∀ i, ∀ z ∈ closure {c i} ∩ zl L m t,
      letI := residueAlgebra f z; Nonempty (X.residueField z ≃ₐ[k] K) := by
    intro i z hz
    rw [hA i] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    letI := residueAlgebra (I.subschemeι ≫ f) y
    letI := residueAlgebra f (I.subschemeι y)
    obtain ⟨e1⟩ := (hcomp (c' i) (hIcoh i)).2.2.1 y hy
    obtain ⟨e2⟩ := residueField_iso (f := f) I y
    exact ⟨e2.symm.trans e1⟩
  refine ⟨m, ?_, hm0, t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) hmgt.le
  · intro x hx hxz
    by_cases hr : x ∈ Set.range I.subschemeι
    · obtain ⟨y, rfl⟩ := hr
      exact Set.disjoint_left.1 hdisj ((hsupp y).2 hxz) (Or.inl (Or.inl (Or.inl hx)))
    · exact htSg x hx hr hxz
  · intro i hz
    rw [← hIc i] at hz
    exact hgen i ((hsupp _).2 hz)
  · intro i x hx
    have hx' := hx
    rw [hA i] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    by_contra hnr
    exact hav i y hy (Or.inl (hSreg _ hnr))
  · intro i
    refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨hx, hxz⟩, hxB⟩ => ?_
    have hx' : x ∈ closure {c i} ∩ zl L m t := ⟨hx, hxz⟩
    rw [hA i] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    exact hav i y hy (Or.inr hxB)
  · intro i
    refine ⟨?_, hfin i⟩
    have h := hcard i
    have hpos := cycleDegree_pos (f := f) L hLa (hc i)
    refine Set.nonempty_of_ncard_ne_zero fun h0 => ?_
    rw [h0] at h
    have : (0 : ℤ) < m * cycleDegree k f L (c i) := mul_pos (by exact_mod_cast hm0) hpos
    omega
  · intro i
    have h := (hcomp (c' i) (hIcoh i)).1
    rw [hZ] at h
    have h2 := (isReduced_pullback_comap_iff I _ (c' i)).1 h
    rwa [hIc i] at h2
  · intro i i'
    have hKpos : 0 < Module.finrank k K := Module.finrank_pos
    have heq : (closure {c i} ∩ zl L m t).ncard = (closure {c i'} ∩ zl L m t).ncard := by
      have h1 := hcard i
      have h2 := hcard i'
      rw [hdeg i i'] at h1
      have : ((closure {c i} ∩ zl L m t).ncard : ℤ) * Module.finrank k K =
          (closure {c i'} ∩ zl L m t).ncard * Module.finrank k K := h1.trans h2.symm
      have := mul_right_cancel₀ (by exact_mod_cast hKpos.ne') this
      exact_mod_cast this
    haveI := (hfin i).to_subtype
    haveI := (hfin i').to_subtype
    have hN : Nat.card (closure {c i} ∩ zl L m t : Set X) =
        Nat.card (closure {c i'} ∩ zl L m t : Set X) := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]; exact heq
    let β := (Finite.equivFin (closure {c i} ∩ zl L m t : Set X)).trans ((finCongr hN).trans
      (Finite.equivFin (closure {c i'} ∩ zl L m t : Set X)).symm)
    refine ⟨β, fun z => ?_⟩
    letI := residueAlgebra f z.1
    letI := residueAlgebra f (β z).1
    obtain ⟨e1⟩ := hres i z.1 z.2
    obtain ⟨e2⟩ := hres i' (β z).1 (β z).2
    exact ⟨e1.trans e2.symm⟩

end KLOS.GProofs

end
