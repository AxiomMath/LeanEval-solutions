module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Special

set_option maxSynthPendingDepth 3

/-!
# N1.4: rigidity of the family (uses geometric components)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N1

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem xmap_symm_xmap {Ω : Type u} [Field Ω] [Algebra k Ω] (σ : Ω ≃ₐ[k] Ω) (w : XA f Ω) :
    xmap f (σ.symm : Ω →ₐ[k] Ω) (xmap f (σ : Ω →ₐ[k] Ω) w) = w := by
  have h : (σ : Ω →ₐ[k] Ω).comp (σ.symm : Ω →ₐ[k] Ω) = AlgHom.id k Ω := by
    ext x; simp
  have := xmap_comp f (σ.symm : Ω →ₐ[k] Ω) (σ : Ω →ₐ[k] Ω)
  rw [h, xmap_id] at this
  exact (congrArg (fun g => g w) this).symm

namespace SectionCalculus

variable (sc : SectionCalculus f)

/-- Conjugating a component by an automorphism conjugates its ideal. -/
theorem symm_mem_ideal {Ω : Type u} [Field Ω] [Algebra k Ω] (σ : Ω ≃ₐ[k] Ω)
    {Γ Γ' : Set (XA f Ω)} (h : xmap f (σ : Ω →ₐ[k] Ω) '' Γ' = Γ) {c : Fin sc.M → Ω}
    (hc : c ∈ sc.ideal Ω Γ') : (fun i => σ.symm (c i)) ∈ sc.ideal Ω Γ := by
  intro w hw
  rw [← h] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  exact (sc.bs_map (σ.symm : Ω →ₐ[k] Ω) c _).2 (by rw [xmap_symm_xmap]; exact hc hw')

/-- The span of the image of a span under a ring map is the span of the images of generators. -/
theorem span_map_span {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
    (τ : Ω →ₐ[k] Ω') {ι : Type*} (r : ι → Fin sc.M → Ω) :
    Submodule.span Ω' ((fun c : Fin sc.M → Ω => fun i => τ (c i)) ''
      (Submodule.span Ω (Set.range r) : Set (Fin sc.M → Ω))) =
    Submodule.span Ω' (Set.range fun i => fun m => τ (r i m)) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    induction hc using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
    | zero =>
        have : (fun m => τ ((0 : Fin sc.M → Ω) m)) = 0 := by
          funext m; simp
        show (fun m => τ ((0 : Fin sc.M → Ω) m)) ∈ _
        rw [this]; exact zero_mem _
    | add x y _ _ hx hy =>
        have : (fun m => τ ((x + y) m)) = (fun m => τ (x m)) + (fun m => τ (y m)) := by
          funext m; simp
        show (fun m => τ ((x + y) m)) ∈ _
        rw [this]; exact add_mem hx hy
    | smul a x _ hx =>
        have : (fun m => τ ((a • x) m)) = τ a • (fun m => τ (x m)) := by
          funext m; simp
        show (fun m => τ ((a • x) m)) ∈ _
        rw [this]; exact Submodule.smul_mem _ _ hx
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨r i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩

/-- **Rigidity (F2) for one component.**  If the part of the fibre of the universal family over
`s` lying over `D_j` has dimension `≥ d`, then `s` is the chart point of the component `Γ_j`. -/
theorem rigid_single [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (J : Set (CodimOne X))
    (hibc : sc.IdealBaseChange J) (π : Finset (Fin sc.M))
    (φ : sc.Coord π →ₐ[k] AlgebraicClosure k) (Γ : Set (XA f (AlgebraicClosure k)))
    (j : CodimOne X) (hj : j ∈ J) (hΓ : IsComp (divA f (AlgebraicClosure k) j.1) Γ)
    (hI : sc.ideal (AlgebraicClosure k) Γ = Submodule.span (AlgebraicClosure k)
      (Set.range (row π (fun x => φ (MvPolynomial.X x)))))
    (s : PrimeSpectrum (sc.Coord π))
    (hdim : (d : WithBot ℕ∞) ≤ topologicalKrullDim (sc.univW π ∩
      fibreOver f (specOver k (sc.Coord π)) (show ↥(Spec (CommRingCat.of (sc.Coord π))) from s) ∩
      overDivisor f (specOver k (sc.Coord π)) j.1 : Set _)) : s = kerPt φ := by
  set A := sc.Coord π with hA
  set κ := kappa A s with hκ
  set res := resHom (k := k) A s with hres
  obtain ⟨hemb, hrange, -⟩ := xmap_res_fibre f A s
  set T := sc.rowsBs κ π (fun x => res (MvPolynomial.X x)) with hT
  -- Step 1: the set is the image of `T ∩ D_j ⊗ κ`
  have h1 : sc.univW π ∩ fibreOver f (specOver k A) (show ↥(Spec (CommRingCat.of A)) from s) ∩
      overDivisor f (specOver k A) j.1 = xmap f res '' (T ∩ divA f κ j.1) := by
    rw [sc.univW_inter_fibre π s]
    ext w
    constructor
    · rintro ⟨⟨w', hw', rfl⟩, hov⟩
      refine ⟨w', ⟨hw', ?_⟩, rfl⟩
      have : pullback.fst f (specOver k A) (xmap f res w') ∈ closure {j.1} := hov
      rwa [fst_xmap] at this
    · rintro ⟨w', ⟨hw', hdiv⟩, rfl⟩
      refine ⟨⟨w', hw', rfl⟩, ?_⟩
      show pullback.fst f (specOver k A) (xmap f res w') ∈ closure {j.1}
      rwa [fst_xmap]
  rw [h1, dim_image_embedding hemb] at hdim
  have hBclosed : IsClosed (T ∩ divA f κ j.1) :=
    (sc.isClosed_rowsBs _ _ _).inter (isClosed_closure.preimage (pullback.fst f _).continuous)
  obtain ⟨C, hC, hCB⟩ := exists_comp_subset_of_dim_ge hX d hdX κ j (T ∩ divA f κ j.1) hBclosed
    Set.inter_subset_right hdim
  -- Step 2: a geometric component `Γ'` over `Ω_s = \bar κ` inside `C`
  let Ωs := AlgebraicClosure κ
  let ιs : κ →ₐ[k] Ωs := IsScalarTower.toAlgHom k κ Ωs
  obtain ⟨Γ', hΓ', hΓ'C⟩ := exists_comp_lift hX d hdX κ Ωs ιs j C hC
  -- the specialised rows vanish on `Γ'`
  have hrows : ∀ p : π, (fun m => ιs (row π (fun x => res (MvPolynomial.X x)) p m)) ∈
      sc.ideal Ωs Γ' := by
    intro p w hw
    have hwT : xmap f ιs w ∈ T := (hCB (hΓ'C ⟨w, hw, rfl⟩)).1
    have := Set.mem_iInter.1 hwT p
    exact (sc.bs_map ιs _ w).2 this
  -- Step 3: compare with the component `Γ''` over `Ωs` lying over `Γ`
  let τ : AlgebraicClosure k →ₐ[k] Ωs := IsAlgClosed.lift
  obtain ⟨Γ'', hΓ'', hΓ''Γ⟩ := exists_comp_lift hX d hdX (AlgebraicClosure k) Ωs τ j Γ hΓ
  have hibc' := hibc (AlgebraicClosure k) Ωs τ j hj Γ hΓ Γ'' hΓ'' hΓ''Γ
  rw [hI, SectionCalculus.span_map_span] at hibc'
  obtain ⟨σ, hσ⟩ := exists_aut_comp hX d hdX Ωs j Γ'' Γ' hΓ'' hΓ'
  have hcomp : ∀ p : π, (fun m => σ.symm (ιs (row π (fun x => res (MvPolynomial.X x)) p m))) ∈
      Submodule.span Ωs (Set.range fun (i : π) => fun m =>
        τ (row π (fun x => φ (MvPolynomial.X x)) i m)) := by
    intro p
    rw [← hibc']
    exact sc.symm_mem_ideal σ hσ (hrows p)
  -- Step 4: uniqueness of chart coordinates
  let σ' : κ →+* Ωs := (σ.symm : Ωs →+* Ωs).comp ιs.toRingHom
  have hrowL : ∀ p : π, (fun m => σ.symm (ιs (row π (fun x => res (MvPolynomial.X x)) p m))) =
      row π (fun x => σ' (res (MvPolynomial.X x))) p := fun p =>
    row_map π σ' (fun x => res (MvPolynomial.X x)) p
  have hrowR : ∀ p : π, (fun m => τ (row π (fun x => φ (MvPolynomial.X x)) p m)) =
      row π (fun x => τ (φ (MvPolynomial.X x))) p := fun p =>
    row_map π τ.toRingHom (fun x => φ (MvPolynomial.X x)) p
  have hcoord : (fun x => σ' (res (MvPolynomial.X x))) = fun x => τ (φ (MvPolynomial.X x)) := by
    apply chart_unique
    intro p
    have h := hcomp p
    have hspan : (Set.range fun (i : π) => fun m =>
        τ (row π (fun x => φ (MvPolynomial.X x)) i m)) =
        Set.range (row π (fun x => τ (φ (MvPolynomial.X x)))) := by
      congr 1; funext i; exact hrowR i
    rw [hspan] at h
    rw [← hrowL p]
    exact h
  have halg : ((σ.symm : Ωs →ₐ[k] Ωs).comp (ιs.comp res)) = τ.comp φ := by
    apply MvPolynomial.algHom_ext
    intro x
    exact congrFun hcoord x
  have hker1 : RingHom.ker ((σ.symm : Ωs →ₐ[k] Ωs).comp (ιs.comp res)).toRingHom = s.asIdeal := by
    ext x
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]
    rw [map_eq_zero_iff (σ.symm : Ωs →ₐ[k] Ωs) (σ.symm : Ωs →ₐ[k] Ωs).injective,
      map_eq_zero_iff ιs ιs.injective]
    exact Ideal.algebraMap_residueField_eq_zero
  have hker2 : RingHom.ker (τ.comp φ).toRingHom = RingHom.ker φ.toRingHom := by
    ext x
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]
    exact map_eq_zero_iff _ τ.injective
  apply PrimeSpectrum.ext
  rw [← hker1, halg, hker2]
  rfl
