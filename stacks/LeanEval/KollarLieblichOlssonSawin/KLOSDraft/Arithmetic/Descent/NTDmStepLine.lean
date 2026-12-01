module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDmInduction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Section
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.BaseChange

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The special line `ℓ_a` as a `SettingPn k 1`

For `a ∈ kⁿ` the line `ℓ_a = {(t, a)} ⊆ ℙⁿ⁺¹` is the map `Spec k[X] ⟶ ℙⁿ⁺¹` induced by
`x₀ ↦ X`, `x_{i+1} ↦ aᵢ` followed by the standard chart.  Pulling back a `SettingPn k (n+1)` along it
gives a `SettingPn k 1` (`lineSetting`), together with a dictionary between rational points.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
  KLOS.Neron KLOS.Ji

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-- The `k`-algebra map `k[x₀,…,xₙ] → k[X]`, `x₀ ↦ X`, `x_{i+1} ↦ aᵢ`. -/
def lineHom {n : ℕ} (a : Fin n → k) : MvPolynomial (Fin (n + 1)) k →ₐ[k] k[X] :=
  MvPolynomial.aeval (Fin.cons X (fun i => C (a i)) : Fin (n + 1) → k[X])

/-- The line `ℓ_a ∩ 𝔸ⁿ⁺¹ = Spec k[X] ⟶ ℙⁿ⁺¹`. -/
def lineMap {n : ℕ} (a : Fin n → k) : Spec (CommRingCat.of k[X]) ⟶ Pn k (n + 1) :=
  Spec.map (CommRingCat.ofHom (lineHom a).toRingHom) ≫ KLOS.Ji.chart k (n + 1)

theorem lineMap_comp {n : ℕ} (a : Fin n → k) :
    lineMap a ≫ Pn.toSpec k (n + 1) = Spec.map (CommRingCat.ofHom (algebraMap k k[X])) := by
  unfold lineMap
  rw [Category.assoc, chart_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r => (lineHom a).commutes r)

theorem evalRingHom_comp_lineHom {n : ℕ} (a : Fin n → k) (t : k) :
    (Polynomial.evalRingHom t).comp (lineHom a).toRingHom =
      (MvPolynomial.eval (Fin.cons t a : Fin (n + 1) → k) : MvPolynomial (Fin (n + 1)) k →+* k) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [lineHom]
  · refine Fin.cases ?_ (fun i => ?_) i <;> simp [lineHom]

theorem ptOfCoords_cons_eq {n : ℕ} (a : Fin n → k) (t : k) :
    ptOfCoords (Fin.cons t a : Fin (n + 1) → k) =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t)) ≫ lineMap a := by
  unfold ptOfCoords lineMap
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext fun p => by
    simpa using (RingHom.congr_fun (evalRingHom_comp_lineHom a t) p).symm)

theorem evalRingHom_comp_uniqueAlgEquiv (t : k) :
    (Polynomial.evalRingHom t).comp
      (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv.toRingHom =
      (MvPolynomial.eval (fun _ : Fin 1 => t) : MvPolynomial (Fin 1) k →+* k) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · simp

theorem ptOfCoords_const_eq (t : k) :
    ptOfCoords (fun _ : Fin 1 => t) =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t)) ≫
        chartOf (MvPolynomial.uniqueAlgEquiv k (Fin 1)) := by
  unfold ptOfCoords chartOf
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext fun p => by
    simpa using (RingHom.congr_fun (evalRingHom_comp_uniqueAlgEquiv t) p).symm)

theorem exists_fibre_iso_of_eq {U T V S : Scheme.{u}} {π : T ⟶ U} {π' : S ⟶ V} {τ : S ⟶ T}
    {σ : V ⟶ U} (sq : IsPullback τ π' π σ) (v : Spec (CommRingCat.of k) ⟶ V)
    (u : Spec (CommRingCat.of k) ⟶ U) (hu : v ≫ σ = u) :
    ∃ e : fibre π' v ≅ fibre π u, e.hom ≫ fibreι π u = fibreι π' v ≫ τ := by
  subst hu
  exact KLOS.Ji.exists_fibre_iso sq v

/-- **The line `ℓ_a` as a `SettingPn k 1`.**  See `line_setting`. -/
theorem line_setting_aux {n : ℕ} {U T : Scheme.{u}} {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U}
    (h : SettingPn k (n + 1) U T j π) (a : Fin n → k) (t₀ : k)
    (u₀ : RatPt (j ≫ Pn.toSpec k (n + 1)))
    (hu₀ : u₀.1 ≫ j = ptOfCoords (Fin.cons t₀ a : Fin (n + 1) → k)) :
    ∃ (Ua Ta : Scheme.{u}) (ja : Ua ⟶ Pn k 1) (πa : Ta ⟶ Ua) (ρ : Ta ⟶ T),
      ρ ≫ π ≫ j ≫ Pn.toSpec k (n + 1) = πa ≫ ja ≫ Pn.toSpec k 1 ∧
      SettingPn k 1 Ua Ta ja πa ∧ (∀ x : Ua.picardGroup, IsOfFinAddOrder x) ∧
      ∀ (t : k) (u : RatPt (j ≫ Pn.toSpec k (n + 1))),
        u.1 ≫ j = ptOfCoords (Fin.cons t a : Fin (n + 1) → k) →
        ∃ (u' : RatPt (ja ≫ Pn.toSpec k 1)), u'.1 ≫ ja = ptOfCoords (fun _ : Fin 1 => t) ∧
          ∃ e : fibre πa u'.1 ≅ fibre π u.1, e.hom ≫ fibreι π u.1 = fibreι πa u'.1 ≫ ρ := by
  haveI := h.isOpenImmersion
  set ec := MvPolynomial.uniqueAlgEquiv k (Fin 1) with hec
  have pb : IsPullback (pullback.fst π (pullback.fst j (lineMap a)))
      (pullback.snd π (pullback.fst j (lineMap a))) π (pullback.fst j (lineMap a)) :=
    IsPullback.of_hasPullback _ _
  have hfam := h.fam.of_isPullback pb
  -- evaluation points
  have hpt : ∀ (t : k) (u : Spec (CommRingCat.of k) ⟶ U),
      u ≫ j = ptOfCoords (Fin.cons t a : Fin (n + 1) → k) →
      ∃ w : Spec (CommRingCat.of k) ⟶ pullback j (lineMap a),
        w ≫ pullback.fst j (lineMap a) = u ∧
        w ≫ pullback.snd j (lineMap a) = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t)) :=
    fun t u hu => ⟨pullback.lift u _ (hu.trans (ptOfCoords_cons_eq a t)),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  refine ⟨pullback j (lineMap a), pullback π (pullback.fst j (lineMap a)),
    pullback.snd j (lineMap a) ≫ chartOf ec, pullback.snd _ _, pullback.fst _ _, ?_, ?_, ?_, ?_⟩
  · have c1 := pullback.condition (f := π) (g := pullback.fst j (lineMap a))
    have c2 := pullback.condition (f := j) (g := lineMap a)
    have c1' : pullback.fst π (pullback.fst j (lineMap a)) ≫ π ≫ j ≫ Pn.toSpec k (n + 1) =
        pullback.snd π (pullback.fst j (lineMap a)) ≫ pullback.fst j (lineMap a) ≫ j ≫
          Pn.toSpec k (n + 1) := by
      rw [← Category.assoc, c1, Category.assoc]
    have c2' : pullback.fst j (lineMap a) ≫ j ≫ Pn.toSpec k (n + 1) =
        pullback.snd j (lineMap a) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k k[X])) := by
      rw [← Category.assoc, c2, Category.assoc, lineMap_comp]
    simp only [Category.assoc, chartOf_comp]
    rw [c1', c2']
  · obtain ⟨w, hw1, -⟩ := hpt t₀ u₀.1 hu₀
    refine ⟨inferInstance, ⟨w.base (Classical.arbitrary _)⟩, ?_, hfam.smooth, hfam.projective,
      hfam.connected⟩
    intro hs
    exact chartOf_not_surjective ec le_rfl (Function.Surjective.of_comp
      (show Function.Surjective ((chartOf ec).base ∘ (pullback.snd j (lineMap a)).base) from hs))
  · exact fun x => isOfFinAddOrder_open_spec (pullback.snd j (lineMap a)) x
  · intro t u hu
    obtain ⟨w, hw1, hw2⟩ := hpt t u.1 hu
    have hw3 : w ≫ (pullback.snd j (lineMap a) ≫ chartOf ec) ≫ Pn.toSpec k 1 = 𝟙 _ := by
      rw [Category.assoc (pullback.snd j (lineMap a)), chartOf_comp, ← Category.assoc, hw2, ← Spec.map_comp]
      refine (congrArg Spec.map ?_).trans (Spec.map_id _)
      exact CommRingCat.hom_ext (RingHom.ext fun r => by simp)
    refine ⟨⟨w, hw3⟩, ?_, ?_⟩
    · show w ≫ pullback.snd j (lineMap a) ≫ chartOf ec = _
      rw [← Category.assoc, hw2, ptOfCoords_const_eq]
    · exact exists_fibre_iso_of_eq pb w u.1 hw1
end KLOS.Descent

end
