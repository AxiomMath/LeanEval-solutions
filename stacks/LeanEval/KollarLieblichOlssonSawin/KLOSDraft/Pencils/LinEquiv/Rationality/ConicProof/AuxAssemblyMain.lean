module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.AuxAssemblyAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.AuxAssemblyP2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.AuxAssemblyGen

set_option maxSynthPendingDepth 3

/-!
# Conic proof assembly: from a diagonal relation among a basis of `R' · P₂` to the conic
-/

@[expose] public noncomputable section

namespace KLOS.Conic.Assembly

variable {k k' : Type*} [Field k] [Field k'] [Algebra k k']

/-- Finishing step: a `k'`-basis `z` of `R' · P₂` inside `F'` with `Σ dᵢ zᵢ² = 0`, `dᵢ ∈ k` nonzero,
gives the conic. -/
theorem conic_of_diag [CharZero k] [FiniteDimensional k k'] [IsGalois k k'] (A : GalAct k k')
    (R' : RatFunc k') (hR' : R' ≠ 0) (z : Fin 3 → A.fixed) (d : Fin 3 → k)
    (hli : LinearIndependent k' (fun i => ((z i : A.fixed) : RatFunc k')))
    (hspan : Submodule.span k' (Set.range fun i => ((z i : A.fixed) : RatFunc k')) =
      (P2 k').map (LinearMap.mulLeft k' R'))
    (hd : ∀ i, d i ≠ 0)
    (hrel : ∑ i, algebraMap k A.fixed (d i) * (z i) ^ 2 = 0) :
    ∃ (a b : k) (x y : A.fixed), a ≠ 0 ∧ b ≠ 0 ∧ Transcendental k x ∧
      algebraMap k _ a * x ^ 2 + algebraMap k _ b * y ^ 2 = 1 ∧
      IntermediateField.adjoin k {x, y} = ⊤ := by
  have hz2 : z 2 ≠ 0 := fun h => hli.ne_zero 2 (by simp [h])
  have hD : ∀ i, algebraMap k A.fixed (d i) ≠ 0 := fun i => by
    simpa using hd i
  refine ⟨-d 0 / d 2, -d 1 / d 2, z 0 / z 2, z 1 / z 2, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using ⟨hd 0, hd 2⟩
  · simpa using ⟨hd 1, hd 2⟩
  · -- transcendence
    have hnc : ¬ ∃ c, (((z 0 / z 2 : A.fixed)) : RatFunc k') = RatFunc.C c := by
      rintro ⟨c, hc⟩
      have h2 : ((z 2 : A.fixed) : RatFunc k') ≠ 0 := hli.ne_zero 2
      have hc' : ((z 0 : A.fixed) : RatFunc k') = RatFunc.C c * (z 2 : A.fixed) := by
        have := hc
        push_cast at this
        rw [div_eq_iff h2] at this
        exact this
      rw [Fintype.linearIndependent_iff] at hli
      have := hli ![-1, 0, c] (by
        simp only [Fin.sum_univ_three]
        simp [hc', RatFunc.smul_eq_C_mul])
      simpa using this 0
    have h1 := RatFunc.transcendental_of_ne_C _ hnc
    have h2 : Transcendental k (((z 0 / z 2 : A.fixed)) : RatFunc k') := fun h => h1 (h.tower_top k')
    intro h
    exact h2 (by simpa using h.algebraMap (A := RatFunc k'))
  · have h2 : algebraMap k A.fixed (d 2) ≠ 0 := hD 2
    have := hz2
    simp only [Fin.sum_univ_three] at hrel
    simp only [map_div₀, map_neg]
    field_simp
    linear_combination (-1 : A.fixed) * hrel
  · have hM : IntermediateField.adjoin k {(((z 0 / z 2 : A.fixed)) : RatFunc k'),
        (((z 1 / z 2 : A.fixed)) : RatFunc k')} ≤ A.fixed := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (rfl | rfl)
      · exact (z 0 / z 2 : A.fixed).2
      · exact (z 1 / z 2 : A.fixed).2
    have hgen := adjoin_eq_top_of_basis (k := k) R' hR' (fun i => (z i : RatFunc k')) hli hspan
    have hEq := A.eq_fixed_of_adjoin_eq_top _ hM (by
      convert hgen using 3 <;> simp)
    rw [eq_top_iff]
    intro t _
    have ht : (t : RatFunc k') ∈ IntermediateField.adjoin k {(((z 0 / z 2 : A.fixed)) : RatFunc k'),
        (((z 1 / z 2 : A.fixed)) : RatFunc k')} := by rw [hEq]; exact t.2
    have himg : (IntermediateField.adjoin k {z 0 / z 2, z 1 / z 2}).map A.fixed.val =
        IntermediateField.adjoin k {(((z 0 / z 2 : A.fixed)) : RatFunc k'),
        (((z 1 / z 2 : A.fixed)) : RatFunc k')} := by
      rw [IntermediateField.adjoin_map, Set.image_pair]; rfl
    rw [← himg] at ht
    obtain ⟨s, hs, hst⟩ := ht
    have : s = t := Subtype.ext hst
    rwa [← this]

/-- The full assembly (statement of `KLOS.Conic.conic_of_galAct`). -/
theorem conic_main [CharZero k] [FiniteDimensional k k'] [IsGalois k k'] (A : GalAct k k')
    (hnc : ∃ R ∈ A.fixed, ∀ c, R ≠ RatFunc.C c) :
    ∃ (a b : k) (x y : A.fixed), a ≠ 0 ∧ b ≠ 0 ∧ Transcendental k x ∧
      algebraMap k _ a * x ^ 2 + algebraMap k _ b * y ^ 2 = 1 ∧
      IntermediateField.adjoin k {x, y} = ⊤ := by
  haveI : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  haveI : CharZero A.fixed := charZero_of_injective_algebraMap (algebraMap k A.fixed).injective
  obtain ⟨R, hRF, hRnc⟩ := hnc
  have hR'0 : ratDeriv k' R ≠ 0 := fun h => by
    obtain ⟨c, hc⟩ := exists_C_eq_of_ratDeriv_eq_zero h
    exact hRnc c hc
  set R' := ratDeriv k' R with hR'
  have hdim : Module.finrank k' (GalAct.S R) = 3 := GalAct.finrank_S hRnc
  haveI : FiniteDimensional k' (P2 k') := FiniteDimensional.span_of_finite k' (by simp)
  haveI : FiniteDimensional k' (GalAct.S R) :=
    inferInstanceAs (FiniteDimensional k' ((P2 k').map (LinearMap.mulLeft k' (ratDeriv k' R))))
  obtain ⟨n, w, hwli, hwspan⟩ := A.exists_fixed_basis (GalAct.S R) (fun g s hs => A.S_stable hRF g s hs)
  have hn : n = 3 := by
    have := finrank_span_eq_card hwli
    rw [hwspan, hdim] at this
    simpa using this.symm
  subst hn
  have hwspan' : Submodule.span k' (Set.range fun i => ((w i : A.fixed) : RatFunc k')) =
      (P2 k').map (LinearMap.mulLeft k' R') := hwspan
  have hwmem : ∀ i, ((w i : A.fixed) : RatFunc k') ∈ (P2 k').map (LinearMap.mulLeft k' R') :=
    fun i => hwspan' ▸ Submodule.subset_span ⟨i, rfl⟩
  -- the six products
  let u : Fin 6 → A.fixed := ![w 0 * w 0, w 0 * w 1, w 0 * w 2, w 1 * w 1, w 1 * w 2, w 2 * w 2]
  have hnd : ¬ LinearIndependent k u := fun h => by
    have := A.linearIndependent_of_fixed u h
    refine products_not_linearIndependent R' (fun i => (w i : RatFunc k')) hwmem ?_
    have e : (fun i => ((u i : A.fixed) : RatFunc k')) =
        ![(w 0 : RatFunc k') * w 0, w 0 * w 1, w 0 * w 2, w 1 * w 1, w 1 * w 2, w 2 * w 2] := by
      ext i; fin_cases i <;> simp [u]
    rwa [e] at this
  rw [Fintype.not_linearIndependent_iff] at hnd
  obtain ⟨c, hc, i0, hi0⟩ := hnd
  simp only [Fin.sum_univ_six, u] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  let Bm : Matrix (Fin 3) (Fin 3) k :=
    !![c 0, c 1 / 2, c 2 / 2; c 1 / 2, c 3, c 4 / 2; c 2 / 2, c 4 / 2, c 5]
  have hBsymm : Bm.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Bm]
  have hrelF : ∑ i, ∑ j, algebraMap k A.fixed (Bm i j) * (w i * w j) = 0 := by
    simp only [Fin.sum_univ_three, Bm]
    simp only [Algebra.smul_def] at hc
    simp [map_div₀, map_ofNat]
    linear_combination hc
  have hCsymm : (Bm.map (algebraMap k k')).IsSymm := by
    ext i j; simpa using congrArg (algebraMap k k') (congrFun (congrFun hBsymm j) i).symm
  have hC0 : Bm.map (algebraMap k k') ≠ 0 := by
    intro h
    apply hi0
    have h' : ∀ i j, Bm i j = 0 := fun i j => by
      have := congrFun (congrFun h i) j
      simpa using this
    have h0 := h' 0 0
    have h1 := h' 0 1
    have h2 := h' 0 2
    have h3 := h' 1 1
    have h4 := h' 1 2
    have h5 := h' 2 2
    simp [Bm] at h0 h1 h2 h3 h4 h5
    fin_cases i0 <;> simp [h0, h1, h2, h3, h4, h5]
  have hrelK : ∑ i, ∑ j, (Bm.map (algebraMap k k')) i j • (((w i : A.fixed) : RatFunc k') *
      ((w j : A.fixed) : RatFunc k')) = 0 := by
    have := congrArg (fun t : A.fixed => (t : RatFunc k')) hrelF
    simpa [Matrix.map_apply, algebraMap_smul, Algebra.smul_def, ← GalAct.algebraMap_eq_C] using this
  have hCdet := det_ne_zero_of_relation R' hR'0 (fun i => (w i : RatFunc k')) hwli hwspan' _ hCsymm
    hC0 hrelK
  have hBdet : Bm.det ≠ 0 := by
    intro h
    apply hCdet
    have : (Bm.map (algebraMap k k')) = (algebraMap k k').mapMatrix Bm := rfl
    rw [this, ← RingHom.map_det, h, map_zero]
  obtain ⟨T, d, hT, hd, hdiag⟩ := exists_diag_relation Bm hBsymm hBdet w hrelF
  set z : Fin 3 → A.fixed := fun i => ∑ j, algebraMap k A.fixed (T i j) * w j with hz
  have hzK : ∀ i, ((z i : A.fixed) : RatFunc k') =
      ∑ j, (T.map (algebraMap k k')) i j • ((w j : A.fixed) : RatFunc k') := by
    intro i
    simp [hz, Matrix.map_apply, algebraMap_smul, Algebra.smul_def, ← GalAct.algebraMap_eq_C]
  have hTdet : (T.map (algebraMap k k')).det ≠ 0 := by
    have : (T.map (algebraMap k k')) = (algebraMap k k').mapMatrix T := rfl
    rw [this, ← RingHom.map_det]
    simpa using hT
  have hzli : LinearIndependent k' (fun i => ((z i : A.fixed) : RatFunc k')) := by
    have := linearIndependent_matrix_comb (R := k') _ hwli (T.map (algebraMap k k')) hTdet
    have e : (fun i => ((z i : A.fixed) : RatFunc k')) =
        fun i => ∑ j, (T.map (algebraMap k k')) i j • ((w j : A.fixed) : RatFunc k') := funext hzK
    rw [e]; exact this
  have hzle : Submodule.span k' (Set.range fun i => ((z i : A.fixed) : RatFunc k')) ≤
      Submodule.span k' (Set.range fun i => ((w i : A.fixed) : RatFunc k')) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show ((z i : A.fixed) : RatFunc k') ∈ _
    rw [hzK]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hzspan : Submodule.span k' (Set.range fun i => ((z i : A.fixed) : RatFunc k')) =
      (P2 k').map (LinearMap.mulLeft k' R') := by
    rw [← hwspan']
    haveI : FiniteDimensional k' (Submodule.span k' (Set.range fun i => ((w i : A.fixed) : RatFunc k'))) :=
      FiniteDimensional.span_of_finite k' (Set.finite_range _)
    apply Submodule.eq_of_le_of_finrank_eq hzle
    rw [finrank_span_eq_card hzli, finrank_span_eq_card hwli]
  exact conic_of_diag A R' hR'0 z d hzli hzspan hd (by simpa [hz] using hdiag)

end KLOS.Conic.Assembly

end
