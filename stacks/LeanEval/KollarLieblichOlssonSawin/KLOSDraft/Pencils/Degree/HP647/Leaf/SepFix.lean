module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.Prime
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsSep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.LinAlg

set_option maxSynthPendingDepth 3

/-!
# Corrected (true) forms of `exists_mem_not_vanish` / `genV_not_vanish`

`exists_mem_not_vanish` and `genV_not_vanish` of `Separating.lean` are **false** for a merely very
ample `E` (see the docstring of `exists_mem_not_vanish_counterexample` below); they hold when `E` is
sufficiently ample.  Here we give the true versions:

* `genV_not_vanish_of_sep`: given the separation hypothesis `hsep`, a general `s ∈ V_p` does not
  vanish at `q`;
* `RatioTrdeg.two_le_finrank`: `RatioTrdeg V → 2 ≤ finrank V`;
* `exists_sep_of_large` : for `D` locally principal with very ample models of all multiples
  `m • D`, separation of `p` from every `q ≠ p` holds for `m ≫ 0` (Stacks 0FD5,
  `exists_theta_nonvanishing`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem genV_not_vanish_of_sep (hX : NPVar X k f) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E) (q : X) (V : Submodule k (L k E))
    (_ : ∃ s ∈ V, (s : X.functionField) ≠ 0 ∧ q ∉ (divisorOf (s : X.functionField) + E).supp),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := V)
      (fun s => q ∉ (divisorOf ((s : L k E) : X.functionField) + E).supp) := by
  letI := functionFieldAlgebra f
  intro S Mo q V ⟨s0, hs0V, hs0, hs0q⟩
  haveI := Mo.toSheafModel.finiteDimensional
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  have hs0' : s0 ≠ 0 := fun h => hs0 (by simp [h])
  let W : Submodule k V := (Mo.toSheafModel.vanishAt q).comap V.subtype
  have hnot : (⟨s0, hs0V⟩ : V) ∉ W := fun h =>
    hs0q ((Mo.toSheafModel.mem_vanishAt_iff_mem_supp q hs0').1 h)
  obtain ⟨l, hl, hlW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  haveI : FiniteDimensional k V := inferInstance
  have hpoly : Bertini.Tuple.IsPolyFn (k := k) (V := V) l := isPolyFn_linear l
  refine (hpoly.isGeneral_ne_zero ⟨_, hl⟩).mono fun s hs => ?_
  have hsW : s ∉ W := fun h => hs (by
    have : l s ∈ W.map l := Submodule.mem_map_of_mem h
    rw [hlW] at this; exact (Submodule.mem_bot k).1 this)
  have hs0 : ((s : L k E) : X.functionField) ≠ 0 := fun h => hs (by
    have : s = 0 := Subtype.ext (Subtype.ext h)
    simp [this])
  intro hmem
  exact hsW ((Mo.toSheafModel.mem_vanishAt_iff_mem_supp q (f := (s : L k E))
    (fun h => hs0 (by simp [h]))).2 hmem)

theorem RatioTrdeg.two_le_finrank (hX : NPVar X k f) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E) (V : Submodule k (L k E)), RatioTrdeg V →
    2 ≤ Module.finrank k V := by
  letI := functionFieldAlgebra f
  intro S Mo V hR
  haveI := Mo.toSheafModel.finiteDimensional
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 (by omega : Module.finrank k V ≤ 1)
  have hbot : ratioField V = ⊥ := by
    refine le_bot_iff.1 ?_
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro x ⟨a, ha, b, hb, hb0, rfl⟩
    obtain ⟨c, hc⟩ := hv ⟨a, ha⟩
    obtain ⟨d, hd⟩ := hv ⟨b, hb⟩
    have hca : (a : X.functionField) = algebraMap k _ c * (((v : V) : L k E) : X.functionField) := by
      have := congrArg (fun w : V => ((w : L k E) : X.functionField)) hc
      simp only [Submodule.coe_smul, Algebra.smul_def] at this
      exact this.symm
    have hdb : (b : X.functionField) = algebraMap k _ d * (((v : V) : L k E) : X.functionField) := by
      have := congrArg (fun w : V => ((w : L k E) : X.functionField)) hd
      simp only [Submodule.coe_smul, Algebra.smul_def] at this
      exact this.symm
    have hd0 : algebraMap k X.functionField d ≠ 0 := fun h => hb0 (by rw [hdb, h, zero_mul])
    have hv0 : (((v : V) : L k E) : X.functionField) ≠ 0 := fun h => hb0 (by rw [hdb, h, mul_zero])
    show _ ∈ (⊥ : IntermediateField k X.functionField)
    rw [IntermediateField.mem_bot]
    refine ⟨c / d, ?_⟩
    rw [hca, hdb, map_div₀]
    field_simp
  unfold RatioTrdeg at hR
  rw [hbot] at hR
  haveI : Algebra.IsAlgebraic k (⊥ : IntermediateField k X.functionField) :=
    (IntermediateField.botEquiv k X.functionField).symm.isAlgebraic
  rw [_root_.trdeg_eq_zero (R := k)] at hR
  exact absurd hR (by norm_num)

/-- Separation for sufficiently ample multiples (Stacks 0FD5): for `m ≫ 0` and every `q ≠ p` there is
a nonzero `s ∈ V_p ⊆ L(m D)` not vanishing at `q`. -/
theorem exists_sep_of_large (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (D : Div X) (hD : D.IsLocPrincipal)
    (hmodel : ∀ m : ℕ, 1 ≤ m → VeryAmpleModel S (m • D)) (p : X) (hp : IsClosed ({p} : Set X)),
    ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : 1 ≤ m), m₀ ≤ m → ∀ q : X, q ≠ p →
      ∃ s : L k (m • D), s ∈ (hmodel m hm).toSheafModel.vanishAt p ∧ (s : X.functionField) ≠ 0 ∧
        q ∉ (divisorOf (s : X.functionField) + m • D).supp := by
  letI := functionFieldAlgebra f
  intro S D hD hmodel p hp
  haveI := isNormal_of_isNormalScheme hX.normal
  haveI := OD_isInvertibleModule hD
  obtain ⟨m₀, h⟩ := exists_theta_nonvanishing (hD := hD) (hmodel := hmodel) (z := p) (hz := hp)
  refine ⟨m₀, fun m hm hmm q hq => ?_⟩
  obtain ⟨v, hv⟩ := h m hm hmm q hq
  have hs0 : theta hD hmodel p hp m hm v ≠ 0 := by
    intro h0; rw [h0] at hv; exact hv (Submodule.zero_mem _)
  refine ⟨_, theta_mem_vanishAt hD hmodel m hm v, fun h => hs0 (Subtype.ext h), fun hmem => hv ?_⟩
  exact ((hmodel m hm).toSheafModel.mem_vanishAt_iff_mem_supp q hs0).2 hmem

end KLOS.HP647.Leaf

end
