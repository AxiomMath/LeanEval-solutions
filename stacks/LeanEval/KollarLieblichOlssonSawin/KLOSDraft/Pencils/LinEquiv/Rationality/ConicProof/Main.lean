module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.Transport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.Spread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.Geometric

set_option maxSynthPendingDepth 3

/-!
# Conic proof: assembly of `isConic_of_isGeomRational`

`E ⊗ F → E(X)`  ⟶(fg, specialisation)⟶  `F ↪ k'(X)`, `k'/k` finite Galois  ⟶(Lüroth, `C4iii`)⟶
`Frac (k' ⊗ F) ≅ k'(X)`  ⟶(Galois descent)⟶  `F = k(x,y)`, `a x² + b y² = 1`.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u v w

namespace KLOS.Conic

/-- Lifting a generation statement from `↥F` to `K`. -/
lemma adjoin_lift {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (x y : F) (h : IntermediateField.adjoin k {x, y} = ⊤) :
    F = IntermediateField.adjoin k {(x : K), (y : K)} := by
  have h2 := congrArg (IntermediateField.map F.val) h
  rw [IntermediateField.adjoin_map] at h2
  have h3 : F.val '' {x, y} = {(x : K), (y : K)} := by
    simp [Set.image_insert_eq]
  rw [h3] at h2
  rw [h2]
  ext z
  simp [IntermediateField.mem_map]

/-- A transcendental element exists when `trdeg = 1` (else `F/k` is algebraic, `trdeg = 0`;
e.g. `Algebra.IsAlgebraic.trdeg_le_cardinalMk` with `s = ∅`). -/
lemma exists_transcendental {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (h1 : Algebra.trdeg k F = 1) : ∃ f : F, Transcendental k f := by
  by_contra hcon
  push Not at hcon
  have : Algebra.IsAlgebraic k F := ⟨fun f => by
    by_contra h; exact hcon f h⟩
  have h0 : Algebra.trdeg k F = 0 := trdeg_eq_zero
  rw [h0] at h1
  exact zero_ne_one h1

theorem conic_of_geom_data {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K] [CharZero k]
    (F : IntermediateField k K) (h1 : Algebra.trdeg k F = 1)
    (halg : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F))
    {E : Type w} [Field E] [Algebra k E] [IsDomain (E ⊗[k] F)]
    (e : FractionRing (E ⊗[k] F) ≃ₐ[E] RatFunc E) :
    ∃ (a b : k) (x y : K), a ≠ 0 ∧ b ≠ 0 ∧ Transcendental k x ∧
      algebraMap k _ a * x ^ 2 + algebraMap k _ b * y ^ 2 = 1 ∧
      F = IntermediateField.adjoin k {x, y} := by
  obtain ⟨f, hf⟩ := exists_transcendental h1
  have hfk : f ∉ Set.range (algebraMap k F) := by
    rintro ⟨c, rfl⟩
    exact hf (isAlgebraic_algebraMap c)
  have hι : ∃ f : F, (embedAlg e) f ∉ Set.range (algebraMap E (RatFunc E)) := by
    refine ⟨f, fun ⟨c, hc⟩ => embed_nonconst e hfk c ?_⟩
    have h2 : algebraMap E (RatFunc E) c = RatFunc.C c := by rw [RatFunc.algebraMap_eq_C]
    exact hc.symm.trans h2
  obtain ⟨s, hs⟩ := fg_of_embedding h1 (embedAlg e) hι
  obtain ⟨k', _, _, _, _, ι', f', hf'⟩ := exists_finite_galois_embedding h1 s hs (embedAlg e) hι
  have hfg : (⊤ : IntermediateField k F).FG := ⟨s, hs⟩
  haveI : IsDomain (k' ⊗[k] F) := by
    letI : Algebra k' (AlgebraicClosure k') := inferInstance
    haveI : IsDomain (AlgebraicClosure k' ⊗[k] F) :=
      KLOS.Abh.isDomain_tensor_of_algebraicallyClosed halg hfg (AlgebraicClosure k')
    let φ : k' ⊗[k] F →ₐ[k] AlgebraicClosure k' ⊗[k] F :=
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k k' (AlgebraicClosure k')) (AlgHom.id k F)
    have hφ : Function.Injective φ :=
      TensorProduct.map_injective_of_flat_flat (IsScalarTower.toAlgHom k k' (AlgebraicClosure k')).toLinearMap
        (AlgHom.id k F).toLinearMap (RingHom.injective _) Function.injective_id
    exact hφ.isDomain φ
  obtain ⟨e'⟩ := KLOS.Abh.nonempty_equiv_ratFunc_of_embedding h1 halg ι' ⟨f', hf'⟩
  obtain ⟨a, b, x, y, ha, hb, hx, hrel, hgen⟩ :=
    conic_of_rational e' ⟨f, embed_nonconst e' hfk⟩
  refine ⟨a, b, (x : K), (y : K), ha, hb, ?_, ?_, adjoin_lift F x y hgen⟩
  · intro hxa
    exact hx ((isAlgebraic_algHom_iff F.val (Subtype.val_injective) (a := x)).1 hxa)
  · have := congrArg (algebraMap F K) hrel
    simpa using this

end KLOS.Conic

end
