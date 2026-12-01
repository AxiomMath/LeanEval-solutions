module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.GeomRationalDef
public import Mathlib.FieldTheory.RatFunc.Luroth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.GeometricInj
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import StacksFrontier.RingTheory.GeometricallyIrreducible.SeparableClosure

set_option maxSynthPendingDepth 3

/-!
# Abhyankar, step 6: a curve embedded in a ruled field is geometrically rational (nodes C4a, C4i, C4iii, C4)

Let `F` be a function field of transcendence degree one over `k` (char 0) in which `k` is algebraically
closed, and suppose `F` embeds `k`-linearly in a field `M = L'(s)` (`s` transcendental over `L' ⊇ k`) with
image *not* contained in `L'`.  Then for `E = \bar{L'}` the ring `E ⊗_k F` is a domain (C4a, regularity of
`F/k`), there is an embedding `M ↪ E(X)` (C4i), the composite `E ⊗_k F → E(X)` is injective (C4iii, using
`E ⊗_k F` domain algebraic over `E ⊗_k k(f)` for a non-constant `f`) and Lüroth's theorem
(`RatFunc.Luroth.algEquiv`) identifies `Frac (E ⊗_k F)` with `E(X)`.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u v w

namespace KLOS.Abh

/-- **C4a.** (`F/k` regular, char `0`) `k` algebraically closed in a finitely generated `F` and
`CharZero k` imply `E ⊗_k F` is a domain for every *algebraically closed* extension `E/k`.
[Stacks 030V/037K/04KQ, EGA IV 4.3.2: separable + `k` algebraically closed in `F` ⇒ geometrically integral;
here cited from `StacksDraft.RingTheory.GeometricallyIrreducible.SeparableClosure`
(`tensorAlgClosed_perfectBase_isDomain`).] -/
theorem isDomain_tensor_of_algebraicallyClosed {k : Type u} [Field k] [CharZero k] {F : Type v}
    [Field F] [Algebra k F] (halg : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F))
    (hfg : (⊤ : IntermediateField k F).FG)
    (E : Type w) [Field E] [Algebra k E] [IsAlgClosed E] : IsDomain (E ⊗[k] F) := by
  refine tensorAlgClosed_perfectBase_isDomain k E F hfg ?_
  rw [eq_bot_iff]
  intro x hx
  have hxa : IsAlgebraic k x := (mem_separableClosure_iff.1 hx).isIntegral.isAlgebraic
  obtain ⟨c, hc⟩ := halg x hxa
  exact IntermediateField.mem_bot.2 ⟨c, hc⟩

/-- **C4i.** A field `M = L'(s)` ruled over `L'` embeds in `E(X)` for every extension `E ⊇ L'`
(`s ↦ X`); the preimage of `E` is `L'` when `E` is algebraic over `L'`. -/
theorem exists_ringHom_ratFunc {M : Type v} [Field M] (L' : Subfield M) (s : M)
    (hs : Transcendental L' s) (hM : IntermediateField.adjoin L' {s} = ⊤)
    (E : Type w) [Field E] [Algebra L' E] [Algebra.IsAlgebraic L' E] :
    ∃ j : M →+* RatFunc E, (∀ z : L', j z = algebraMap E (RatFunc E) (algebraMap L' E z)) ∧
      ∀ m : M, (∃ e : E, j m = algebraMap E (RatFunc E) e) → m ∈ L' := by
  let φ : L' →+* E := algebraMap L' E
  have hφ : Function.Injective φ := (algebraMap L' E).injective
  let e0 : RatFunc L' ≃ₐ[L'] ↥(IntermediateField.adjoin L' {s}) :=
    RatFunc.algEquivOfTranscendental s hs
  let e1 : ↥(IntermediateField.adjoin L' {s}) ≃ₐ[L'] M :=
    (IntermediateField.equivOfEq hM).trans IntermediateField.topEquiv
  let e : RatFunc L' ≃ₐ[L'] M := e0.trans e1
  let g : Polynomial L' →+* RatFunc E :=
    (algebraMap (Polynomial E) (RatFunc E)).comp (Polynomial.mapRingHom φ)
  have hg : Function.Injective g :=
    (IsFractionRing.injective (Polynomial E) (RatFunc E)).comp (Polynomial.map_injective φ hφ)
  let k0 : RatFunc L' →+* RatFunc E := IsFractionRing.lift hg
  have hk0 : ∀ p : Polynomial L', k0 (algebraMap (Polynomial L') (RatFunc L') p) = g p :=
    fun p => IsFractionRing.lift_algebraMap hg p
  have hC : ∀ z : L', k0 (algebraMap L' (RatFunc L') z) =
      algebraMap E (RatFunc E) (φ z) := by
    intro z
    have h1 : algebraMap L' (RatFunc L') z =
        algebraMap (Polynomial L') (RatFunc L') (Polynomial.C z) :=
      IsScalarTower.algebraMap_apply L' (Polynomial L') (RatFunc L') z
    have h2 : algebraMap E (RatFunc E) (φ z) =
        algebraMap (Polynomial E) (RatFunc E) (Polynomial.C (φ z)) :=
      IsScalarTower.algebraMap_apply E (Polynomial E) (RatFunc E) (φ z)
    rw [h1, hk0, h2]
    simp [g]
  refine ⟨k0.comp e.symm.toRingEquiv.toRingHom, ?_, ?_⟩
  · intro z
    show k0 (e.symm (algebraMap L' M z)) = _
    rw [e.symm.commutes z, hC]
  · rintro m ⟨c, hc⟩
    have hkf : k0 (e.symm m) = algebraMap E (RatFunc E) c := hc
    set f := e.symm m with hf
    have hm : m = e f := by simp [f]
    have hnd := RatFunc.num_div_denom f
    have hden0 : algebraMap (Polynomial L') (RatFunc L') f.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L') (RatFunc L'))).2
        (RatFunc.denom_ne_zero f)
    have h1 : algebraMap (Polynomial L') (RatFunc L') f.num =
        f * algebraMap (Polynomial L') (RatFunc L') f.denom := by
      exact (div_eq_iff hden0).1 hnd
    have h2 := congrArg k0 h1
    rw [hk0, map_mul, hk0, hkf] at h2
    have h3 : algebraMap (Polynomial E) (RatFunc E) (Polynomial.map φ f.num) =
        algebraMap (Polynomial E) (RatFunc E) (Polynomial.C c * Polynomial.map φ f.denom) := by
      have hCc : algebraMap E (RatFunc E) c =
          algebraMap (Polynomial E) (RatFunc E) (Polynomial.C c) :=
        IsScalarTower.algebraMap_apply E (Polynomial E) (RatFunc E) c
      rw [map_mul, ← hCc]
      simpa [g] using h2
    have h4 := IsFractionRing.injective (Polynomial E) (RatFunc E) h3
    obtain ⟨i, hi⟩ : ∃ i, f.denom.coeff i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact RatFunc.denom_ne_zero f (Polynomial.ext fun n => by simpa using hcon n)
    set cL : L' := f.num.coeff i / f.denom.coeff i with hcL
    have hcoef : ∀ j, φ (f.num.coeff j) = c * φ (f.denom.coeff j) := fun j => by
      have := congrArg (fun p => Polynomial.coeff p j) h4
      simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul] using this
    have hc' : c = φ cL := by
      have hi' : φ (f.denom.coeff i) ≠ 0 := by simpa using hi
      rw [hcL, map_div₀]
      field_simp
      rw [hcoef i]
    have h5 : f.num = Polynomial.C cL * f.denom := by
      refine Polynomial.ext fun j => hφ ?_
      rw [hcoef j, hc']
      simp [Polynomial.coeff_C_mul]
    have h6 : f = algebraMap L' (RatFunc L') cL := by
      have h7 : algebraMap (Polynomial L') (RatFunc L') f.num =
          algebraMap L' (RatFunc L') cL * algebraMap (Polynomial L') (RatFunc L') f.denom := by
        rw [h5, map_mul, IsScalarTower.algebraMap_apply L' (Polynomial L') (RatFunc L') cL]
        rfl
      exact mul_right_cancel₀ hden0 (h1.symm.trans h7)
    rw [hm, h6, AlgEquiv.commutes]
    exact cL.2

/-- **C4iii.** (injectivity + Lüroth) If `E ⊗_k F` is a domain and `ι : F →ₐ[k] E(X)` has non-constant
image of some element, then `Frac (E ⊗_k F) ≃ₐ[E] E(X)`.  Proof: `φ : E ⊗_k F → E(X)` is injective
(`ker φ` is a prime of the domain `E ⊗_k F`, which is algebraic over `B = E ⊗_k k(f)` with `φ|_B`
injective because `φ(f) ∉ E` is transcendental over `E`), so `Frac (E ⊗_k F)` embeds in `E(X)` with
image an intermediate field `E ⊊ M' ⊆ E(X)`; apply `RatFunc.Luroth.algEquiv`. -/
theorem nonempty_equiv_ratFunc_of_embedding {k : Type u} [Field k] {F : Type v} [Field F]
    [Algebra k F] (h1 : Algebra.trdeg k F = 1)
    (halg : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F)) {E : Type w} [Field E]
    [Algebra k E] [IsDomain (E ⊗[k] F)] (ι : F →ₐ[k] RatFunc E)
    (hι : ∃ f : F, ι f ∉ Set.range (algebraMap E (RatFunc E))) :
    Nonempty (FractionRing (E ⊗[k] F) ≃ₐ[E] RatFunc E) := by
  obtain ⟨f, hf⟩ := hι
  have hft : Transcendental k f := by
    intro hal
    obtain ⟨c, hc⟩ := halg f hal
    refine hf ⟨algebraMap k E c, ?_⟩
    rw [← hc, ι.commutes, IsScalarTower.algebraMap_apply k E (RatFunc E)]
  have ht : Transcendental E (ι f) := by
    refine RatFunc.transcendental_of_ne_C _ ?_
    rintro ⟨c, hc⟩
    exact hf ⟨c, by rw [hc]; rfl⟩
  let φ : E ⊗[k] F →ₐ[E] RatFunc E :=
    Algebra.TensorProduct.lift (Algebra.ofId E (RatFunc E)) ι (fun _ _ => Commute.all _ _)
  have hφ : φ ((1 : E) ⊗ₜ[k] f) = ι f := by simp [φ]
  have hinj : Function.Injective φ :=
    C4.injective_of_transcendental h1 hft φ (by rw [hφ]; exact ht)
  let ψ : FractionRing (E ⊗[k] F) →ₐ[E] RatFunc E := IsFractionRing.liftAlgHom hinj
  have hψ : ∀ a : E ⊗[k] F, ψ (algebraMap (E ⊗[k] F) _ a) = φ a :=
    fun a => IsFractionRing.lift_algebraMap (g := φ.toRingHom) hinj a
  have hne : ψ.fieldRange ≠ ⊥ := by
    intro hbot
    have hmem : ι f ∈ ψ.fieldRange :=
      ⟨algebraMap (E ⊗[k] F) _ ((1 : E) ⊗ₜ[k] f), by
        show ψ _ = _
        rw [hψ, hφ]⟩
    rw [hbot, IntermediateField.mem_bot] at hmem
    exact hf hmem
  exact ⟨(AlgEquiv.ofInjectiveField ψ).trans (RatFunc.Luroth.algEquiv hne).symm⟩


/-- **C4** (assembly of C4a, C4i, C4iii).  If `F ⊂ K` is a function field of a curve over `k` (char 0, `k`
algebraically closed in `F`) which embeds over `k` into a ruled field `M = L'(s)` (`k ⊆ L'`, `s`
transcendental over `L'`) with image not contained in `L'`, then `F` is geometrically rational.
The algebraically closed field is `E = \bar{L'}`, which lives in the universe of `M`. -/
theorem isGeomRational_of_embedding {k : Type u} [Field k] [CharZero k] {K : Type v} [Field K]
    [Algebra k K] (F : IntermediateField k K) (h1 : Algebra.trdeg k F = 1)
    (halg : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F))
    (hfg : (⊤ : IntermediateField k F).FG) {M : Type v} [Field M]
    [Algebra k M] (L' : Subfield M) (hk : ∀ c : k, algebraMap k M c ∈ L') (s : M)
    (hs : Transcendental L' s) (hM : IntermediateField.adjoin L' {s} = ⊤) (ι : F →ₐ[k] M)
    (hι : ∃ f : F, ι f ∉ L') : IsGeomRational.{u, v, v} F := by
  letI : Algebra k L' := RingHom.toAlgebra ((algebraMap k M).codRestrict L' hk)
  haveI : IsScalarTower k L' M := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  let E := AlgebraicClosure L'
  haveI hdom : IsDomain (E ⊗[k] F) := isDomain_tensor_of_algebraicallyClosed halg hfg E
  obtain ⟨j, hj1, hj2⟩ := exists_ringHom_ratFunc L' s hs hM E
  let ι' : F →ₐ[k] RatFunc E :=
    { toRingHom := j.comp ι.toRingHom
      commutes' := fun c => by
        have h1 : ι (algebraMap k F c) = algebraMap k M c := ι.commutes c
        have h2 : (algebraMap k M c) = ((algebraMap k L' c : L') : M) := rfl
        show j (ι (algebraMap k F c)) = _
        rw [h1, h2, hj1, ← IsScalarTower.algebraMap_apply k L' E c]
        exact (IsScalarTower.algebraMap_apply k E (RatFunc E) c).symm }
  obtain ⟨f, hf⟩ := hι
  have hι' : ∃ f : F, ι' f ∉ Set.range (algebraMap E (RatFunc E)) := by
    refine ⟨f, fun hmem => hf (hj2 _ ?_)⟩
    obtain ⟨e, he⟩ := hmem
    exact ⟨e, he.symm ▸ rfl⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, hdom,
    nonempty_equiv_ratFunc_of_embedding h1 halg ι' hι'⟩

end KLOS.Abh

end
