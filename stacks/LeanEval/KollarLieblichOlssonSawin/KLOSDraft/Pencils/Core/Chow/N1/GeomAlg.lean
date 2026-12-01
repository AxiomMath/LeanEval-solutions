module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import StacksFrontier.RingTheory.GeometricallyIrreducible.SeparableClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.GeomAlgField

set_option maxSynthPendingDepth 3

/-!
# N1.1/N1.5, algebraic core: minimal primes of `E ⊗[k] Ω`

`k` a field of characteristic `0`, `E ⊇ k` a field (finitely generated over `k`), `Ω ⊇ k` an
algebraically closed field.  Let `A = algebraicClosure k E` (relative algebraic closure of `k`
in `E`).  For a prime `p` of `E ⊗[k] Ω`, the elements `a ⊗ 1` (`a ∈ A`) are algebraic over `Ω`
in the domain `E ⊗[k] Ω / p`, hence equal to `1 ⊗ τ(a)` for a unique `k`-embedding `τ : A → Ω`
(`IsTau p τ`).  A *minimal* prime is determined by `τ` (because `E ⊗_A Ω` is a domain, `A` being
algebraically closed in `E`).  Any two embeddings `A → Ω` differ by an automorphism of `Ω/k`.
-/

@[expose] public noncomputable section

open scoped TensorProduct Polynomial

universe u

namespace KLOS.Chow.N1.GeomAlg

variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E]
  {Ω : Type u} [Field Ω] [Algebra k Ω]

/-- `p` is "of type `τ`": `a ⊗ 1 ≡ 1 ⊗ τ(a) (mod p)` for all `a ∈ algebraicClosure k E`. -/
def IsTau (p : Ideal (E ⊗[k] Ω)) (τ : algebraicClosure k E →ₐ[k] Ω) : Prop :=
  ∀ a : algebraicClosure k E, (a.1 ⊗ₜ[k] (1 : Ω) - (1 : E) ⊗ₜ[k] τ a) ∈ p

theorem tmul_mem_ideal_zero (p : Ideal (E ⊗[k] Ω)) [p.IsPrime] {x : Ω}
    (h : (1 : E) ⊗ₜ[k] x ∈ p) : x = 0 := by
  by_contra hx
  apply (Ideal.IsPrime.ne_top ‹p.IsPrime›)
  rw [Ideal.eq_top_iff_one]
  have : (1 : E) ⊗ₜ[k] x * (1 : E) ⊗ₜ[k] x⁻¹ = 1 := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, hx, Algebra.TensorProduct.one_def]
  rw [← this]
  exact p.mul_mem_right _ h

theorem exists_lam [IsAlgClosed Ω] (p : Ideal (E ⊗[k] Ω)) [p.IsPrime] (a : E)
    (ha : IsAlgebraic k a) : ∃ l : Ω, a ⊗ₜ[k] (1 : Ω) - (1 : E) ⊗ₜ[k] l ∈ p := by
  have hint := ha.isIntegral
  set m := minpoly k a with hm
  have hmon : m.Monic := minpoly.monic hint
  let F := (E ⊗[k] Ω) ⧸ p
  haveI : IsDomain F := Ideal.Quotient.isDomain p
  let ι : Ω →ₐ[k] F := (Ideal.Quotient.mkₐ k p).comp Algebra.TensorProduct.includeRight
  let u : F := Ideal.Quotient.mk p (a ⊗ₜ[k] (1 : Ω))
  have hu : Polynomial.aeval u m = 0 := by
    have h1 := Polynomial.aeval_algHom_apply
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := E) (B := Ω)) a m
    have h2 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k p) (a ⊗ₜ[k] (1 : Ω)) m
    have h0 : Polynomial.aeval a m = 0 := minpoly.aeval k a
    rw [h0, map_zero] at h1
    have h1' : Polynomial.aeval (a ⊗ₜ[k] (1 : Ω) : E ⊗[k] Ω) m = 0 := by simpa using h1
    rw [h1', map_zero] at h2
    simpa [u] using h2
  have hq : (m.map (algebraMap k Ω)).Monic := hmon.map _
  have hsp := IsAlgClosed.splits (m.map (algebraMap k Ω))
  have hprod := hsp.eq_prod_roots_of_monic hq
  have hmapF : (m.map (algebraMap k Ω)).map (ι : Ω →+* F) = m.map (algebraMap k F) := by
    rw [Polynomial.map_map]; congr 1; exact ι.comp_algebraMap
  have hev : Polynomial.eval u (m.map (algebraMap k F)) = 0 := by
    rw [Polynomial.eval_map_algebraMap]; exact hu
  rw [← hmapF, hprod, Polynomial.map_multiset_prod, Multiset.map_map] at hev
  rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at hev
  obtain ⟨r, hr, hz⟩ := Multiset.mem_map.1 hev
  refine ⟨r, ?_⟩
  simp only [Function.comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hz
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
  have : (Ideal.Quotient.mk p) ((1 : E) ⊗ₜ[k] r) = ι r := rfl
  rw [this]
  exact hz

theorem eq_of_sub_mem (p : Ideal (E ⊗[k] Ω)) [p.IsPrime] {a : E} {x y : Ω}
    (hx : a ⊗ₜ[k] (1 : Ω) - (1 : E) ⊗ₜ[k] x ∈ p)
    (hy : a ⊗ₜ[k] (1 : Ω) - (1 : E) ⊗ₜ[k] y ∈ p) : x = y := by
  have := p.sub_mem hy hx
  rw [sub_sub_sub_cancel_left, ← TensorProduct.tmul_sub] at this
  exact sub_eq_zero.1 (tmul_mem_ideal_zero p this)

/-- Existence of `τ` for a prime `p` (`Ω` algebraically closed). -/
theorem exists_isTau [IsAlgClosed Ω] (p : Ideal (E ⊗[k] Ω)) [p.IsPrime] :
    ∃ τ : algebraicClosure k E →ₐ[k] Ω, IsTau p τ := by
  choose τ0 hτ0 using fun a : algebraicClosure k E =>
    exists_lam p a.1 (mem_algebraicClosure_iff.1 a.2)
  have key : ∀ a : algebraicClosure k E, ∀ x : Ω,
      a.1 ⊗ₜ[k] (1 : Ω) - (1 : E) ⊗ₜ[k] x ∈ p → x = τ0 a :=
    fun a x hx => eq_of_sub_mem p hx (hτ0 a)
  refine ⟨
    { toFun := τ0
      map_one' := (key 1 1 (by simp)).symm
      map_mul' := fun a b => by
        refine (key (a * b) _ ?_).symm
        have h1 := hτ0 a
        have h2 := hτ0 b
        have := p.add_mem (p.mul_mem_right (b.1 ⊗ₜ[k] (1 : Ω)) h1)
          (p.mul_mem_left ((1 : E) ⊗ₜ[k] τ0 a) h2)
        convert this using 1
        simp [Algebra.TensorProduct.tmul_mul_tmul, mul_sub, sub_mul]
      map_zero' := (key 0 0 (by simp)).symm
      map_add' := fun a b => by
        refine (key (a + b) _ ?_).symm
        have := p.add_mem (hτ0 a) (hτ0 b)
        convert this using 1
        simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
      commutes' := fun c => by
        refine (key _ _ ?_).symm
        simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul'] }, ?_⟩
  intro a
  exact hτ0 a

/-- Uniqueness of `τ`. -/
theorem isTau_unique (p : Ideal (E ⊗[k] Ω)) [p.IsPrime]
    {τ τ' : algebraicClosure k E →ₐ[k] Ω} (h : IsTau p τ) (h' : IsTau p τ') : τ = τ' :=
  AlgHom.ext fun a => eq_of_sub_mem p (h a) (h' a)

theorem fg_top_over_closure [Algebra.EssFiniteType k E] :
    (⊤ : IntermediateField (algebraicClosure k E) E).FG := by
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k E
  exact ⟨s, IntermediateField.adjoin_eq_top_of_adjoin_eq_top k hs⟩

theorem sepClosure_bot : separableClosure (algebraicClosure k E) E = ⊥ := by
  refine bot_unique fun x hx => ?_
  have h1 : IsAlgebraic (algebraicClosure k E) x :=
    (mem_separableClosure_iff.1 hx).isIntegral.isAlgebraic
  have h2 : IsAlgebraic k x := h1.restrictScalars k
  rw [IntermediateField.mem_bot]
  exact ⟨⟨x, mem_algebraicClosure_iff.2 h2⟩, rfl⟩

/-- A minimal prime of `E ⊗[k] Ω` is determined by its `τ`
(`E ⊗_{A,τ} Ω` is a domain: `tensorAlgClosed_perfectBase_isDomain`). -/
theorem eq_of_isTau [CharZero k] [IsAlgClosed Ω] [Algebra.EssFiniteType k E]
    {p p' : Ideal (E ⊗[k] Ω)} (hp : p ∈minimalPrimes (E ⊗[k] Ω))
    (hp' : p' ∈ minimalPrimes (E ⊗[k] Ω)) {τ : algebraicClosure k E →ₐ[k] Ω}
    (h : IsTau p τ) (h' : IsTau p' τ) : p = p' := by
  letI : Algebra (algebraicClosure k E) Ω := τ.toRingHom.toAlgebra
  haveI : IsScalarTower k (algebraicClosure k E) Ω :=
    IsScalarTower.of_algebraMap_eq fun c => (τ.commutes c).symm
  haveI : CharZero (algebraicClosure k E) :=
    charZero_of_injective_algebraMap (algebraMap k (algebraicClosure k E)).injective
  haveI : IsDomain (Ω ⊗[algebraicClosure k E] E) :=
    tensorAlgClosed_perfectBase_isDomain (algebraicClosure k E) Ω E fg_top_over_closure
      sepClosure_bot
  let ψ : E ⊗[k] Ω →ₐ[k] Ω ⊗[algebraicClosure k E] E :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeRight (R := algebraicClosure k E) (A := Ω) (B := E)).restrictScalars k)
      ((Algebra.TensorProduct.includeLeft (R := algebraicClosure k E) (S := k) (A := Ω) (B := E)))
      (fun _ _ => Commute.all _ _)
  have key : ∀ q : Ideal (E ⊗[k] Ω), q ∈ minimalPrimes (E ⊗[k] Ω) → IsTau q τ →
      q = RingHom.ker ψ := by
    intro q hq hqτ
    haveI : q.IsPrime := hq.1.1
    haveI : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
    let Q := (E ⊗[k] Ω) ⧸ q
    letI : Algebra (algebraicClosure k E) Q :=
      ((Ideal.Quotient.mk q).comp
        ((Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] Ω).toRingHom.comp
          (algebraMap (algebraicClosure k E) E))).toAlgebra
    let f : Ω →ₐ[algebraicClosure k E] Q :=
      { toRingHom := (Ideal.Quotient.mk q).comp
          (Algebra.TensorProduct.includeRight : Ω →ₐ[k] E ⊗[k] Ω).toRingHom
        commutes' := fun a => by
          show Ideal.Quotient.mk q ((1 : E) ⊗ₜ[k] τ a) = Ideal.Quotient.mk q (a.1 ⊗ₜ[k] (1 : Ω))
          rw [Ideal.Quotient.eq, ← neg_sub]
          exact q.neg_mem (hqτ a) }
    let g : E →ₐ[algebraicClosure k E] Q :=
      { toRingHom := (Ideal.Quotient.mk q).comp
          (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] Ω).toRingHom
        commutes' := fun a => rfl }
    let χ : Ω ⊗[algebraicClosure k E] E →ₐ[algebraicClosure k E] Q :=
      Algebra.TensorProduct.productMap f g
    have hχ : ∀ x, χ (ψ x) = Ideal.Quotient.mk q x := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | tmul e l =>
        have h1 : ψ (e ⊗ₜ[k] l) = l ⊗ₜ[algebraicClosure k E] e := by
          simp [ψ, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        rw [h1]
        simp only [χ, Algebra.TensorProduct.productMap_apply_tmul]
        show Ideal.Quotient.mk q ((1 : E) ⊗ₜ[k] l) * Ideal.Quotient.mk q (e ⊗ₜ[k] (1 : Ω)) = _
        rw [← map_mul]
        simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hle : RingHom.ker ψ ≤ q := fun x hx => by
      have := hχ x
      rw [RingHom.mem_ker.1 hx, map_zero] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this.symm
    exact le_antisymm (hq.2 ⟨inferInstance, bot_le⟩ hle) hle
  rw [key p hp h, key p' hp' h']


/-- Any two `k`-embeddings of an algebraic extension `B/k` into an algebraically closed `Ω` differ
by an automorphism of `Ω` over `k`. -/
theorem exists_algEquiv_comp [IsAlgClosed Ω] (B : Type u) [Field B] [Algebra k B]
    [Algebra.IsAlgebraic k B] (τ τ' : B →ₐ[k] Ω) :
    ∃ σ : Ω ≃ₐ[k] Ω, ∀ b, σ (τ b) = τ' b :=
  exists_algEquiv_of_algHom B τ τ'

/-- Galois: an element of `Ω = k̄` fixed by every automorphism fixing `S` pointwise lies in `S`. -/
theorem mem_of_fixed [CharZero k] [IsAlgClosure k Ω] (S : IntermediateField k Ω) (x : Ω)
    (hx : ∀ σ : Ω ≃ₐ[k] Ω, (∀ s : S, σ s = s) → σ x = x) : x ∈ S :=
  mem_of_fixed_aux S x hx

/-- Pulling back `IsTau` along `id ⊗ φ`. -/
theorem isTau_comap {Ω' : Type u} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    {q' : Ideal (E ⊗[k] Ω')} {τ : algebraicClosure k E →ₐ[k] Ω}
    {τ' : algebraicClosure k E →ₐ[k] Ω'} (hτ : τ' = φ.comp τ) (h : IsTau q' τ') :
    IsTau (q'.comap (Algebra.TensorProduct.map (AlgHom.id k E) φ)) τ := by
  intro a
  show Algebra.TensorProduct.map (AlgHom.id k E) φ _ ∈ q'
  have := h a
  simpa [hτ] using this

end KLOS.Chow.N1.GeomAlg

end
