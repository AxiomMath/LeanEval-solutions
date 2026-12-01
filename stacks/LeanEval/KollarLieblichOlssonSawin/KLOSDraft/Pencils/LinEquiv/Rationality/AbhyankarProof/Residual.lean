module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.Defs

set_option maxSynthPendingDepth 3

/-!
# Abhyankar, step 4: `t` with transcendental residue forces `F ⊆ W` (node C2)

Let `W` be a valuation subring of `K` containing `k`, and `t ∈ F ∩ W` whose residue `t̄ ∈ κ(W)` is
transcendental over a subfield `L ⊇ k̄` of `κ(W)`.  Then every nonzero polynomial `c(t)`, `c ∈ k[X]`,
is a unit of `W` (its residue is `c(t̄) ≠ 0`).  If `g ∈ F` with `g ∉ W`, then `h = g⁻¹ ∈ 𝔪_W`; as `F` is
algebraic over `k(t)` (`trdeg_k F = 1`, `t` transcendental), `g` satisfies `Σ_{i ≤ n} c_i(t) g^i = 0`
with `c_n ≠ 0`; multiplying by `h^n` gives `c_n(t) = −Σ_{i<n} c_i(t) h^{n−i} ∈ 𝔪_W`, contradicting
that `c_n(t)` is a unit.  So `F ⊆ W`, i.e. the residue map embeds `F` in `κ(W)`.
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Abh

open IsLocalRing

theorem aeval_isUnit {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K]
    (W : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ W)
    (L : Subfield (ResidueField W))
    (hL : ∀ c : k, residue W ⟨algebraMap k K c, hk c⟩ ∈ L) (t : K) (htW : t ∈ W)
    (hres : Transcendental L (residue W ⟨t, htW⟩)) (P : Polynomial k) (hP : P ≠ 0) :
    ∃ h : Polynomial.aeval t P ∈ W, IsUnit (⟨Polynomial.aeval t P, h⟩ : W) := by
  let ρ0 : k →+* W := (algebraMap k K).codRestrict W.toSubring hk
  let tW : W := ⟨t, htW⟩
  have h1 : (W.subtype : W →+* K) (Polynomial.eval₂ ρ0 tW P) = Polynomial.aeval t P := by
    rw [Polynomial.hom_eval₂, Polynomial.aeval_def]
    rfl
  have hmem : Polynomial.aeval t P ∈ W := h1 ▸ (Polynomial.eval₂ ρ0 tW P).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨Polynomial.aeval t P, hmem⟩ : W) = Polynomial.eval₂ ρ0 tW P := Subtype.ext h1.symm
  rw [h2]
  by_contra hnu
  have hz : residue W (Polynomial.eval₂ ρ0 tW P) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalRing.mem_maximalIdeal _).2 hnu
  let ρ : k →+* L := ((residue W).comp ρ0).codRestrict L.toSubring (fun c => hL c)
  rw [Polynomial.hom_eval₂] at hz
  have h3 : (residue W).comp ρ0 = (L.subtype).comp ρ := rfl
  rw [h3, ← Polynomial.eval₂_map] at hz
  have hne : P.map ρ ≠ 0 := by
    intro h0
    exact hP (Polynomial.map_injective ρ ρ.injective (by simpa using h0))
  apply hres
  refine ⟨P.map ρ, hne, ?_⟩
  rw [Polynomial.aeval_def]
  exact hz

theorem isAlgebraic_adjoin_singleton {k F : Type*} [Field k] [Field F] [Algebra k F]
    (h : Algebra.trdeg k F = 1) (t : F) (ht : Transcendental k t) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k {t}) F := by
  have hind : AlgebraicIndependent k (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.2 ht
  have hb := hind.isTranscendenceBasis_of_lift_trdeg_le (by rw [h]; exact Cardinal.one_lt_aleph0)
    (by simp [h])
  have := hb.isAlgebraic_field
  have hr : Set.range (fun _ : Unit => t) = {t} := Set.range_const
  rw [hr] at this
  exact this

/-- **C2.** If the residue of `t ∈ F ∩ W` is transcendental over a subfield of `κ(W)` containing the
residues of `k`, then `F ⊆ W`. -/
theorem subfield_le_valuationSubring {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K]
    (F : IntermediateField k K) (h1 : Algebra.trdeg k F = 1) (W : ValuationSubring K)
    (hk : ∀ c : k, algebraMap k K c ∈ W) (L : Subfield (ResidueField W))
    (hL : ∀ c : k, residue W ⟨algebraMap k K c, hk c⟩ ∈ L) (t : K) (htF : t ∈ F) (htW : t ∈ W)
    (hres : Transcendental L (residue W ⟨t, htW⟩)) : ∀ x ∈ F, x ∈ W := by
  have htk : Transcendental k t := by
    rintro ⟨P, hP, hPt⟩
    obtain ⟨h, hu⟩ := aeval_isUnit W hk L hL t htW hres P hP
    have : (⟨Polynomial.aeval t P, h⟩ : W) = 0 := Subtype.ext hPt
    rw [this] at hu
    exact not_isUnit_zero hu
  let t' : F := ⟨t, htF⟩
  have ht' : Transcendental k t' := fun hal =>
    htk ((isAlgebraic_algebraMap_iff (R := k) (S := F) (A := K) (a := t')
      (algebraMap F K).injective).2 hal)
  have hEF := isAlgebraic_adjoin_singleton h1 t' ht'
  let WF : ValuationSubring F := W.comap (algebraMap F K)
  have hmemWF : ∀ y : F, y ∈ WF ↔ (y : K) ∈ W := fun y => ValuationSubring.mem_comap
  have hcoe : ∀ P : Polynomial k, ((Polynomial.aeval t' P : F) : K) = Polynomial.aeval t P := by
    intro P
    exact (Polynomial.aeval_algebraMap_apply (A := F) (B := K) t' P).symm
  have hEle : ∀ y ∈ IntermediateField.adjoin k {t'}, y ∈ WF := by
    intro y hy
    rw [IntermediateField.mem_adjoin_simple_iff] at hy
    obtain ⟨r, s, rfl⟩ := hy
    rw [hmemWF]
    have hdiv : (((Polynomial.aeval t' r / Polynomial.aeval t' s : F)) : K) =
        Polynomial.aeval t r / Polynomial.aeval t s := by
      rw [← hcoe, ← hcoe]
      exact map_div₀ (algebraMap F K) _ _
    rw [hdiv]
    by_cases hs : s = 0
    · simp [hs]
    · obtain ⟨hs1, hsu⟩ := aeval_isUnit W hk L hL t htW hres s hs
      have hr : Polynomial.aeval t r ∈ W := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · exact (aeval_isUnit W hk L hL t htW hres r hr0).1
      have hinv : (Polynomial.aeval t s)⁻¹ ∈ W := by
        obtain ⟨v, hv⟩ := hsu.exists_right_inv
        have hv' : Polynomial.aeval t s * (v : K) = 1 := by
          simpa using congrArg Subtype.val hv
        have : (Polynomial.aeval t s)⁻¹ = (v : K) := by
          rw [inv_eq_of_mul_eq_one_right hv']
        rw [this]; exact v.2
      rw [div_eq_mul_inv]
      exact mul_mem hr hinv
  have main : ∀ x : F, x ∈ WF := by
    intro x
    have hint : IsIntegral (IntermediateField.adjoin k {t'}) x :=
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    obtain ⟨p, hpm, hp⟩ := hint
    let incl : (IntermediateField.adjoin k {t'}) →+* WF :=
      RingHom.codRestrict (algebraMap _ F) WF.toSubring (fun y => hEle y y.2)
    have hq : IsIntegral WF x := ⟨p.map incl, hpm.map incl, by
      rw [Polynomial.eval₂_map]
      have : (algebraMap WF F).comp incl = algebraMap (IntermediateField.adjoin k {t'}) F := rfl
      rw [this]; exact hp⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
    exact hy ▸ y.2
  intro x hx
  exact (hmemWF ⟨x, hx⟩).1 (main ⟨x, hx⟩)

end KLOS.Abh

end
