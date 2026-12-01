module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DepthGenF
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DepthGenRHelpers

set_option maxSynthPendingDepth 3

/-!
# Leaf R and the depth jump `depth T_Q ≥ depth T_ζ + dim (T/ζ)_Q`
`exists_depth_generization` is assembled from leaf F (`DepthGenF.lean`) and leaf R.
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.SmoothCI.S2

/-- **Leaf R** (spreading out a maximal regular sequence): if `a₁,…,a_n ∈ ζ` is a regular sequence on
`T_ζ` of length `n = depth T_ζ` (lifted to `T`), then after inverting some `g ∉ ζ` it is regular on `T_g`,
so for primes `Q ⊇ ζ` with `g ∉ Q` one has `depth T_Q = n + depth (T/(a))_Q`.
(Kernels of the multiplication by `a_i` on the finitely generated modules `T/(a_{<i})` vanish at `ζ`
hence are killed by some `g_i ∉ ζ`; `depth (M/aM) = depth M - 1` for `M`-regular `a` in the maximal ideal,
StacksDraft `Depth/...`.) -/
theorem exists_regular_sequence_generization {T : Type*} [CommRing T] [IsNoetherianRing T]
    (ζ : Ideal T) [ζ.IsPrime] :
    ∃ (n : ℕ) (a : Fin n → T) (ha : ∀ i, a i ∈ ζ), depthAt T ζ = n ∧
      ∃ g : T, g ∉ ζ ∧ ∀ (Q : Ideal T) [Q.IsPrime] (hζ : ζ ≤ Q), g ∉ Q →
        depthAt T Q = n + depthQuot (Ideal.span (Set.range a)) Q
          (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hζ (ha i))) :=
  DepthGenR.exists_regular_sequence_generization_aux ζ

/-- **Leaf DG** (assemble from leaves F and R, applying F to `T̄ = T/(a)` with the prime `ζ T̄`, and
transporting `locQuot (ζ T̄) Q̄ ≅ locQuot ζ Q` along `(T/(a))/ζ̄ ≅ T/ζ`). -/
theorem exists_depth_generization {k T : Type*} [Field k] [CommRing T] [Algebra k T]
    [Algebra.FiniteType k T] (ζ : Ideal T) [ζ.IsPrime] :
    ∃ g : T, g ∉ ζ ∧ ∀ (Q : Ideal T) [Q.IsPrime] (hζ : ζ ≤ Q), g ∉ Q →
      depthAt T ζ + ringKrullDim (locQuot ζ Q hζ) ≤ depthAt T Q := by
  haveI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  obtain ⟨n, a, ha, hdep, gR, hgR, hR⟩ := exists_regular_sequence_generization ζ
  set J : Ideal T := Ideal.span (Set.range a) with hJdef
  have hJζ : J ≤ ζ := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ha i)
  haveI hζbar : (ζ.map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hJζ
  obtain ⟨gbar, hgbar, hF⟩ := exists_dim_le_depth_generization (k := k) (B := T ⧸ J)
    (ζ.map (Ideal.Quotient.mk J))
  obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective gbar
  have hg'ζ : g' ∉ ζ := fun h => hgbar (Ideal.mem_map_of_mem _ h)
  refine ⟨gR * g', ‹ζ.IsPrime›.mul_notMem hgR hg'ζ, fun Q _ hζQ hgQ => ?_⟩
  have hgRQ : gR ∉ Q := fun h => hgQ (Q.mul_mem_right _ h)
  have hg'Q : g' ∉ Q := fun h => hgQ (Q.mul_mem_left _ h)
  have hJQ : J ≤ Q := hJζ.trans hζQ
  haveI hQbar : (Q.map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hJQ
  have hle : ζ.map (Ideal.Quotient.mk J) ≤ Q.map (Ideal.Quotient.mk J) := Ideal.map_mono hζQ
  have hgbQ : Ideal.Quotient.mk J g' ∉ Q.map (Ideal.Quotient.mk J) := fun h =>
    hg'Q ((Ideal.mem_quotient_iff_mem hJQ).1 h)
  have h1 := hF (Q.map (Ideal.Quotient.mk J)) hle hgbQ
  rw [hR Q hζQ hgRQ, hdep]
  rw [← DepthGenR.ringKrullDim_locQuot_map J ζ Q hJζ hζQ hle] at *
  exact add_le_add_right h1 _


end KLOS.Bertini.SmoothCI.S2

end
