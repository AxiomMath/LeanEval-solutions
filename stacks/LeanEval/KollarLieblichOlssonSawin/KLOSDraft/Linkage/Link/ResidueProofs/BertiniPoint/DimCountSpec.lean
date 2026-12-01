module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.DimCountAlgebra

set_option maxSynthPendingDepth 3

/-!
# General tuples avoid a low-dimensional closed set of primes

`bpDim_isGeneral_prime_avoid`: `A` a finitely generated `k`-algebra, `T ⊂ Spec A` closed of
topological Krull dimension `≤ d`, `φ : V → A` a `k`-linear map such that for each `𝔭 ∈ T` some
`φ v ∉ 𝔭`.  For `c > d` a general `(s₁,…,s_c) ∈ V^c` satisfies: for every `𝔭 ∈ T` some `φ (sᵢ) ∉ 𝔭`.

Proof: `R = A/𝔍` with `𝔍 = I(T)` has `Spec R ≅ T`, so `dim R ≤ d`, and the images of `φ(V)` generate
the unit ideal of `R` (no prime of `R` contains them).  Apply `bpDim_exists_ne_zero_mem_span` to the
images of a basis of `V`, then specialise (`bpDim_span_eq_top_of_eval`) and pass to coordinates
(`exists_poly_of_basis`).
-/

@[expose] public noncomputable section

open MvPolynomial KLOS.Bertini

universe u

namespace KLOS.Link.Res.BP

/-- Specialising the generic combinations at a point where `G` does not vanish. -/
theorem bpDim_span_eq_top_of_eval {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    {M c : ℕ} (a : Fin M → R) (G : MvPolynomial (Fin c × Fin M) k)
    (hG : MvPolynomial.map (algebraMap k R) G ∈ Ideal.span (Set.range (bpDim_comb c a)))
    (y : Fin c → Fin M → k) (hy : MvPolynomial.eval (fun p => y p.1 p.2) G ≠ 0) :
    Ideal.span (Set.range fun i : Fin c => ∑ j, y i j • a j) = ⊤ := by
  classical
  let ev : MvPolynomial (Fin c × Fin M) R →+* R :=
    MvPolynomial.eval (fun p => algebraMap k R (y p.1 p.2))
  have h1 := Ideal.mem_map_of_mem ev hG
  rw [Ideal.map_span] at h1
  have h2 : Ideal.span (ev '' Set.range (bpDim_comb c a)) ≤
      Ideal.span (Set.range fun i : Fin c => ∑ j, y i j • a j) := by
    apply Ideal.span_mono
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    simp [ev, bpDim_comb, Algebra.smul_def]
  have h3 := h2 h1
  have h4 : ev (MvPolynomial.map (algebraMap k R) G) =
      algebraMap k R (MvPolynomial.eval (fun p => y p.1 p.2) G) := by
    simp only [ev]
    rw [MvPolynomial.eval_map]
    have := MvPolynomial.eval₂_comp_left (algebraMap k R) (RingHom.id k) (fun p => y p.1 p.2) G
    exact this.symm
  rw [h4] at h3
  exact Ideal.eq_top_of_isUnit_mem _ h3 ((isUnit_iff_ne_zero.2 hy).map _)

theorem bpDim_isGeneral_prime_avoid {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (φ : V →ₗ[k] A) (T : Set (PrimeSpectrum A)) (hT : IsClosed T) {d : ℕ}
    (hd : topologicalKrullDim T ≤ d)
    (hgen : ∀ 𝔭 ∈ T, ∃ v, φ v ∉ 𝔭.asIdeal) (c : ℕ) (hdc : d < c) :
    IsGeneral (k := k) (V := Fin c → V)
      (fun s => ∀ 𝔭 ∈ T, ∃ i, φ (s i) ∉ 𝔭.asIdeal) := by
  classical
  let J0 : Ideal A := PrimeSpectrum.vanishingIdeal T
  let R := A ⧸ J0
  let mk : A →ₐ[k] R := Ideal.Quotient.mkₐ k J0
  have hmk : Function.Surjective mk := Ideal.Quotient.mk_surjective
  haveI : Algebra.FiniteType k R := Algebra.FiniteType.of_surjective mk hmk
  have hJ0 : ∀ 𝔭 ∈ T, J0 ≤ 𝔭.asIdeal := fun 𝔭 h f hf =>
    (PrimeSpectrum.mem_vanishingIdeal _ _).1 hf 𝔭 h
  have hcomap : ∀ 𝔮 : PrimeSpectrum R, PrimeSpectrum.comap (mk : A →+* R) 𝔮 ∈ T := by
    intro 𝔮
    rw [← hT.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    intro f hf
    show f ∈ (Ideal.comap (mk : A →+* R) 𝔮.asIdeal)
    show mk f ∈ 𝔮.asIdeal
    have : mk f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hf
    rw [this]; exact zero_mem _
  have hdimR : ringKrullDim R ≤ d := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    refine le_trans ?_ hd
    have hind : Topology.IsInducing (PrimeSpectrum.comap (mk : A →+* R)) :=
      (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ (mk : A →+* R) hmk).isInducing
    exact (hind.codRestrict hcomap).topologicalKrullDim_le
  have hspanR : Ideal.span (Set.range fun v : V => mk (φ v)) = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    let 𝔮 : PrimeSpectrum R := ⟨𝔪, h𝔪.isPrime⟩
    obtain ⟨v, hv⟩ := hgen _ (hcomap 𝔮)
    apply hv
    show mk (φ v) ∈ 𝔪
    exact hle (Ideal.subset_span ⟨v, rfl⟩)
  let b := Module.finBasis k V
  let a : Fin (Module.finrank k V) → R := fun j => mk (φ (b j))
  have hexp : ∀ v, mk (φ v) = ∑ j, b.repr v j • a j := fun v => by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
  have ha : Ideal.span (Set.range a) = ⊤ := by
    rw [eq_top_iff, ← hspanR, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    change mk (φ v) ∈ Ideal.span (Set.range a)
    rw [hexp v]
    exact Ideal.sum_mem _ fun j _ => by
      rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨G, hG0, hG⟩ := bpDim_exists_ne_zero_mem_span k R a ha hdimR hdc
  let b₁ : Module.Basis (Fin c × Fin (Module.finrank k V)) k (Fin c → V) :=
    (Pi.basis fun _ : Fin c => b).reindex (Equiv.sigmaEquivProd _ _)
  obtain ⟨F, hF0, hF⟩ := exists_poly_of_basis (Module.finBasis k (Fin c → V)) b₁ G hG0
  refine ⟨F, hF0, fun s hs => ?_⟩
  have hs' : MvPolynomial.eval (fun p : Fin c × Fin (Module.finrank k V) => b.repr (s p.1) p.2) G ≠ 0 := by
    have := hF s
    have e : b₁.repr s = fun p : Fin c × Fin (Module.finrank k V) => b.repr (s p.1) p.2 := by
      ext p; simp [b₁]
    have h7 : MvPolynomial.eval (fun i => (Module.finBasis k (Fin c → V)).repr s i) F =
        MvPolynomial.eval (b₁.repr s) G := hF s
    rw [e] at h7
    exact h7 ▸ hs
  have key := bpDim_span_eq_top_of_eval a G hG (fun i j => b.repr (s i) j) hs'
  intro 𝔭 h𝔭
  by_contra hcon
  push Not at hcon
  have h1 : Ideal.span (Set.range fun i : Fin c => ∑ j, b.repr (s i) j • a j) = ⊤ := key
  have h2 : ∀ i, mk (φ (s i)) = ∑ j, b.repr (s i) j • a j := by
    intro i
    exact hexp (s i)
  have h3 : Ideal.span (Set.range fun i => mk (φ (s i))) = ⊤ := by
    simpa only [h2] using h1
  have h4 : Ideal.span (Set.range fun i => φ (s i)) ⊔ J0 = ⊤ := by
    have := Ideal.comap_map_of_surjective (mk : A →+* R) hmk (Ideal.span (Set.range fun i => φ (s i)))
    rw [Ideal.map_span] at this
    have h5 : (mk : A →+* R) '' Set.range (fun i => φ (s i)) = Set.range fun i => mk (φ (s i)) := by
      rw [← Set.range_comp]; rfl
    have hker : Ideal.comap (mk : A →+* R) ⊥ = J0 := by
      ext x; simp only [Ideal.mem_comap, Ideal.mem_bot]; exact Ideal.Quotient.eq_zero_iff_mem
    rw [h5, h3, Ideal.comap_top, hker] at this
    exact this.symm
  have h6 : Ideal.span (Set.range fun i => φ (s i)) ⊔ J0 ≤ 𝔭.asIdeal :=
    sup_le (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hcon i)) (hJ0 𝔭 h𝔭)
  rw [h4] at h6
  exact 𝔭.isPrime.ne_top (top_le_iff.1 h6)

end KLOS.Link.Res.BP

end
