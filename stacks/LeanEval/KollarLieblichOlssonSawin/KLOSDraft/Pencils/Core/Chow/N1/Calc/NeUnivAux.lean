module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Forms
public import StacksFrontier.RingTheory.GeometricallyReduced.TensorProduct

set_option maxSynthPendingDepth 3

/-!
# The algebraic-geometry input of `bs_ne_univ`

A form over `K` that vanishes at every point of `X_K` lies in the `K`-span of the `k`-forms
vanishing on `X`.
-/

@[expose] public noncomputable section

open scoped TensorProduct

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

/-- The ideal of forms vanishing on `X`. -/
def Jall (ι : X ⟶ PS m k) : Ideal (Poly m k) :=
  ⨅ x : X, (ι.base x).asHomogeneousIdeal.toIdeal

theorem Jall_isHomogeneous (ι : X ⟶ PS m k) :
    (Jall ι).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) :=
  Ideal.IsHomogeneous.iInf fun x => (ι.base x).asHomogeneousIdeal.isHomogeneous

theorem Jall_comp (ι : X ⟶ PS m k) {g : Poly m k} (hg : g ∈ Jall ι) (d : ℕ) :
    MvPolynomial.homogeneousComponent d g ∈ Jall ι := by
  have := Jall_isHomogeneous ι d hg
  rw [← MvPolynomial.decomposition.decompose'_apply]; exact this

theorem mem_Jall_iff (ι : X ⟶ PS m k) (g : Poly m k) :
    g ∈ Jall ι ↔ ∀ x : X, g ∈ (ι.base x).asHomogeneousIdeal.toIdeal := by
  simp [Jall, Ideal.mem_iInf]

section Shortcut

variable (K : Type u) [Field K] [Algebra k K]

/-- Degree-`d` part of the extended ideal: `K`-span of the images of the degree-`d` forms of `J`. -/
def Wd (ι : X ⟶ PS m k) (d : ℕ) : Submodule K (Poly m K) :=
  Submodule.span K (MvPolynomial.map (algebraMap k K) ''
    {g | g ∈ Jall ι ∧ g.IsHomogeneous d})

theorem Wd_le_hom (ι : X ⟶ PS m k) (d : ℕ) :
    Wd K ι d ≤ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K d := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, ⟨-, hg⟩, rfl⟩
  exact hg.map _

theorem X_mul_Wd (ι : X ⟶ PS m k) (d : ℕ) (s : Fin (m + 1)) {x : Poly m K}
    (hx : x ∈ Wd K ι d) : MvPolynomial.X s * x ∈ Wd K ι (d + 1) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, ⟨hgJ, hg⟩, rfl⟩ := hy
    refine Submodule.subset_span ⟨MvPolynomial.X s * g, ⟨?_, ?_⟩, ?_⟩
    · exact (Jall ι).mul_mem_left _ hgJ
    · simpa [add_comm] using (MvPolynomial.isHomogeneous_X k s).mul hg
    · simp
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy

/-- `⨆_d W_d`, which is the extended ideal. -/
def Nsub (ι : X ⟶ PS m k) : Submodule K (Poly m K) := ⨆ d, Wd K ι d

theorem X_mul_Nsub (ι : X ⟶ PS m k) (s : Fin (m + 1)) {x : Poly m K}
    (hx : x ∈ Nsub K ι) : MvPolynomial.X s * x ∈ Nsub K ι := by
  induction hx using Submodule.iSup_induction' with
  | mem d y hy => exact Submodule.mem_iSup_of_mem (d + 1) (X_mul_Wd K ι d s hy)
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz

theorem mul_mem_Nsub (ι : X ⟶ PS m k) (a : Poly m K) :
    ∀ {x : Poly m K}, x ∈ Nsub K ι → a * x ∈ Nsub K ι := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    intro x hx
    rw [MvPolynomial.C_mul']; exact Submodule.smul_mem _ _ hx
  | add p q hp hq => intro x hx; rw [add_mul]; exact add_mem (hp hx) (hq hx)
  | mul_X p s hp =>
    intro x hx
    rw [mul_assoc]; exact hp (X_mul_Nsub K ι s hx)

theorem comp_mem_Nsub (ι : X ⟶ PS m k) (i : ℕ) {x : Poly m K} (hx : x ∈ Nsub K ι) :
    MvPolynomial.homogeneousComponent i x ∈ Wd K ι i := by
  induction hx using Submodule.iSup_induction' with
  | mem d y hy =>
    rw [MvPolynomial.homogeneousComponent_of_mem (Wd_le_hom K ι d hy)]
    split_ifs with h
    · subst h; exact hy
    · exact zero_mem _
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz

theorem map_mem_Nsub (ι : X ⟶ PS m k) {g : Poly m k} (hg : g ∈ Jall ι) :
    MvPolynomial.map (algebraMap k K) g ∈ Nsub K ι := by
  rw [← MvPolynomial.sum_homogeneousComponent g, map_sum]
  refine Submodule.sum_mem _ fun d _ => Submodule.mem_iSup_of_mem d (Submodule.subset_span ?_)
  exact ⟨_, ⟨Jall_comp ι hg d, MvPolynomial.homogeneousComponent_isHomogeneous d g⟩, rfl⟩

/-- The extended ideal `J ⊗ K` equals `⨆ W_d`. -/
theorem mem_map_Jall_iff (ι : X ⟶ PS m k) (x : Poly m K) :
    x ∈ (Jall ι).map (MvPolynomial.map (algebraMap k K)) ↔ x ∈ Nsub K ι := by
  constructor
  · intro hx
    have : (Jall ι).map (MvPolynomial.map (algebraMap k K)) ≤
        { Nsub K ι with smul_mem' := fun a _ hx => mul_mem_Nsub K ι a hx } := by
      rw [Ideal.map_le_iff_le_comap]
      intro g hg
      exact map_mem_Nsub K ι hg
    exact this hx
  · intro hx
    induction hx using Submodule.iSup_induction' with
    | mem d y hy =>
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨g, ⟨hgJ, -⟩, rfl⟩ := hz
        exact Ideal.mem_map_of_mem _ hgJ
      | zero => simp
      | add _ _ _ _ h1 h2 => exact add_mem h1 h2
      | smul a _ _ h => rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ h
    | zero => simp
    | add y z _ _ hy hz => exact add_mem hy hz

theorem Jall_isRadical (ι : X ⟶ PS m k) : (Jall ι).IsRadical := by
  rintro x ⟨n, hx⟩
  rw [mem_Jall_iff] at hx ⊢
  exact fun y => (ProjectiveSpectrum.isPrime _).mem_of_pow_mem n (hx y)

/-- The map `K[x] → K ⊗_k (k[x]/J)`. -/
def Theta (ι : X ⟶ PS m k) : Poly m K →+* K ⊗[k] (Poly m k ⧸ Jall ι) :=
  ((Algebra.TensorProduct.map (AlgHom.id K K) (Ideal.Quotient.mkₐ k (Jall ι))).toRingHom).comp
    (MvPolynomial.algebraTensorAlgEquiv k K (σ := Fin (m + 1))).symm.toRingEquiv.toRingHom

theorem Theta_map (ι : X ⟶ PS m k) (g : Poly m k) :
    Theta K ι (MvPolynomial.map (algebraMap k K) g) = 1 ⊗ₜ Ideal.Quotient.mk (Jall ι) g := by
  simp [Theta, MvPolynomial.algebraTensorAlgEquiv_symm_map]

theorem map_Jall_le_ker (ι : X ⟶ PS m k) :
    (Jall ι).map (MvPolynomial.map (algebraMap k K)) ≤ RingHom.ker (Theta K ι) := by
  rw [Ideal.map_le_iff_le_comap]
  intro g hg
  simp [RingHom.mem_ker, Theta_map, (Ideal.Quotient.eq_zero_iff_mem).2 hg]

theorem ker_le_map_Jall (ι : X ⟶ PS m k) {x : Poly m K} (hx : Theta K ι x = 0) :
    x ∈ (Jall ι).map (MvPolynomial.map (algebraMap k K)) := by
  set e := MvPolynomial.algebraTensorAlgEquiv k K (σ := Fin (m + 1))
  let f : (Jall ι).restrictScalars k →ₗ[k] Poly m k := Submodule.subtype _
  let g : Poly m k →ₗ[k] (Poly m k ⧸ Jall ι) := (Ideal.Quotient.mkₐ k (Jall ι)).toLinearMap
  have hex : Function.Exact f g := by
    intro y
    simp [f, g, Ideal.Quotient.eq_zero_iff_mem]
  have hsurj : Function.Surjective g := Ideal.Quotient.mk_surjective
  have h1 := (lTensor_exact K hex hsurj) (e.symm x)
  have hT : ∀ y : K ⊗[k] Poly m k,
      (Algebra.TensorProduct.map (AlgHom.id K K) (Ideal.Quotient.mkₐ k (Jall ι))) y =
        LinearMap.lTensor K g y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [g]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  have h2 : LinearMap.lTensor K g (e.symm x) = 0 := by
    rw [← hT]; exact hx
  obtain ⟨z, hz⟩ := h1.1 h2
  have : x = e (LinearMap.lTensor K f z) := by rw [hz]; simp
  rw [this]
  clear this hz
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul]
    change e (a ⊗ₜ[k] (b : Poly m k)) ∈ _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ b.2)
  | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz

variable [CharZero k] in
theorem isRadical_map_Jall (ι : X ⟶ PS m k) :
    ((Jall ι).map (MvPolynomial.map (algebraMap k K))).IsRadical := by
  haveI : PerfectField k := PerfectField.ofCharZero
  haveI : IsReduced (Poly m k ⧸ Jall ι) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Jall_isRadical ι)
  haveI : IsReduced (K ⊗[k] (Poly m k ⧸ Jall ι)) :=
    Algebra.isReduced_tensorProduct_of_isSeparableExtension_or_isSeparablyGenerated
      (.inl ⟨fun K' _ =>
        let ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K'
        ⟨(s : Set K'), hs, hsep⟩⟩)
  rintro x ⟨n, hx⟩
  apply ker_le_map_Jall
  have : Theta K ι (x ^ n) = 0 := map_Jall_le_ker K ι hx
  rw [map_pow] at this
  exact IsReduced.eq_zero _ ⟨n, this⟩

theorem jA_isPullback (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) :
    IsPullback (jA ι hf K) (pullback.fst f (specOver k K)) (projModelMap m (algebraMap k K)) ι := by
  have t := isPullback_projModelToSpec k K m (algebraMap k K)
  have e : jA ι hf K ≫ projModelToSpec K m = pullback.snd f (specOver k K) :=
    (isPullback_projModelToSpec k K m (algebraMap k K)).lift_fst _ _ _
  have w : jA ι hf K ≫ projModelMap m (algebraMap k K) = pullback.fst f (specOver k K) ≫ ι :=
    (isPullback_projModelToSpec k K m (algebraMap k K)).lift_snd _ _ _
  have s : IsPullback (jA ι hf K ≫ projModelToSpec K m) (pullback.fst f (specOver k K))
      (specOver k K) (ι ≫ projModelToSpec k m) := by
    rw [e, ← hf]; exact (IsPullback.of_hasPullback f (specOver k K)).flip
  exact IsPullback.of_right s w t

theorem exists_pt (ι : X ⟶ PS m k) (hf : f = ι ≫ projModelToSpec k m) (x : X) (q : PS m K)
    (h : ι.base x = (projModelMap m (algebraMap k K)).base q) :
    ∃ w : XA f K, ptA ι hf K w = q.asHomogeneousIdeal.toIdeal := by
  obtain ⟨w, hw1, -⟩ := Scheme.exists_preimage_of_isPullback (jA_isPullback K ι hf) q x h.symm
  exact ⟨w, by unfold ptA; rw [hw1]⟩

theorem map_homogeneousComponent (n : ℕ) (p : Poly m k) :
    MvPolynomial.map (algebraMap k K) (MvPolynomial.homogeneousComponent n p) =
      MvPolynomial.homogeneousComponent n (MvPolynomial.map (algebraMap k K) p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.map_monomial,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl),
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial _ rfl)]
    split_ifs <;> simp
  | add p q hp hq => simp [map_add, hp, hq]

theorem mem_of_isClosed_of_forall {A : Type*} [CommRing A] [Algebra k A]
    {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] (S : Set (ProjectiveSpectrum 𝒜)) (hS : IsClosed S)
    (p : ProjectiveSpectrum 𝒜)
    (h : ∀ g ∈ (ProjectiveSpectrum.vanishingIdeal S : Set A), g ∈ p.asHomogeneousIdeal) :
    p ∈ S := by
  rw [← hS.closure_eq, ← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    ProjectiveSpectrum.mem_zeroLocus]
  exact h

theorem comap_isHomogeneous (q : Ideal (Poly m K))
    (hqh : q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)) :
    (q.comap (MvPolynomial.map (algebraMap k K))).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) := by
  intro i r hr
  have h2 := hqh i (Ideal.mem_comap.1 hr)
  have e1 : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) r i : _) :
      Poly m k) = MvPolynomial.homogeneousComponent i r :=
    MvPolynomial.decomposition.decompose'_apply r i
  have e2 : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)
      (MvPolynomial.map (algebraMap k K) r) i : _) : Poly m K) =
      MvPolynomial.homogeneousComponent i (MvPolynomial.map (algebraMap k K) r) :=
    MvPolynomial.decomposition.decompose'_apply _ i
  rw [e2] at h2
  rw [e1, Ideal.mem_comap, map_homogeneousComponent]
  exact h2

theorem exists_ptA_eq (ι : X ⟶ PS m k) (hι : IsClosedImmersion ι)
    (hf : f = ι ≫ projModelToSpec k m) (q : Ideal (Poly m K))
    (hqh : q.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (hq : q.IsPrime)
    (hJ : (Jall ι).map (MvPolynomial.map (algebraMap k K)) ≤ q)
    (hrel : ¬ (HomogeneousIdeal.irrelevant
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)).toIdeal ≤ q) :
    ∃ w : XA f K, ptA ι hf K w = q := by
  set φ := MvPolynomial.map (algebraMap k K) with hφ
  -- some variable is not in `q`
  have hX : ∃ i, (MvPolynomial.X i : Poly m K) ∉ q := by
    by_contra hall
    push Not at hall
    apply hrel
    intro a ha
    have ha0 : a.coeff 0 = 0 := by
      have h0 : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) a 0 :
          _) : Poly m K) = 0 := (HomogeneousIdeal.mem_irrelevant_iff _ a).1 ha
      rw [show ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) a 0 :
          _) : Poly m K) = MvPolynomial.homogeneousComponent 0 a from
        MvPolynomial.decomposition.decompose'_apply a 0,
        MvPolynomial.homogeneousComponent_zero] at h0
      exact MvPolynomial.C_eq_zero.1 h0
    have : a ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin (m + 1))) : Set (Poly m K)) := by
      rw [MvPolynomial.mem_ideal_span_X_image]
      intro d hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact (MvPolynomial.mem_support_iff.1 hd) ha0
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd0
      exact ⟨i, Set.mem_univ _, by simpa using hi⟩
    refine Ideal.span_le.2 ?_ this
    rintro _ ⟨i, -, rfl⟩
    exact hall i
  obtain ⟨i, hi⟩ := hX
  let p : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) :=
    { asHomogeneousIdeal := ⟨q.comap φ, comap_isHomogeneous K q hqh⟩
      isPrime := Ideal.comap_isPrime φ q
      not_irrelevant_le := by
        intro h
        apply hi
        have : (MvPolynomial.X i : Poly m k) ∈ (HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)).toIdeal :=
          HomogeneousIdeal.mem_irrelevant_of_mem _ (i := 1) one_pos
            (by simpa using MvPolynomial.isHomogeneous_X k i)
        have := Ideal.mem_comap.1 (h this)
        simpa [hφ] using this }
  have hp : p ∈ Set.range (fun x : X => ι.base x) := by
    refine mem_of_isClosed_of_forall (Set.range (fun x : X => ι.base x))
      hι.isClosedEmbedding.isClosed_range p ?_
    intro g hg
    have hg' : g ∈ Jall ι := by
      rw [mem_Jall_iff]
      intro x
      exact (ProjectiveSpectrum.mem_vanishingIdeal _ _).1 hg _ ⟨x, rfl⟩
    exact Ideal.mem_comap.2 (hJ (Ideal.mem_map_of_mem _ hg'))
  obtain ⟨x, hx⟩ := hp
  let q' : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) :=
    { asHomogeneousIdeal := ⟨q, hqh⟩
      isPrime := hq
      not_irrelevant_le := fun h => hrel h }
  obtain ⟨w, hw⟩ := exists_pt K ι hf x q' (by
    refine hx.trans (ProjectiveSpectrum.ext (HomogeneousIdeal.ext ?_))
    rfl)
  exact ⟨w, hw⟩

end Shortcut

/-- **(V1, geometric input)** Let `ι : X ↪ ℙ^m_k` be a closed immersion with `X_K` reduced.  A
degree-`t` form `F ∈ K[x]` lying in the homogeneous prime `ptA w` of every point `w ∈ X_K` lies in
the `K`-span of `J_t(X) ⊆ k[x]_t`.

Intended proof: `I(X_K)_t = K ⊗_k J_t(X)`: on each chart `D_+(x_i)`, `X_i = Spec R_i` with
`R_i = k[x]_{(x_i)}/I_i` (closed immersion into an affine), `(X_i)_K = Spec (R_i ⊗_k K)`, which
is reduced, so `F/x_i^t ∈ ⋂ primes = 0` in `R_i ⊗ K`, i.e. `F/x_i^t ∈ K ⊗ I_i`; writing `F` in a
`k`-basis of `K`, each coefficient `F_α` satisfies `x_i^N F_α ∈ J_{t+N}` for all `i`, hence `F_α`
vanishes at every `ι x` (some `x_i ∉ ι x`), i.e. `F_α ∈ J_t`.

Alternative route if `char k = 0` (not available in the statement): `J = ⋂_x ι x` is radical, `k[x]/J`
is geometrically reduced, so `K[x]/J_K` is reduced; every relevant homogeneous prime `q ⊇ J_K` is
`ptA w` (contract to `k[x]`, it lies in the closed range of `ι`, then lift through the pullback
square `X_K = X ×_{ℙ^m_k} ℙ^m_K`); hence `F ∈ √J_K = J_K`. -/
theorem mem_span_Jt_of_forall_mem_ptA [CharZero k] (ι : X ⟶ PS m k) (hι : IsClosedImmersion ι)
    (hf : f = ι ≫ projModelToSpec k m) (K : Type u) [Field K] [Algebra k K]
    (_hred : IsReduced (XA f K)) (t : ℕ) (F : Poly m K)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K t)
    (hv : ∀ w : XA f K, F ∈ ptA ι hf K w) :
    F ∈ Submodule.span K
      (Set.range fun G : Jt ι t => MvPolynomial.map (algebraMap k K) ((G : Vt m t k) : Poly m k)) := by
  have hhom : ((Jall ι).map (MvPolynomial.map (algebraMap k K))).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) := by
    intro i r hr
    have h1 := comp_mem_Nsub K ι i ((mem_map_Jall_iff K ι r).1 hr)
    have e : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) r i : _) :
        Poly m K) = MvPolynomial.homogeneousComponent i r :=
      MvPolynomial.decomposition.decompose'_apply r i
    rw [e]
    exact (mem_map_Jall_iff K ι _).2 (Submodule.mem_iSup_of_mem i h1)
  have hJK : F ∈ (Jall ι).map (MvPolynomial.map (algebraMap k K)) := by
    cases t with
    | zero =>
      by_cases hne : Nonempty X
      · obtain ⟨x⟩ := hne
        obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
          (g := specOver k K) x (⟨⊥, inferInstance⟩ : PrimeSpectrum K) (Subsingleton.elim _ _)
        have h0 : MvPolynomial.homogeneousComponent 0 F = F := by
          rw [MvPolynomial.homogeneousComponent_of_mem hF]; simp
        rw [MvPolynomial.homogeneousComponent_zero] at h0
        by_cases hc : F.coeff 0 = 0
        · rw [← h0, hc]; simp
        · exfalso
          have hu : IsUnit F := by
            rw [← h0]; exact (Ne.isUnit hc).map MvPolynomial.C
          exact ((jA ι hf K).base w).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (hv w) hu)
      · haveI : _root_.IsEmpty ↥X := not_nonempty_iff.1 hne
        have : Jall ι = ⊤ := by
          rw [Jall, iInf_of_isEmpty, sInf_empty]
        rw [this, Ideal.map_top]; trivial
    | succ t =>
      apply isRadical_map_Jall K ι
      rw [hhom.radical_eq, Ideal.mem_sInf]
      rintro q ⟨hqh, hle, hqp⟩
      by_cases hrel : (HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)).toIdeal ≤ q
      · exact hrel (HomogeneousIdeal.mem_irrelevant_of_mem _ (Nat.succ_pos t) hF)
      · obtain ⟨w, hw⟩ := exists_ptA_eq K ι hι hf q hqh hqp hle hrel
        exact hw ▸ hv w
  have h1 := comp_mem_Nsub K ι t ((mem_map_Jall_iff K ι F).1 hJK)
  rw [MvPolynomial.homogeneousComponent_of_mem hF, if_pos rfl] at h1
  refine Submodule.span_le.2 ?_ h1
  rintro _ ⟨g, ⟨hgJ, hgh⟩, rfl⟩
  refine Submodule.subset_span ⟨⟨⟨g, hgh⟩, ?_⟩, rfl⟩
  exact (mem_Jall_iff ι g).1 hgJ

end KLOS.Chow.N1.Calc

end
