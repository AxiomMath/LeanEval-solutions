module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.CutoutAlgNN
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.CutoutAlgHilb
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.CutoutAlgPoint
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.CutoutAlgHom

set_option maxSynthPendingDepth 3

/-!
# `K[x]/I` as an algebra over the normalisation ring `K[Y]`; skeleton of the cut-out theorem
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {m : ℕ} {I : Ideal (Poly m K)}

/-- `K[x]/I`, with the `K[Y]`-algebra structure of the Noether normalisation `D`. -/
def NNData.Mod (_ : NNData I) : Type u := Poly m K ⧸ I

namespace NNData

variable (D : NNData I)

instance : CommRing D.Mod := inferInstanceAs (CommRing (Poly m K ⧸ I))
instance : Algebra K D.Mod := inferInstanceAs (Algebra K (Poly m K ⧸ I))
instance : Algebra (MvPolynomial (Fin D.n) K) D.Mod := (nnPhi I D.y).toRingHom.toAlgebra

/-- The quotient map `K[x] → K[x]/I`. -/
def qmk : Poly m K →ₐ[K] D.Mod := Ideal.Quotient.mkₐ K I

theorem algebraMap_eq : algebraMap (MvPolynomial (Fin D.n) K) D.Mod = (nnPhi I D.y).toRingHom :=
  rfl

instance : IsScalarTower K (MvPolynomial (Fin D.n) K) D.Mod :=
  IsScalarTower.of_algebraMap_eq fun x => ((nnPhi I D.y).commutes x).symm

theorem isDomain (hI : I.IsPrime) : IsDomain D.Mod := by
  haveI := hI
  exact Ideal.Quotient.isDomain I

theorem qmk_eq_zero_iff (f : Poly m K) : D.qmk f = 0 ↔ f ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

/-- `Mod` is a finite, hence integral, algebra over `K[Y]`. -/
theorem finite : Module.Finite (MvPolynomial (Fin D.n) K) D.Mod := by
  classical
  refine ⟨⟨Finset.univ.image fun j => D.qmk (D.g j), ?_⟩⟩
  rw [eq_top_iff]
  intro f _
  obtain ⟨c, hc⟩ := D.fin f
  rw [hc]
  refine Submodule.sum_mem _ fun j _ => ?_
  have : nnPhi I D.y (c j) * Ideal.Quotient.mk I (D.g j) = c j • D.qmk (D.g j) := by
    rw [Algebra.smul_def]; rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem isIntegral : Algebra.IsIntegral (MvPolynomial (Fin D.n) K) D.Mod := by
  haveI := D.finite
  infer_instance

/-- The point of `K^n` with coordinates `yᵢ(a)`. -/
def pt (a : Fin (m + 1) → K) : Fin D.n → K := fun i => MvPolynomial.eval a (D.y i)

/-- The `K`-points `b` of `V(I)` with the same `y`-coordinates as `a`. -/
def fibre (a : Fin (m + 1) → K) : Set (Fin (m + 1) → K) :=
  {b | (∀ f ∈ I, MvPolynomial.eval b f = 0) ∧ D.pt b = D.pt a}

/-- The minimal polynomial of `qmk ũ` over `K[Y]`. -/
abbrev mp (u : Poly m K) : Polynomial (MvPolynomial (Fin D.n) K) :=
  minpoly (MvPolynomial (Fin D.n) K) (D.qmk u)

/-- The powers `1, u, …, u^{s-1}` (`s = deg mp`) are `K[Y]`-linearly independent
(`K[Y]` is integrally closed, so `minpoly` divides every polynomial killing `u`). -/
theorem mp_indep (hI : I.IsPrime) (u : Poly m K)
    (c : Fin (D.mp u).natDegree → MvPolynomial (Fin D.n) K)
    (hc : ∑ i, nnPhi I D.y (c i) * (Ideal.Quotient.mk I u) ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  haveI := D.isDomain hI
  haveI := D.isIntegral
  haveI : Module.IsTorsionFree (MvPolynomial (Fin D.n) K) D.Mod :=
    Module.isTorsionFree_iff_algebraMap_injective.2 D.inj
  have hint : IsIntegral (MvPolynomial (Fin D.n) K) (D.qmk u) := Algebra.IsIntegral.isIntegral _
  set q : Polynomial (MvPolynomial (Fin D.n) K) :=
    ∑ i : Fin (D.mp u).natDegree, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) with hq
  have hqu : Polynomial.aeval (D.qmk u) q = 0 := by
    simp only [hq, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow]
    exact hc
  have hdvd : D.mp u ∣ q := minpoly.isIntegrallyClosed_dvd hint hqu
  have hdeg : q.degree < (D.mp u).degree := by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)]
    exact Polynomial.degree_sum_fin_lt c
  have hq0 : q = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg
  intro i
  have := congrArg (fun p => Polynomial.coeff p (i : ℕ)) hq0
  simpa [hq, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Fin.val_inj] using this

/-- Lying over: a root of the specialised minimal polynomial comes from a point of the fibre
(`K[Y][u] ≅ K[Y][Z]/(mp)`, `Mod` integral over it, `K` algebraically closed). -/
theorem exists_fibre_point [IsAlgClosed K] (hI : I.IsPrime) (a : Fin (m + 1) → K) (u : Poly m K)
    (hroot : ((D.mp u).map (MvPolynomial.eval (D.pt a))).eval (MvPolynomial.eval a u) = 0) :
    ∃ b ∈ D.fibre a, MvPolynomial.eval b u = MvPolynomial.eval a u := by
  classical
  haveI := D.isDomain hI
  haveI := D.isIntegral
  haveI : Module.IsTorsionFree (MvPolynomial (Fin D.n) K) D.Mod :=
    Module.isTorsionFree_iff_algebraMap_injective.2 D.inj
  have hint : IsIntegral (MvPolynomial (Fin D.n) K) (D.qmk u) := Algebra.IsIntegral.isIntegral _
  set M := D.mp u with hM
  let Ψ : AdjoinRoot M →+* D.Mod := AdjoinRoot.lift (algebraMap (MvPolynomial (Fin D.n) K) D.Mod)
    (D.qmk u) (by rw [← Polynomial.aeval_def]; exact minpoly.aeval _ _)
  let Θ : AdjoinRoot M →+* K := AdjoinRoot.lift (MvPolynomial.eval (D.pt a)) (MvPolynomial.eval a u)
    (by rw [Polynomial.eval₂_eq_eval_map]; exact hroot)
  have hΨinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    have hq : Polynomial.aeval (D.qmk u) q = 0 := by
      have : Ψ (AdjoinRoot.mk M q) = Polynomial.eval₂ (algebraMap (MvPolynomial (Fin D.n) K) D.Mod) (D.qmk u) q := by
        simp [Ψ, AdjoinRoot.lift_mk]
      rw [Polynomial.aeval_def]; rw [← this]; exact hx
    exact (AdjoinRoot.mk_eq_zero).2 (minpoly.isIntegrallyClosed_dvd hint hq)
  have hΘsurj : Function.Surjective Θ := by
    intro c
    refine ⟨AdjoinRoot.of M (MvPolynomial.C c), ?_⟩
    simp [Θ]
  haveI : (RingHom.ker Θ).IsMaximal := RingHom.ker_isMaximal_of_surjective Θ hΘsurj
  letI : Algebra (AdjoinRoot M) D.Mod := Ψ.toAlgebra
  haveI : Algebra.IsIntegral (AdjoinRoot M) D.Mod := by
    refine ⟨fun x => ?_⟩
    obtain ⟨p, hpm, hp⟩ := (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin D.n) K) x)
    refine ⟨p.map (algebraMap (MvPolynomial (Fin D.n) K) (AdjoinRoot M)), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap (AdjoinRoot M) D.Mod).comp
        (algebraMap (MvPolynomial (Fin D.n) K) (AdjoinRoot M)) =
        algebraMap (MvPolynomial (Fin D.n) K) D.Mod := by
      refine RingHom.ext fun r => ?_
      simp [RingHom.algebraMap_toAlgebra, AdjoinRoot.algebraMap_eq, Ψ, AdjoinRoot.lift_of]
    rw [this]; exact hp
  have hker : RingHom.ker (algebraMap (AdjoinRoot M) D.Mod) ≤ RingHom.ker Θ := by
    intro x hx
    have : x = 0 := hΨinj (by simpa [RingHom.algebraMap_toAlgebra] using hx)
    simp [this]
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := D.Mod) (RingHom.ker Θ) hker
  have hmem : ∀ r, Θ r = 0 → Ψ r ∈ Q := fun r hr => by
    have : r ∈ RingHom.ker Θ := hr
    rw [← hQ] at this
    exact this
  have hmaxQ : Q.IsMaximal := hQmax
  haveI := hmaxQ
  haveI : (Ideal.comap (D.qmk : Poly m K →ₐ[K] D.Mod).toRingHom Q).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ (Ideal.Quotient.mk_surjective) (H := hmaxQ)
  obtain ⟨b, hb⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1 this
  have hvan : ∀ f : Poly m K, D.qmk f ∈ Q → MvPolynomial.eval b f = 0 := by
    intro f hf
    have : f ∈ Ideal.comap (D.qmk : Poly m K →ₐ[K] D.Mod).toRingHom Q := hf
    rw [hb, MvPolynomial.mem_vanishingIdeal_singleton_iff] at this
    simpa using this
  have hΨof : ∀ s, Ψ (AdjoinRoot.of M s) = algebraMap (MvPolynomial (Fin D.n) K) D.Mod s :=
    fun s => AdjoinRoot.lift_of _
  have hΨroot : Ψ (AdjoinRoot.root M) = D.qmk u := AdjoinRoot.lift_root _
  have hX : ∀ i, algebraMap (MvPolynomial (Fin D.n) K) D.Mod (MvPolynomial.X i) = D.qmk (D.y i) :=
    fun i => by
      show nnPhi I D.y (MvPolynomial.X i) = _
      simp [nnPhi, qmk]; rfl
  have hC : ∀ c : K, algebraMap (MvPolynomial (Fin D.n) K) D.Mod (MvPolynomial.C c) =
      D.qmk (MvPolynomial.C c) := fun c => by
    show nnPhi I D.y (MvPolynomial.C c) = _
    simp [nnPhi, qmk]
    exact ((Ideal.Quotient.mkₐ K I).commutes c).symm
  refine ⟨b, ⟨fun f hf => hvan f ?_, ?_⟩, ?_⟩
  · rw [(D.qmk_eq_zero_iff f).2 hf]; exact Q.zero_mem
  · funext i
    have h := hvan (D.y i - MvPolynomial.C (D.pt a i)) (by
      have := hmem (AdjoinRoot.of M (MvPolynomial.X i) - AdjoinRoot.of M (MvPolynomial.C (D.pt a i)))
        (by simp [Θ, AdjoinRoot.lift_of, NNData.pt])
      rwa [map_sub, hΨof, hΨof, hX, hC, ← map_sub] at this)
    simpa [sub_eq_zero, NNData.pt] using h
  · have h := hvan (u - MvPolynomial.C (MvPolynomial.eval a u)) (by
      have := hmem (AdjoinRoot.root M - AdjoinRoot.of M (MvPolynomial.C (MvPolynomial.eval a u)))
        (by simp [Θ, AdjoinRoot.lift_of, AdjoinRoot.lift_root])
      rwa [map_sub, hΨroot, hΨof, hC, ← map_sub] at this)
    simpa [sub_eq_zero] using h

/-- The lift of a polynomial over `K[Y]` to a form in `K[x]`: `Σ_j c_j(y) ũ^j`. -/
def lift (u : Poly m K) (M : Polynomial (MvPolynomial (Fin D.n) K)) : Poly m K :=
  Polynomial.eval₂ (MvPolynomial.aeval D.y : MvPolynomial (Fin D.n) K →ₐ[K] Poly m K).toRingHom u M

theorem qmk_lift_eq (u : Poly m K) (M : Polynomial (MvPolynomial (Fin D.n) K)) :
    D.qmk (D.lift u M) = Polynomial.aeval (D.qmk u) M := by
  unfold lift
  have hcomp : (D.qmk : Poly m K →ₐ[K] D.Mod).toRingHom.comp
      (MvPolynomial.aeval D.y : MvPolynomial (Fin D.n) K →ₐ[K] Poly m K).toRingHom =
      algebraMap (MvPolynomial (Fin D.n) K) D.Mod := by
    apply MvPolynomial.ringHom_ext
    · intro r
      show D.qmk (MvPolynomial.aeval D.y (MvPolynomial.C r)) = nnPhi I D.y (MvPolynomial.C r)
      rw [MvPolynomial.aeval_C]; simp [nnPhi, qmk]
      exact (Ideal.Quotient.mkₐ K I).commutes r
    · intro i
      show D.qmk (MvPolynomial.aeval D.y (MvPolynomial.X i)) = nnPhi I D.y (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X]; simp [nnPhi, qmk]
      rfl
  have h := Polynomial.hom_eval₂ M
    (MvPolynomial.aeval D.y : MvPolynomial (Fin D.n) K →ₐ[K] Poly m K).toRingHom
    (D.qmk : Poly m K →ₐ[K] D.Mod).toRingHom u
  exact h.trans (by rw [hcomp]; rfl)

theorem qmk_lift (u : Poly m K) :
    D.qmk (D.lift u (D.mp u)) = 0 := by
  rw [qmk_lift_eq]
  exact minpoly.aeval _ _

/-- The minimal polynomial of a degree-one element is (weighted) homogeneous: its coefficient of
`Z^j` is a form of degree `deg - j` in `Y`.  Proof: scale `x ↦ λ x` (an automorphism of `Mod` as `I`
is homogeneous, sending `Yᵢ ↦ λ Yᵢ`, `u ↦ λ u`); the transformed polynomial still kills `u`, is
monic-up-to-`λ^s`, hence equals `λ^s mp` by minimality; infinitely many `λ` give homogeneity. -/
theorem mp_homogeneous [Infinite K] (hI : I.IsPrime)
    (hh : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (u : Poly m K) (hu : u.IsHomogeneous 1) (j : ℕ) :
    ((D.mp u).coeff j).IsHomogeneous ((D.mp u).natDegree - j) := by
  classical
  haveI := D.isDomain hI
  haveI := D.isIntegral
  haveI : Module.IsTorsionFree (MvPolynomial (Fin D.n) K) D.Mod :=
    Module.isTorsionFree_iff_algebraMap_injective.2 D.inj
  have hint : IsIntegral (MvPolynomial (Fin D.n) K) (D.qmk u) := Algebra.IsIntegral.isIntegral _
  set M := D.mp u with hMdef
  set s := M.natDegree with hs
  have hmonic : M.Monic := minpoly.monic hint
  have hF : D.lift u M ∈ I := (D.qmk_eq_zero_iff _).1 (D.qmk_lift u)
  have hcomp : MvPolynomial.homogeneousComponent s (D.lift u M) ∈ I := by
    have := hh s hF
    rwa [show ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)
      (D.lift u M) s : _) : Poly m K) = MvPolynomial.homogeneousComponent s (D.lift u M) from
        MvPolynomial.decomposition.decompose'_apply _ _] at this
  have hmem : D.lift u (wcomp s M) ∈ I := by
    unfold lift at hcomp ⊢
    rw [← component_eval₂ D.y D.y_hom u hu M s]
    exact hcomp
  have hMw0 : Polynomial.aeval (D.qmk u) (wcomp s M) = 0 := by
    rw [← D.qmk_lift_eq]; exact (D.qmk_eq_zero_iff _).2 hmem
  have hdeg : (wcomp s M).natDegree ≤ s := by
    unfold wcomp
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by simpa [Nat.lt_succ_iff] using hi)
  have hcoeff : ∀ i ≤ s, (wcomp s M).coeff i = MvPolynomial.homogeneousComponent (s - i) (M.coeff i) := by
    intro i hi
    unfold wcomp
    rw [Polynomial.finset_sum_coeff]
    simp [Polynomial.coeff_monomial, Nat.lt_succ_of_le hi]
  have hcs : (wcomp s M).coeff s = 1 := by
    have h1 : M.coeff s = 1 := hmonic.coeff_natDegree
    rw [hcoeff s le_rfl, Nat.sub_self, h1]
    simp [MvPolynomial.homogeneousComponent_zero]
  have hwm : (wcomp s M).Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one s hdeg hcs
  have hwd : (wcomp s M).natDegree = s :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hcs]; exact one_ne_zero)
  have hdvd : M ∣ wcomp s M := minpoly.isIntegrallyClosed_dvd hint hMw0
  have heq : M = wcomp s M :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic hwm hdvd hwd.le).symm
  by_cases hj : j ≤ s
  · have : M.coeff j = MvPolynomial.homogeneousComponent (s - j) (M.coeff j) := by
      conv_lhs => rw [heq]
      exact hcoeff j hj
    rw [this]
    exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem lift_isHomogeneous [Infinite K] (hI : I.IsPrime)
    (hh : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K))
    (u : Poly m K) (hu : u.IsHomogeneous 1) :
    (D.lift u (D.mp u)).IsHomogeneous (D.mp u).natDegree := by
  unfold lift
  rw [Polynomial.eval₂_eq_sum_range]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => ?_
  have hj' : j ≤ (D.mp u).natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h1 := (D.mp_homogeneous hI hh u hu j).aeval D.y D.y_hom
  have h2 := h1.mul (hu.pow j)
  have e : 1 * ((D.mp u).natDegree - j) + 1 * j = (D.mp u).natDegree := by omega
  rw [e] at h2
  exact h2

theorem eval_lift (a : Fin (m + 1) → K) (u : Poly m K) (M : Polynomial (MvPolynomial (Fin D.n) K)) :
    MvPolynomial.eval a (D.lift u M) =
      (M.map (MvPolynomial.eval (D.pt a))).eval (MvPolynomial.eval a u) := by
  unfold lift
  have hcomp : (MvPolynomial.eval a).comp
      (MvPolynomial.aeval D.y : MvPolynomial (Fin D.n) K →ₐ[K] Poly m K).toRingHom =
      MvPolynomial.eval (D.pt a) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [pt]
  have h := Polynomial.hom_eval₂ M
    (MvPolynomial.aeval D.y : MvPolynomial (Fin D.n) K →ₐ[K] Poly m K).toRingHom
    (MvPolynomial.eval a) u
  rw [h, hcomp, Polynomial.eval₂_eq_eval_map]

/-- The fibre over a point of `K^n` is finite: every coordinate `b i` is a root of a monic
polynomial (the coordinate function `qmk (X i)` is integral over `K[Y]`, specialised at `pt a`). -/
theorem fibre_finite (a : Fin (m + 1) → K) : (D.fibre a).Finite := by
  classical
  haveI := D.isIntegral
  have hint : ∀ i, ∃ N : Polynomial (MvPolynomial (Fin D.n) K), N.Monic ∧
      Polynomial.aeval (D.qmk (MvPolynomial.X i)) N = 0 := fun i => by
    obtain ⟨N, hN, h⟩ := (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin D.n) K)
      (D.qmk (MvPolynomial.X i))) 
    exact ⟨N, hN, by rwa [Polynomial.aeval_def]⟩
  choose N hNm hN using hint
  refine (Set.Finite.pi (t := fun i => {c : K | ((N i).map (MvPolynomial.eval (D.pt a))).IsRoot c})
    fun i => Polynomial.finite_setOf_isRoot ((hNm i).map _).ne_zero).subset ?_
  intro b hb i _
  have h0 : MvPolynomial.eval b (D.lift (MvPolynomial.X i) (N i)) = 0 := by
    apply hb.1
    rw [← D.qmk_eq_zero_iff, D.qmk_lift_eq, hN]
  rw [eval_lift, hb.2] at h0
  simpa using h0

end NNData

/-- A linear form not vanishing on a finite set of nonzero vectors (`K` infinite). -/
theorem exists_lin_avoid [Infinite K] {N : ℕ} (T : Set (Fin N → K)) (hT : T.Finite)
    (h0 : ∀ v ∈ T, v ≠ 0) : ∃ l : Fin N → K, ∀ v ∈ T, ∑ j, l j * v j ≠ 0 := by
  classical
  set p : MvPolynomial (Fin N) K :=
    ∏ v ∈ hT.toFinset, ∑ j, MvPolynomial.C (v j) * MvPolynomial.X j with hp
  have hne : p ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun v hv => ?_
    have hv0 := h0 v (hT.mem_toFinset.1 hv)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
    intro hzero
    have := congrArg ((fun p : MvPolynomial _ _ => p.coeff (Finsupp.single j 1))) hzero
    simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', Finsupp.single_left_inj] at this
    exact hj this
  have : ∃ l : Fin N → K, MvPolynomial.eval l p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (MvPolynomial.funext fun x => by simpa using hcon x)
  obtain ⟨l, hl⟩ := this
  refine ⟨l, fun v hv => ?_⟩
  rw [hp, map_prod] at hl
  have := Finset.prod_ne_zero_iff.1 hl v (hT.mem_toFinset.2 hv)
  simpa [mul_comm] using this

end KLOS.Chow.N1.Calc.Emb

end
