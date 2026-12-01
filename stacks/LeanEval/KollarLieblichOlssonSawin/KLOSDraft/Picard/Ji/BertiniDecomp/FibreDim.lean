module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.LineFubiniDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.FibreNormalization
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.LineAvoid
public import StacksFrontier.RingTheory.Catenary.Formal

set_option maxSynthPendingDepth 3

/-!
# Fibre dimension theorem for constructible sets (`closureDim_add_le_of_fibres`)
-/

@[expose] public noncomputable section

open KLOS.Bertini KLOS.Bertini.Tuple MvPolynomial

namespace KLOS.Ji


variable {k : Type*} [Field k] {T : Type*} [AddCommGroup T] [Module k T] [FiniteDimensional k T]

/-- The zero locus in `T` of an ideal of the coordinate ring. -/
def zlocus (Q : Ideal (MvPolynomial (Fin (Module.finrank k T)) k)) : Set T :=
  {t | ∀ p ∈ Q, MvPolynomial.eval (coords (k := k) t) p = 0}

/-- **Dichotomy** for constructible sets on an irreducible closed set `V(Q)`: either `S` contains a
nonempty open subset `V(Q) ∩ D(f)`, or `S ∩ V(Q)` lies in a proper closed subset `V(Q) ∩ V(f)`. -/
theorem IsZConstr.dichotomy {S : Set T} (hS : IsZConstr (k := k) S)
    (Q : Ideal (MvPolynomial (Fin (Module.finrank k T)) k)) [hQ : Q.IsPrime] :
    (∃ f ∉ Q, ∀ t ∈ zlocus Q, MvPolynomial.eval (coords (k := k) t) f ≠ 0 → t ∈ S) ∨
    (∃ f ∉ Q, ∀ t ∈ zlocus Q, t ∈ S → MvPolynomial.eval (coords (k := k) t) f = 0) := by
  induction hS with
  | zero P =>
    by_cases hP : P ∈ Q
    · left
      exact ⟨1, fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h), fun t ht _ => ht P hP⟩
    · right
      exact ⟨P, hP, fun t _ h => h⟩
  | compl _ ih =>
    rcases ih with ⟨f, hf, h⟩ | ⟨f, hf, h⟩
    · right
      exact ⟨f, hf, fun t ht htS => by
        by_contra hne; exact htS (h t ht hne)⟩
    · left
      exact ⟨f, hf, fun t ht hne htS => hne (h t ht htS)⟩
  | inter _ _ ih1 ih2 =>
    rcases ih1 with ⟨f, hf, h⟩ | ⟨f, hf, h⟩
    · rcases ih2 with ⟨f', hf', h'⟩ | ⟨f', hf', h'⟩
      · left
        refine ⟨f * f', fun hm => (hQ.mem_or_mem hm).elim hf hf', fun t ht hne => ?_⟩
        rw [map_mul] at hne
        exact ⟨h t ht (left_ne_zero_of_mul hne), h' t ht (right_ne_zero_of_mul hne)⟩
      · right
        exact ⟨f', hf', fun t ht htS => h' t ht htS.2⟩
    · right
      exact ⟨f, hf, fun t ht htS => h t ht htS.1⟩

theorem vanishingIdeal_isRadical {σ : Type*} (V : Set (σ → k)) :
    (MvPolynomial.vanishingIdeal k V).IsRadical := by
  intro p ⟨n, hn⟩
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hn ⊢
  intro x hx
  have := hn x hx
  rw [map_pow] at this
  exact (pow_eq_zero_iff'.1 this).1

/-- If `Q` is a minimal prime over the vanishing ideal of the coordinates of a constructible `S`,
then `S` contains a nonempty open subset `V(Q) ∩ D(f)` of `V(Q)`. -/
theorem IsZConstr.exists_open_of_minimalPrime {S : Set T} (hS : IsZConstr (k := k) S)
    (Q : Ideal (MvPolynomial (Fin (Module.finrank k T)) k))
    (hQ : Q ∈ (MvPolynomial.vanishingIdeal k (coords (k := k) '' S)).minimalPrimes) :
    ∃ f ∉ Q, ∀ t ∈ zlocus Q, MvPolynomial.eval (coords (k := k) t) f ≠ 0 → t ∈ S := by
  classical
  haveI : Q.IsPrime := hQ.1.1
  set I := MvPolynomial.vanishingIdeal k (coords (k := k) '' S) with hI
  rcases hS.dichotomy Q with h | ⟨f, hf, h⟩
  · exact h
  exfalso
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  have hg : ∀ Q' ∈ I.minimalPrimes, Q' ≠ Q → ∃ g ∈ Q', g ∉ Q := by
    intro Q' hQ' hne
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hle : Q' ≤ Q := fun g hg => hcon g hg
    exact hne (le_antisymm hle (hQ.2 ⟨hQ'.1.1, hQ'.1.2⟩ hle))
  choose! gg hgg1 hgg2 using hg
  set s := hfin.toFinset.erase Q with hs
  set G := f * ∏ Q' ∈ s, gg Q' with hG
  have hGQ : G ∉ Q := by
    rw [hG, Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance, not_or]
    refine ⟨hf, ?_⟩
    rw [Ideal.IsPrime.prod_mem_iff]
    push Not
    intro Q' hQ'
    have := Finset.mem_erase.1 hQ'
    exact hgg2 Q' (hfin.mem_toFinset.1 this.2) this.1
  have hGI : G ∈ I := by
    rw [hI, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨t, htS, rfl⟩
    by_contra hne
    change eval (coords (k := k) t) G ≠ 0 at hne
    rw [hG, map_mul, map_prod] at hne
    have hf0 : eval (coords (k := k) t) f ≠ 0 := left_ne_zero_of_mul hne
    have hprod := right_ne_zero_of_mul hne
    have hq : ∀ Q'' ∈ I.minimalPrimes, ∃ q ∈ Q'', eval (coords (k := k) t) q ≠ 0 := by
      intro Q'' hQ''
      by_cases hQQ : Q'' = Q
      · subst hQQ
        by_contra hcon
        push Not at hcon
        exact hf0 (h t (fun p hp => hcon p hp) htS)
      · refine ⟨gg Q'', hgg1 Q'' hQ'' hQQ, ?_⟩
        exact (Finset.prod_ne_zero_iff.1 hprod) Q'' (Finset.mem_erase.2 ⟨hQQ, hfin.mem_toFinset.2 hQ''⟩)
    choose! qq hqq1 hqq2 using hq
    have hP : (∏ Q'' ∈ hfin.toFinset, qq Q'') ∈ I := by
      have hrad : (∏ Q'' ∈ hfin.toFinset, qq Q'') ∈ I.radical := by
        rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
        intro Q'' hQ''
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem qq (hfin.mem_toFinset.2 hQ'')
        rw [hc]
        exact Ideal.mul_mem_right _ _ (hqq1 Q'' hQ'')
      exact vanishingIdeal_isRadical _ hrad
    have hP2 : (∏ Q'' ∈ hfin.toFinset, qq Q'') ∈
        MvPolynomial.vanishingIdeal k (coords (k := k) '' S) := hP
    have h0 := (MvPolynomial.mem_vanishingIdeal_iff.1 hP2) _ ⟨t, htS, rfl⟩
    change eval (coords (k := k) t) _ = 0 at h0
    rw [map_prod] at h0
    exact (Finset.prod_ne_zero_iff.2 fun Q'' hQ'' => hqq2 Q'' (hfin.mem_toFinset.1 hQ'')) h0
  exact hGQ (hQ.1.2 hGI)

section Infra

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem coords_equivFun_symm (c : Fin (Module.finrank k V) → k) :
    coords (k := k) ((Module.finBasis k V).equivFun.symm c) = c := by
  funext i
  simp [coords, Finsupp.single_apply]

theorem coords_injective : Function.Injective (coords (k := k) (V := V)) := by
  intro v w h
  apply (Module.finBasis k V).repr.injective
  ext i
  exact congrFun h i

/-- A linear map induces a `k`-algebra map on coordinate rings, compatible with evaluation. -/
theorem exists_polyHom {V' : Type*} [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
    (ℓ : V →ₗ[k] V') :
    ∃ ι : MvPolynomial (Fin (Module.finrank k V')) k →ₐ[k]
        MvPolynomial (Fin (Module.finrank k V)) k,
      ∀ v p, MvPolynomial.eval (coords (k := k) v) (ι p) =
        MvPolynomial.eval (coords (k := k) (ℓ v)) p := by
  have h : ∀ i : Fin (Module.finrank k V'), ∃ P : MvPolynomial (Fin (Module.finrank k V)) k,
      ∀ v, eval (coords (k := k) v) P = coords (k := k) (ℓ v) i := by
    intro i
    have hp : IsPolyFn (k := k) (V := V') (fun w => coords (k := k) w i) := ⟨X i, fun s => by simp⟩
    obtain ⟨P, hP⟩ := hp.comp_affine ℓ 0
    exact ⟨P, fun v => by simpa using (hP v).symm⟩
  choose P hP using h
  refine ⟨MvPolynomial.aeval P, fun v p => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [hP]

theorem eval_eq_of_algHom {σ : Type*} (ψ : MvPolynomial σ k →ₐ[k] k) (p : MvPolynomial σ k) :
    MvPolynomial.eval (fun i => ψ (X i)) p = ψ p := by
  exact (congrArg (fun φ : MvPolynomial σ k →ₐ[k] k => φ p) (MvPolynomial.aeval_unique ψ)).symm

/-- Pullback of polynomial functions along an affine map. -/
theorem exists_polyHom_affine {V V' : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup V'] [Module k V'] [FiniteDimensional k V'] (ℓ : V →ₗ[k] V') (v0 : V') :
    ∃ ι : MvPolynomial (Fin (Module.finrank k V')) k →ₐ[k]
        MvPolynomial (Fin (Module.finrank k V)) k,
      ∀ v p, MvPolynomial.eval (coords (k := k) v) (ι p) =
        MvPolynomial.eval (coords (k := k) (ℓ v + v0)) p := by
  have h : ∀ i : Fin (Module.finrank k V'), ∃ P : MvPolynomial (Fin (Module.finrank k V)) k,
      ∀ v, eval (coords (k := k) v) P = coords (k := k) (ℓ v + v0) i := by
    intro i
    have hp : IsPolyFn (k := k) (V := V') (fun w => coords (k := k) w i) := ⟨X i, fun s => by simp⟩
    obtain ⟨P, hP⟩ := hp.comp_affine ℓ v0
    exact ⟨P, fun v => by simpa using (hP v).symm⟩
  choose P hP using h
  refine ⟨MvPolynomial.aeval P, fun v p => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [hP]

end Infra

theorem exists_point_nonvanishing [IsAlgClosed k] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) k))
    [P.IsPrime] (g : MvPolynomial (Fin n) k) (hg : g ∉ P) :
    ∃ x : Fin n → k, (∀ p ∈ P, MvPolynomial.eval x p = 0) ∧ MvPolynomial.eval x g ≠ 0 := by
  have h := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := k) P
  rw [← h, MvPolynomial.mem_vanishingIdeal_iff] at hg
  push Not at hg
  obtain ⟨x, hx, hgx⟩ := hg
  refine ⟨x, fun p hp => ?_, hgx⟩
  simpa using (MvPolynomial.mem_zeroLocus_iff.1 hx) p hp

section Fibre

variable {W U : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]

/-- The projection `T → W` along a splitting `T ≃ W × U`. -/
def projW (e : (W × U) ≃ₗ[k] T) : T →ₗ[k] W := (LinearMap.fst k W U).comp e.symm.toLinearMap

/-- The projection `T → U` along a splitting `T ≃ W × U`. -/
def projU (e : (W × U) ≃ₗ[k] T) : T →ₗ[k] U := (LinearMap.snd k W U).comp e.symm.toLinearMap

/-- The pullback of polynomial functions along `projW`. -/
def projHom (e : (W × U) ≃ₗ[k] T) :
    MvPolynomial (Fin (Module.finrank k W)) k →ₐ[k] MvPolynomial (Fin (Module.finrank k T)) k :=
  Classical.choose (exists_polyHom (projW e))

theorem eval_projHom (e : (W × U) ≃ₗ[k] T) (t : T) (p : MvPolynomial (Fin (Module.finrank k W)) k) :
    MvPolynomial.eval (coords (k := k) t) (projHom e p) =
      MvPolynomial.eval (coords (k := k) (projW e t)) p :=
  Classical.choose_spec (exists_polyHom (projW e)) t p

/-- **Generic fibre dimension** (for one component). -/
theorem exists_fibre_lower [IsAlgClosed k] (e : (W × U) ≃ₗ[k] T) (S : Set T)
    (Q : Ideal (MvPolynomial (Fin (Module.finrank k T)) k)) [Q.IsPrime]
    (f : MvPolynomial (Fin (Module.finrank k T)) k) (hfQ : f ∉ Q)
    (hf : ∀ t ∈ zlocus Q, MvPolynomial.eval (coords (k := k) t) f ≠ 0 → t ∈ S) :
    ∃ (d : ℕ) (w0 : W),
      ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ Q) ≤
        ringKrullDim (MvPolynomial (Fin (Module.finrank k W)) k ⧸ Q.comap (projHom e)) + d ∧
      (d : WithBot ℕ∞) ≤ closureDim (k := k) {u : U | e (w0, u) ∈ S} := by
  classical
  set P' := Q.comap (projHom e) with hP'
  let ι : (MvPolynomial (Fin (Module.finrank k W)) k ⧸ P') →ₐ[k]
      (MvPolynomial (Fin (Module.finrank k T)) k ⧸ Q) :=
    Ideal.quotientMapₐ Q (projHom e) le_rfl
  have hι : Function.Injective ι := Ideal.quotientMap_injective
  have hh : Ideal.Quotient.mk Q f ≠ 0 := fun h => hfQ (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨d, g, a, y, hg, hdim', -, H⟩ := exists_generic_fibre ι hι _ hh
  obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective g
  have hg' : g' ∉ P' := fun h => hg (Ideal.Quotient.eq_zero_iff_mem.2 h)
  obtain ⟨x, hxP, hxg⟩ := exists_point_nonvanishing P' g' hg'
  let σ : (MvPolynomial (Fin (Module.finrank k W)) k ⧸ P') →ₐ[k] k :=
    Ideal.Quotient.liftₐ P' (MvPolynomial.aeval x) (fun p hp => by simpa using hxP p hp)
  have hσg : σ (Ideal.Quotient.mk P' g') ≠ 0 := by simpa [σ] using hxg
  obtain ⟨hA0, hA⟩ := H σ hσg
  have hdim := hdim'.le
  refine ⟨d, (Module.finBasis k W).equivFun.symm x, hdim, ?_⟩
  set w0 : W := (Module.finBasis k W).equivFun.symm x with hw0
  choose Y hY using fun i => Ideal.Quotient.mk_surjective (y i)
  have hYU : ∀ i, ∃ Y' : MvPolynomial (Fin (Module.finrank k U)) k,
      ∀ u, MvPolynomial.eval (coords (k := k) u) Y' =
        MvPolynomial.eval (coords (k := k) (e (w0, u))) (Y i) := by
    intro i
    have hp : IsPolyFn (k := k) (V := T) (fun t => MvPolynomial.eval (coords (k := k) t) (Y i)) :=
      isPolyFn_eval _
    obtain ⟨Y', hY'⟩ := hp.comp_affine ((e : (W × U) →ₗ[k] T).comp (LinearMap.inr k W U))
      (e (w0, 0))
    refine ⟨Y', fun u => ?_⟩
    have hE : ((e : (W × U) →ₗ[k] T).comp (LinearMap.inr k W U)) u + e (w0, 0) = e (w0, u) := by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.inr_apply, ← map_add]
      simp
    rw [← hY' u]; dsimp only; rw [hE]
  choose Y' hY' using hYU
  set Aσ := MvPolynomial.map (σ : _ →+* k) a with hAσ
  have key : ∀ t : Fin d → k, MvPolynomial.eval t Aσ ≠ 0 →
      ∃ u, e (w0, u) ∈ S ∧ ∀ i, MvPolynomial.eval (coords (k := k) u) (Y' i) = t i := by
    intro t ht
    obtain ⟨ψ, hψι, hψh, hψy⟩ := hA t ht
    let ψ' : MvPolynomial (Fin (Module.finrank k T)) k →ₐ[k] k :=
      ψ.comp (Ideal.Quotient.mkₐ k Q)
    set t' : T := (Module.finBasis k T).equivFun.symm (fun i => ψ' (MvPolynomial.X i)) with ht'
    have hct' : coords (k := k) t' = fun i => ψ' (MvPolynomial.X i) := coords_equivFun_symm _
    have hev : ∀ p, MvPolynomial.eval (coords (k := k) t') p = ψ' p := by
      intro p; rw [hct']; exact eval_eq_of_algHom ψ' p
    have hzl : t' ∈ zlocus Q := by
      intro p hp
      rw [hev]
      simp [ψ', Ideal.Quotient.eq_zero_iff_mem.2 hp]
    have hfS : t' ∈ S := by
      refine hf t' hzl ?_
      rw [hev]
      simpa [ψ'] using hψh
    have hproj : projW e t' = w0 := by
      apply coords_injective (k := k)
      funext i
      have h1 : coords (k := k) (projW e t') i =
          MvPolynomial.eval (coords (k := k) (projW e t')) (MvPolynomial.X i) := by simp
      rw [h1, ← eval_projHom, hev]
      have h2 := AlgHom.congr_fun hψι (Ideal.Quotient.mk P' (MvPolynomial.X i))
      simp only [AlgHom.comp_apply] at h2
      have h3 : ι (Ideal.Quotient.mk P' (MvPolynomial.X i)) =
          Ideal.Quotient.mk Q (projHom e (MvPolynomial.X i)) := rfl
      simp only [ψ', AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [← h3, h2]
      rw [hw0, coords_equivFun_symm]
      simp [σ]
    refine ⟨(e.symm t').2, ?_, fun i => ?_⟩
    · have : e (w0, (e.symm t').2) = t' := by
        rw [← hproj]
        change e ((e.symm t').1, (e.symm t').2) = t'
        simp
      rw [this]; exact hfS
    · rw [hY', show e (w0, (e.symm t').2) = t' from ?_, hev]
      · simp only [ψ', AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hY]
        exact hψy i
      · rw [← hproj]
        change e ((e.symm t').1, (e.symm t').2) = t'
        simp
  unfold closureDim
  by_contra hlt
  push Not at hlt
  set Sw : Set U := {u : U | e (w0, u) ∈ S} with hSw
  let Φ : MvPolynomial (Fin d) k →ₐ[k] (MvPolynomial (Fin (Module.finrank k U)) k ⧸
      MvPolynomial.vanishingIdeal k (coords (k := k) '' Sw)) :=
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk _ (Y' i))
  have hΦ : ∀ p, Φ p = Ideal.Quotient.mk _ (MvPolynomial.aeval Y' p) := by
    intro p
    have : Φ = (Ideal.Quotient.mkₐ k (MvPolynomial.vanishingIdeal k (coords (k := k) '' Sw))).comp
        (MvPolynomial.aeval Y') := by
      apply MvPolynomial.algHom_ext
      intro i; simp [Φ]
    rw [this]; rfl
  have hev : ∀ (u : U) p, MvPolynomial.eval (coords (k := k) u) (MvPolynomial.aeval Y' p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval (coords (k := k) u) (Y' i)) p := by
    intro u p
    have := congrArg (fun φ : MvPolynomial (Fin d) k →ₐ[k] k => φ p)
      (MvPolynomial.comp_aeval (R := k) Y'
        (MvPolynomial.aeval (coords (k := k) u) : MvPolynomial (Fin (Module.finrank k U)) k →ₐ[k] k))
    simpa using this
  refine LineAvoid.not_injective_of_ringKrullDim_lt (σ := Fin d) (by simpa using hlt) Φ ?_
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [hΦ, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_vanishingIdeal_iff] at hp
  have hprod : p * Aσ = 0 := by
    apply MvPolynomial.funext
    intro t
    rw [map_mul, map_zero]
    by_cases ht : MvPolynomial.eval t Aσ = 0
    · rw [ht, mul_zero]
    · obtain ⟨u, hu, hut⟩ := key t ht
      have := hp (coords (k := k) u) ⟨u, hu, rfl⟩
      have h2 : MvPolynomial.eval (coords (k := k) u) (MvPolynomial.aeval Y' p) = 0 := by
        simpa using this
      rw [hev] at h2
      have : (fun i => MvPolynomial.eval (coords (k := k) u) (Y' i)) = t := funext hut
      rw [this] at h2
      rw [h2, zero_mul]
  exact (mul_eq_zero.1 hprod).resolve_right hA0

/-- Krull dimension of an integral algebra is at most that of the base (no injectivity needed). -/
theorem ringKrullDim_le_of_algebra_isIntegral (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] : ringKrullDim B ≤ ringKrullDim A :=
  Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
    fun _ _ h ↦ Ideal.IsIntegral.comap_lt_comap h

theorem closureDim_empty {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    closureDim (k := k) (∅ : Set V) = ⊥ := by
  unfold closureDim
  have : MvPolynomial.vanishingIdeal k (coords (k := k) '' (∅ : Set V)) = ⊤ := by
    rw [eq_top_iff]; intro p _
    rw [MvPolynomial.mem_vanishingIdeal_iff]; simp
  rw [this]
  haveI : Subsingleton (MvPolynomial (Fin (Module.finrank k V)) k ⧸ (⊤ : Ideal _)) :=
    Ideal.Quotient.subsingleton_iff.2 rfl
  exact ringKrullDim_eq_bot_of_subsingleton

theorem ringKrullDim_mvPolynomial_fin (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) k) = (n : WithBot ℕ∞) := by
  have h := MvPolynomial.ringKrullDim_of_isNoetherianRing (R := k) (ι := Fin n)
  simpa [ringKrullDim_eq_zero_of_field] using h

/-- **Generic fibre dimension, upper bound (dominant case).** If `Q` is a prime of `k[T]` with
`Q ∩ k[W] = 0`, then for `w` in a nonempty open subset of `W` the fibre of `V(Q)` over `w` has
`dim cl + dim W ≤ dim k[T]/Q`. -/
theorem exists_fibre_upper_dominant [IsAlgClosed k] (e : (W × U) ≃ₗ[k] T)
    (Q : Ideal (MvPolynomial (Fin (Module.finrank k T)) k)) [Q.IsPrime]
    (hP : Q.comap (projHom e) = ⊥) :
    ∃ F : MvPolynomial (Fin (Module.finrank k W)) k, F ≠ 0 ∧
      ∀ w : W, MvPolynomial.eval (coords (k := k) w) F ≠ 0 →
        closureDim (k := k) {u : U | e (w, u) ∈ zlocus Q} + (Module.finrank k W : WithBot ℕ∞) ≤
          ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ Q) := by
  classical
  let ι : MvPolynomial (Fin (Module.finrank k W)) k →ₐ[k]
      (MvPolynomial (Fin (Module.finrank k T)) k ⧸ Q) :=
    (Ideal.Quotient.mkₐ k Q).comp (projHom e)
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 : projHom e p ∈ Q := (Ideal.Quotient.eq_zero_iff_mem (I := Q)).1 hp
    have : p ∈ Q.comap (projHom e) := h1
    rwa [hP] at this
  obtain ⟨d, g, a, y, hg, hdim, hint, -⟩ := exists_generic_fibre ι hι (1 : _) one_ne_zero
  refine ⟨g, hg, fun w hw => ?_⟩
  set Z : Set U := {u : U | e (w, u) ∈ zlocus Q} with hZ
  set J := MvPolynomial.vanishingIdeal k (coords (k := k) '' Z) with hJ
  have hclos : closureDim (k := k) Z = ringKrullDim (MvPolynomial (Fin (Module.finrank k U)) k ⧸ J) :=
    rfl
  let σ : MvPolynomial (Fin (Module.finrank k W)) k →ₐ[k] k := MvPolynomial.aeval (coords (k := k) w)
  have hσ : ∀ p, σ p = MvPolynomial.eval (coords (k := k) w) p := fun p => by
    rfl
  have hσg : σ g ≠ 0 := by rw [hσ]; exact hw
  obtain ⟨ιw, hιw⟩ := exists_polyHom_affine
    ((e : (W × U) →ₗ[k] T).comp (LinearMap.inr k W U)) (e (w, 0))
  obtain ⟨ιU, hιU⟩ := exists_polyHom (projU e)
  have hE : ∀ z : U, ((e : (W × U) →ₗ[k] T).comp (LinearMap.inr k W U)) z + e (w, 0) = e (w, z) := by
    intro z
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.inr_apply, ← map_add]
    simp
  have hιw' : ∀ z p, MvPolynomial.eval (coords (k := k) z) (ιw p) =
      MvPolynomial.eval (coords (k := k) (e (w, z))) p := fun z p => by rw [hιw, hE]
  have hmemJ : ∀ p : MvPolynomial (Fin (Module.finrank k U)) k,
      (∀ z ∈ Z, MvPolynomial.eval (coords (k := k) z) p = 0) → p ∈ J := by
    intro p hp
    rw [hJ, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨z, hz, rfl⟩
    exact hp z hz
  let θ : (MvPolynomial (Fin (Module.finrank k T)) k ⧸ Q) →ₐ[k]
      (MvPolynomial (Fin (Module.finrank k U)) k ⧸ J) :=
    Ideal.Quotient.liftₐ Q ((Ideal.Quotient.mkₐ k J).comp ιw) (fun q hq => by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      refine hmemJ _ fun z hz => ?_
      rw [hιw']; exact hz q hq)
  have hθ : ∀ p, θ (Ideal.Quotient.mk Q p) = Ideal.Quotient.mk J (ιw p) := fun p => rfl
  have hθsurj : Function.Surjective θ := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨Ideal.Quotient.mk Q (ιU p), ?_⟩
    rw [hθ, Ideal.Quotient.eq]
    refine hmemJ _ fun z hz => ?_
    rw [map_sub, hιw', hιU]
    have : projU e (e (w, z)) = z := by simp [projU]
    rw [this, sub_self]
  have hθι : ∀ p, θ (ι p) = algebraMap k _ (σ p) := by
    intro p
    show θ (Ideal.Quotient.mk Q (projHom e p)) = _
    rw [hθ]
    show Ideal.Quotient.mk J (ιw (projHom e p)) = Ideal.Quotient.mk J (MvPolynomial.C (σ p))
    rw [Ideal.Quotient.eq]
    refine hmemJ _ fun z hz => ?_
    rw [map_sub, hιw', eval_projHom, hσ]
    have : projW e (e (w, z)) = w := by simp [projW]
    rw [this]; simp
  -- the ring map from the polynomial ring
  let φ : MvPolynomial (Fin d) k →+* (MvPolynomial (Fin (Module.finrank k U)) k ⧸ J) :=
    MvPolynomial.eval₂Hom (algebraMap k _) (fun i => θ (y i))
  letI : Algebra (MvPolynomial (Fin d) k) (MvPolynomial (Fin (Module.finrank k U)) k ⧸ J) :=
    φ.toAlgebra
  have hcomp : φ.comp (MvPolynomial.map (σ : _ →+* k)) =
      (θ : _ →+* _).comp (MvPolynomial.eval₂Hom ι.toRingHom y) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [φ, hθι]
    · intro i
      simp [φ]
  have hintegral : Algebra.IsIntegral (MvPolynomial (Fin d) k)
      (MvPolynomial (Fin (Module.finrank k U)) k ⧸ J) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨x, rfl⟩ := hθsurj b
    obtain ⟨n, p, hpm, hp⟩ := hint x
    have hc : IsIntegral (MvPolynomial (Fin d) k) (θ (ι g ^ n * x)) := by
      refine ⟨p.map (MvPolynomial.map (σ : _ →+* k)), hpm.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      show Polynomial.eval₂ (φ.comp _) _ p = 0
      rw [hcomp]
      have := congrArg θ.toRingHom hp
      rw [Polynomial.hom_eval₂, map_zero] at this
      exact this
    have hsc : θ (ι g ^ n * x) = algebraMap k _ (σ g ^ n) * θ x := by
      rw [map_mul, map_pow, hθι, map_pow]
    have hu : IsUnit (σ g ^ n) := (isUnit_iff_ne_zero.2 hσg).pow n
    obtain ⟨u, hu'⟩ := hu
    have : θ x = algebraMap k _ ((↑u⁻¹ : k)) * θ (ι g ^ n * x) := by
      rw [hsc, ← mul_assoc, ← map_mul, ← hu']
      simp
    rw [this]
    refine IsIntegral.mul ?_ hc
    have : algebraMap k (MvPolynomial (Fin (Module.finrank k U)) k ⧸ J) (↑u⁻¹ : k) =
        algebraMap (MvPolynomial (Fin d) k) _ (MvPolynomial.C (↑u⁻¹ : k)) := by
      show _ = φ _
      simp [φ]
    rw [this]
    exact isIntegral_algebraMap
  have hB := ringKrullDim_le_of_algebra_isIntegral (MvPolynomial (Fin d) k)
    (MvPolynomial (Fin (Module.finrank k U)) k ⧸ J)
  rw [ringKrullDim_mvPolynomial_fin] at hB
  rw [hclos]
  have hD : ringKrullDim (MvPolynomial (Fin (Module.finrank k W)) k) = (Module.finrank k W : WithBot ℕ∞) :=
    ringKrullDim_mvPolynomial_fin _
  rw [hdim, hD, add_comm (Module.finrank k W : WithBot ℕ∞)]
  exact add_le_add hB le_rfl

/-- Fibre of `V(Q)` is empty over a generic point if `Q ∩ k[W] ≠ 0`. -/
theorem exists_fibre_upper_nondominant [IsAlgClosed k] (e : (W × U) ≃ₗ[k] T)
    (Q : Ideal (MvPolynomial (Fin (Module.finrank k T)) k))
    (hP : Q.comap (projHom e) ≠ ⊥) :
    ∃ F : MvPolynomial (Fin (Module.finrank k W)) k, F ≠ 0 ∧
      ∀ w : W, MvPolynomial.eval (coords (k := k) w) F ≠ 0 →
        {u : U | e (w, u) ∈ zlocus Q} = ∅ := by
  obtain ⟨g, hg, hg0⟩ := (Submodule.ne_bot_iff _).1 hP
  refine ⟨g, hg0, fun w hw => ?_⟩
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro hu
  have h1 := hu _ (Ideal.mem_comap.1 hg)
  rw [eval_projHom] at h1
  have : projW e (e (w, u)) = w := by simp [projW]
  rw [this] at h1
  exact hw h1


/-- If a finite intersection of ideals `J i` lies in `I`, then `dim R/I` is bounded by the
dimension of one of the `R/J i`. -/
theorem exists_ringKrullDim_quotient_le_of_inf_le {R ι : Type*} [CommRing R] (s : Finset ι)
    (hs : s.Nonempty) (J : ι → Ideal R) (I : Ideal R) (h : s.inf J ≤ I) :
    ∃ i ∈ s, ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ J i) := by
  classical
  obtain ⟨i, his, hi⟩ := Finset.exists_mem_eq_sup' hs (fun i => ringKrullDim (R ⧸ J i))
  refine ⟨i, his, ?_⟩
  rw [← hi]
  rw [ringKrullDim_quotient, Order.krullDim]
  refine iSup_le fun p => ?_
  have hp0 : (p.head).1 ∈ PrimeSpectrum.zeroLocus (I : Set R) := p.head.2
  rw [PrimeSpectrum.mem_zeroLocus] at hp0
  have hP : (p.head.1).asIdeal.IsPrime := (p.head.1).isPrime
  obtain ⟨j, hjs, hj⟩ := (hP.inf_le').1 (h.trans hp0)
  have hmem : ∀ m, (p m).1 ∈ PrimeSpectrum.zeroLocus (J j : Set R) := by
    intro m
    rw [PrimeSpectrum.mem_zeroLocus]
    exact hj.trans (p.head_le m)
  let q : LTSeries (PrimeSpectrum.zeroLocus (J j : Set R)) :=
    { length := p.length
      toFun := fun m => ⟨(p m).1, hmem m⟩
      step := fun m => p.step m }
  have hq : (p.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J j) := by
    rw [ringKrullDim_quotient]
    exact Order.LTSeries.length_le_krullDim q
  exact hq.trans (Finset.le_sup' (fun i => ringKrullDim (R ⧸ J i)) hjs)

/-- A point of a set `S` lies in `V(Q)` for some minimal prime `Q` over the vanishing ideal. -/
theorem exists_minimalPrime_mem_zlocus {S : Set T} {t : T} (ht : t ∈ S) :
    ∃ Q ∈ (MvPolynomial.vanishingIdeal k (coords (k := k) '' S)).minimalPrimes, t ∈ zlocus Q := by
  classical
  set I := MvPolynomial.vanishingIdeal k (coords (k := k) '' S) with hI
  by_contra hcon
  push Not at hcon
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  have hq : ∀ Q'' ∈ I.minimalPrimes, ∃ q ∈ Q'', eval (coords (k := k) t) q ≠ 0 := by
    intro Q'' hQ''
    by_contra h
    push Not at h
    exact hcon Q'' hQ'' (fun p hp => h p hp)
  choose! qq hqq1 hqq2 using hq
  have hrad : (∏ Q'' ∈ hfin.toFinset, qq Q'') ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
    intro Q'' hQ''
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem qq (hfin.mem_toFinset.2 hQ'')
    rw [hc]
    exact Ideal.mul_mem_right _ _ (hqq1 Q'' hQ'')
  have hP : (∏ Q'' ∈ hfin.toFinset, qq Q'') ∈ I := vanishingIdeal_isRadical _ hrad
  have h0 := (MvPolynomial.mem_vanishingIdeal_iff.1 hP) _ ⟨t, ht, rfl⟩
  change eval (coords (k := k) t) _ = 0 at h0
  rw [map_prod] at h0
  exact (Finset.prod_ne_zero_iff.2 fun Q'' hQ'' => hqq2 Q'' (hfin.mem_toFinset.1 hQ'')) h0

/-- The quotient of `R` by the preimage of an ideal `Q` of `R ⧸ I` has the dimension of the
quotient of `R ⧸ I` by `Q`. -/
theorem ringKrullDim_quotient_comap_mk' {R : Type*} [CommRing R] (I : Ideal R)
    (Q : Ideal (R ⧸ I)) :
    ringKrullDim (R ⧸ Q.comap (Ideal.Quotient.mk I)) = ringKrullDim ((R ⧸ I) ⧸ Q) := by
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE
    (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _) : I ≤ Q.comap (Ideal.Quotient.mk I))),
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

/-- A nonzero quotient of a polynomial ring has a minimal prime (over the ideal) of full
dimension. -/
theorem exists_minimalPrime_dim_eq {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (hI : I ≠ ⊤) :
    ∃ Q ∈ I.minimalPrimes, ringKrullDim (MvPolynomial (Fin n) k ⧸ Q) =
      ringKrullDim (MvPolynomial (Fin n) k ⧸ I) := by
  haveI : Nontrivial (MvPolynomial (Fin n) k ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  haveI : FiniteRingKrullDim (MvPolynomial (Fin n) k ⧸ I) := by
    rw [finiteRingKrullDim_iff_ne_bot_and_top]
    refine ⟨?_, ?_⟩
    · have h0 := (zero_le_ringKrullDim_iff_nontrivial (R := MvPolynomial (Fin n) k ⧸ I)).2 inferInstance
      exact ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0) h0)
    · have h := (ringKrullDim_quotient_le I).trans_eq
        (MvPolynomial.ringKrullDim_of_isNoetherianRing (R := k) (ι := Fin n))
      simp only [ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card,
        Fintype.card_fin] at h
      exact ne_of_lt (lt_of_le_of_lt h (by
        first
          | exact WithBot.coe_lt_coe.2 (ENat.coe_lt_top n)
          | simpa [← WithBot.coe_top] using WithBot.coe_lt_coe.2 (ENat.coe_lt_top n)
          | exact WithBot.coe_lt_top _))
  obtain ⟨p, hp, hdim⟩ := exists_mem_minimalPrimes_ringKrullDim_quotient_eq
    (MvPolynomial (Fin n) k ⧸ I)
  refine ⟨p.comap (Ideal.Quotient.mk I), ?_, ?_⟩
  · rw [Ideal.minimalPrimes_eq_comap]; exact ⟨p, hp, rfl⟩
  · rw [ringKrullDim_quotient_comap_mk', hdim]

/-- **Fibre dimension theorem for constructible sets** (EGA IV 9.7.7 / Chevalley, `k = k̄`). -/
theorem closureDim_add_le_of_fibres_aux [IsAlgClosed k] (e : (W × U) ≃ₗ[k] T) (S : Set T)
    (hS : IsZConstr (k := k) S) (b c : ℕ)
    (hbase : closureDim (k := k) {σ : W | ∃ u, e (σ, u) ∈ S} + b ≤
      (Module.finrank k W : WithBot ℕ∞))
    (hfib : ∀ σ : W, closureDim (k := k) {u : U | e (σ, u) ∈ S} + c ≤
      (Module.finrank k U : WithBot ℕ∞)) :
    closureDim (k := k) S + ((b + c : ℕ) : WithBot ℕ∞) ≤ (Module.finrank k T : WithBot ℕ∞) := by
  classical
  set I := MvPolynomial.vanishingIdeal k (coords (k := k) '' S) with hI
  have hdimS : closureDim (k := k) S = ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ I) :=
    rfl
  by_cases hIt : I = ⊤
  · have : Subsingleton (MvPolynomial (Fin (Module.finrank k T)) k ⧸ I) := by
      rw [hIt]; exact Ideal.Quotient.subsingleton_iff.2 rfl
    rw [hdimS, ringKrullDim_eq_bot_of_subsingleton, WithBot.bot_add]
    exact bot_le
  obtain ⟨Q, hQ, hQdim⟩ := exists_minimalPrime_dim_eq I hIt
  haveI : Q.IsPrime := hQ.1.1
  obtain ⟨f, hfQ, hf⟩ := hS.exists_open_of_minimalPrime Q hQ
  obtain ⟨d, w0, hd1, hd2⟩ := exists_fibre_lower e S Q f hfQ hf
  have hJ : MvPolynomial.vanishingIdeal k (coords (k := k) '' {σ : W | ∃ u, e (σ, u) ∈ S}) ≤
      Q.comap (projHom e) := by
    intro p hp
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hp
    apply hQ.1.2
    rw [hI, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨t, ht, rfl⟩
    have := hp (coords (k := k) (projW e t)) ⟨projW e t, ⟨(e.symm t).2, by simpa [projW] using ht⟩, rfl⟩
    simpa [eval_projHom] using this
  have hD : ringKrullDim (MvPolynomial (Fin (Module.finrank k W)) k ⧸ Q.comap (projHom e)) ≤
      closureDim (k := k) {σ : W | ∃ u, e (σ, u) ∈ S} :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hJ) (Ideal.Quotient.factor_surjective hJ)
  have hfin : Module.finrank k T = Module.finrank k W + Module.finrank k U := by
    rw [← e.finrank_eq, Module.finrank_prod]
  have h3 : (d : WithBot ℕ∞) + c ≤ (Module.finrank k U : WithBot ℕ∞) :=
    (add_le_add hd2 le_rfl |>.trans (hfib w0))
  calc closureDim (k := k) S + ((b + c : ℕ) : WithBot ℕ∞)
      = ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ Q) + ((b + c : ℕ) : WithBot ℕ∞) := by
        rw [hdimS, hQdim]
    _ ≤ (closureDim (k := k) {σ : W | ∃ u, e (σ, u) ∈ S} + d) + ((b + c : ℕ) : WithBot ℕ∞) :=
        add_le_add (hd1.trans (add_le_add hD le_rfl)) le_rfl
    _ = (closureDim (k := k) {σ : W | ∃ u, e (σ, u) ∈ S} + b) + ((d : WithBot ℕ∞) + c) := by
        push_cast; ring
    _ ≤ (Module.finrank k W : WithBot ℕ∞) + (Module.finrank k U : WithBot ℕ∞) :=
        add_le_add hbase h3
    _ = (Module.finrank k T : WithBot ℕ∞) := by rw [hfin]; push_cast; rfl

end Fibre

end KLOS.Ji

end
