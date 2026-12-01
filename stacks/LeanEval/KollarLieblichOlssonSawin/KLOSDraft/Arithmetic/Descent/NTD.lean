module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RestrictSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NodesHilbert
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NodesLnt
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Core

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# D6: Néron torsion descent (NTD) — assembly (see `blueprint/B-descent.md` §0.2, §2)

* `good_points`: Steps 1–6 for an abelian scheme `J` over `A = k[X]_f`: an infinite set of
  rational points `a` at which the specialization `𝒥(U_Ω) → 𝒥_a(Ω)` has torsion kernel for every
  algebraically closed `Ω ⊇ k` (group-theoretic core `torsion_core_mul`, LNT, D1, D2, D3, D4).
* `neron_torsion_descent` (NTD): Picard bookkeeping.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {f : k[X]} {J : Over (Spec (CommRingCat.of (Localization.Away f)))} [GrpObj J]

theorem FibMap_injective {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (ι : L →ₐ[k] L') (a : L) (h : IsUnit (Polynomial.aeval a f))
    (h' : IsUnit (Polynomial.aeval (ι a) f)) : Function.Injective (FibMap f J ι a h h') := by
  have e : ι.toRingHom.comp (evalAwayR f a h).toRingHom = (evalAwayR f (ι a) h').toRingHom := by
    rw [← evalAwayR_comp f ι a h h']; rfl
  unfold FibMap
  generalize_proofs pf
  revert pf
  rw [← e]
  intro pf
  exact PtsAt.map_injective_of_field J ι.toRingHom _

/-- Torsion of the specialization kernel at a fixed point, for the data of `lnt_for_ntd`. -/
theorem torsion_at_point (Tr : TraceData f J) [IsCommMonObj J] [IsAbelianScheme J]
    [CharZero Tr.k₁]
    (hdec : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (ι : Tr.k₁ →ₐ[k] Ω)
      (s : Sec f J Ω), ∃ (x : PtsAt Tr.B ι.toRingHom) (g : Sec f J Tr.k₁),
        s = Tr.τSec Ω ι.toRingHom ι.comp_algebraMap x * SecMap f J ι g)
    (a : k) (ha : f.eval a ≠ 0)
    (hZ : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
      (θ : Tr.k₁ →+* Ω) (hθ : θ.comp (algebraMap k Tr.k₁) = algebraMap k Ω)
      (p : Ω) (hp : p = algebraMap k Ω a) (h : IsUnit (Polynomial.aeval p f)),
      Finite {x : PtsAt Tr.B θ //
        Tr.τ θ (evalAwayR f p h).toRingHom (Tr.compat_pt Ω θ hθ p h) x = 1})
    (hgood : ∀ h : IsUnit (Polynomial.aeval (algebraMap k Tr.k₁ a) f), ∀ s : Sec f J Tr.k₁,
      Sp f J Tr.k₁ (algebraMap k Tr.k₁ a) h s = 1 → IsOfFinOrder s)
    (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (hu : IsUnit (Polynomial.aeval (algebraMap k Ω a) f)) (s : Sec f J Ω)
    (hs : Sp f J Ω (algebraMap k Ω a) hu s = 1) : IsOfFinOrder s := by
  classical
  haveI : Algebra.IsAlgebraic k Tr.k₁ := Algebra.IsAlgebraic.of_finite k Tr.k₁
  let ι : Tr.k₁ →ₐ[k] Ω := IsAlgClosed.lift
  have hι : ι (algebraMap k Tr.k₁ a) = algebraMap k Ω a := ι.commutes a
  have h₁ : IsUnit (Polynomial.aeval (algebraMap k Tr.k₁ a) f) := isUnit_aeval_algebraMap f a ha
  suffices H : ∀ (p : Ω) (hp : p = ι (algebraMap k Tr.k₁ a)) (hu : IsUnit (Polynomial.aeval p f))
      (s : Sec f J Ω), Sp f J Ω p hu s = 1 → IsOfFinOrder s from
    H _ hι.symm hu s hs
  rintro p rfl hu s hs
  obtain ⟨H', _, _, _, _, ρ, _, e, he1, he2⟩ := fibre_group Tr a ha
  have hθ : ι.toRingHom.comp (algebraMap k Tr.k₁) = algebraMap k Ω := ι.comp_algebraMap
  have hid : (RingHom.id Tr.k₁).comp (algebraMap k Tr.k₁) = algebraMap k Tr.k₁ := rfl
  refine torsion_core_mul (SecMap f J ι).range (PtsAt.map Tr.B ι.toRingHom (RingHom.comp_id _)).range
    (FibMap f J ι (algebraMap k Tr.k₁ a) h₁ hu).range (Tr.τSec Ω ι.toRingHom hθ)
    (Sp f J Ω (ι (algebraMap k Tr.k₁ a)) hu) ?_ ?_ ?_ ?_ ?_ ?_ s hs
  · intro s
    obtain ⟨x, g, hg⟩ := hdec Ω ι s
    exact ⟨x, SecMap f J ι g, ⟨g, rfl⟩, hg⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨_, (Sp_SecMap f J ι _ h₁ hu g).symm⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, (Tr.τSec_natural Ω ι y).symm⟩
  · intro x hx
    obtain ⟨w, hw⟩ := hx
    have hσ := Tr.Sp_τSec Ω ι.toRingHom hθ (ι (algebraMap k Tr.k₁ a)) hu x
    set h' := (e Tr.k₁ (RingHom.id _) hid (algebraMap k Tr.k₁ a) rfl h₁).symm w with hh'
    have hmap : e Ω ι.toRingHom hθ (ι (algebraMap k Tr.k₁ a)) hι hu
        (PtsAt.map H' ι.toRingHom (RingHom.comp_id _) h') =
        Sp f J Ω (ι (algebraMap k Tr.k₁ a)) hu (Tr.τSec Ω ι.toRingHom hθ x) := by
      rw [he2 Tr.k₁ Ω ι (RingHom.id _) ι.toRingHom (RingHom.comp_id _) hid hθ
        (algebraMap k Tr.k₁ a) rfl hι h₁ hu h', hh', MulEquiv.apply_symm_apply, hw]
    have hΩ : ∃ g : PtsAt Tr.B ι.toRingHom, g ≫ ρ =
        PtsAt.map H' ι.toRingHom (RingHom.comp_id _) h' := by
      refine ⟨x, ?_⟩
      apply (e Ω ι.toRingHom hθ (ι (algebraMap k Tr.k₁ a)) hι hu).injective
      rw [he1 Ω ι.toRingHom hθ _ hι hu x, hmap, hσ]
    obtain ⟨n, hn, g₁, hg₁⟩ := norm_point_pts ρ Ω ι.toRingHom h' hΩ
    refine ⟨n, hn, PtsAt.map Tr.B ι.toRingHom (RingHom.comp_id _) g₁, ⟨g₁, rfl⟩, ?_⟩
    have hass : PtsAt.map Tr.B ι.toRingHom (RingHom.comp_id _) g₁ ≫ ρ =
        PtsAt.map H' ι.toRingHom (RingHom.comp_id _) (g₁ ≫ ρ) := by
      simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk]
      exact Category.assoc _ _ _
    rw [Tr.Sp_τSec Ω ι.toRingHom hθ _ hu, ← he1 Ω ι.toRingHom hθ _ hι hu, hass, hg₁, map_pow,
      map_pow, hmap]
  · intro x hx
    rw [Tr.Sp_τSec Ω ι.toRingHom hθ _ hu] at hx
    have hfin := hZ Ω ι.toRingHom hθ (ι (algebraMap k Tr.k₁ a)) hι hu
    let K := MonoidHom.ker (Tr.τ ι.toRingHom (evalAwayR f (ι (algebraMap k Tr.k₁ a)) hu).toRingHom
      (Tr.compat_pt Ω ι.toRingHom hθ _ hu))
    haveI : Finite K := hfin
    obtain ⟨n, hn, h⟩ := (isOfFinOrder_of_finite (⟨x, hx⟩ : K)).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by
      have := congrArg Subtype.val h
      rwa [Subgroup.coe_pow] at this⟩
  · rintro _ ⟨g, rfl⟩ hg
    rw [Sp_SecMap f J ι _ h₁ hu g] at hg
    have := FibMap_injective ι (algebraMap k Tr.k₁ a) h₁ hu (hg.trans (map_one _).symm)
    exact MonoidHom.isOfFinOrder (SecMap f J ι) (hgood h₁ g this)


/-- Steps 1–6 for an abelian scheme `J` over `A = k[X]_f`: infinitely many rational points `a`
of the chart such that the specialization `𝒥(U_Ω) → 𝒥_a(Ω)` has torsion kernel for **every**
algebraically closed `Ω ⊇ k`. -/
theorem good_points_of_trace [CharZero k] (hk : Algebra.EssFiniteType ℚ k) (hf : f ≠ 0)
    [IsCommMonObj J] [IsAbelianScheme J] (Tr : TraceData f J) (hgen : GenericKernelFinite Tr)
    (hdec : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (ι : Tr.k₁ →ₐ[k] Ω)
      (s : Sec f J Ω), ∃ (x : PtsAt Tr.B ι.toRingHom) (g : Sec f J Tr.k₁),
        s = Tr.τSec Ω ι.toRingHom ι.comp_algebraMap x * SecMap f J ι g) :
    ∃ N : Set k, N.Infinite ∧ ∀ a ∈ N, ∃ ha : f.eval a ≠ 0,
      ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω],
        ∀ s : Sec f J Ω, Sp f J Ω (algebraMap k Ω a) (isUnit_aeval_algebraMap f a ha) s = 1 →
          IsOfFinOrder s := by
  classical
  obtain ⟨Z, hZ⟩ := finite_kernel_points Tr hf hgen
  haveI : CharZero Tr.k₁ := charZero_of_injective_algebraMap (algebraMap k Tr.k₁).injective
  have hk₁ : Algebra.EssFiniteType ℚ Tr.k₁ := by
    haveI : Algebra.EssFiniteType k Tr.k₁ := inferInstance
    exact Algebra.EssFiniteType.comp ℚ k Tr.k₁
  obtain ⟨H₁, hH₁, hgood⟩ := neronGood_hilbertSet (J := J) Tr.k₁ hk₁ hf
  obtain ⟨H, hH, hHH₁⟩ := hilbertSet_restrict (k := k) (k₁ := Tr.k₁) H₁ hH₁
  have hinf : H.Infinite := IsHilbertSet.infinite (KLOS.isHilbertian_of_essFiniteType k hk) hH
  refine ⟨{a | a ∈ H ∧ a ∉ Z ∧ f.eval a ≠ 0}, ?_, ?_⟩
  · have hfin : ((Z : Set k) ∪ {a | f.eval a = 0}).Finite :=
      (Z.finite_toSet).union (Polynomial.finite_setOf_isRoot hf)
    refine (hinf.diff hfin).mono ?_
    rintro a ⟨haH, haZ⟩
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, Finset.mem_coe] at haZ ⊢
    exact ⟨haH, haZ.1, haZ.2⟩
  · rintro a ⟨haH, haZ, ha⟩
    refine ⟨ha, fun Ω _ _ _ s hs => ?_⟩
    refine torsion_at_point Tr hdec a ha (fun Ω _ _ _ θ hθ p hp h => hZ a haZ Ω θ hθ p hp h)
      ?_ Ω _ s hs
    intro h s
    exact hgood _ (hHH₁ ⟨a, haH, rfl⟩) h s

/-- **Restriction of sections** to a smaller basic open is injective and compatible with
specialization (leaf, `J` separated; `L ⊗ k[X]_f ↪ L ⊗ k[X]_{fg}` is a localization of a domain). -/
theorem torsion_of_restrict [CharZero k] (hf : f ≠ 0) (g : k[X]) (hg : g ≠ 0)
    [IsCommMonObj J] [IsAbelianScheme J] (a : k) (ha : f.eval a ≠ 0) (hga : g.eval a ≠ 0)
    (H : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
      (hu : IsUnit (Polynomial.aeval (algebraMap k Ω a) (f * g)))
      (s : Sec (f * g) (baseChangeOver (resMap (f := f) g) J) Ω),
      Sp (f * g) _ Ω (algebraMap k Ω a) hu s = 1 → IsOfFinOrder s)
    (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (hu : IsUnit (Polynomial.aeval (algebraMap k Ω a) f)) (s : Sec f J Ω)
    (hs : Sp f J Ω (algebraMap k Ω a) hu s = 1) : IsOfFinOrder s := by
  haveI : IsSeparated J.hom := inferInstance
  have hfg : (f * g).eval a ≠ 0 := by rw [Polynomial.eval_mul]; exact mul_ne_zero ha hga
  have h1 := Sp_resPts g J Ω (algebraMap k Ω a) (isUnit_aeval_algebraMap (f * g) a hfg) hu s hs
  obtain ⟨n, hn, hpow⟩ := (H Ω _ _ h1).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, resPts_injective g J Ω hf hg ?_⟩
  rw [map_pow, map_one]; exact hpow

theorem good_points [CharZero k] (hk : Algebra.EssFiniteType ℚ k) (hf : f ≠ 0) [IsCommMonObj J]
    [IsAbelianScheme J] :
    ∃ N : Set k, N.Infinite ∧ ∀ a ∈ N, ∃ ha : f.eval a ≠ 0,
      ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω],
        ∀ s : Sec f J Ω, Sp f J Ω (algebraMap k Ω a) (isUnit_aeval_algebraMap f a ha) s = 1 →
          IsOfFinOrder s := by
  obtain ⟨g, hg, Tr, hgen, hdec⟩ := lnt_for_ntd (J := J) hk hf
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  haveI : IsCommMonObj (baseChangeOver (resMap (f := f) g) J) := inferInstance
  haveI : IsAbelianScheme (baseChangeOver (resMap (f := f) g) J) :=
    isAbelianScheme_pullback _ J
  obtain ⟨N, hN, hgood⟩ := good_points_of_trace hk hfg Tr hgen hdec
  refine ⟨N \ {a | g.eval a = 0}, hN.diff (Polynomial.finite_setOf_isRoot hg), ?_⟩
  rintro a ⟨haN, hga⟩
  have hga : g.eval a ≠ 0 := hga
  obtain ⟨hfa, hJ⟩ := hgood a haN
  have ha : f.eval a ≠ 0 := fun h => hfa (by simp [h])
  refine ⟨ha, fun Ω _ _ _ s hs => ?_⟩
  exact torsion_of_restrict hf g hg a ha hga
    (fun Ω _ _ _ hu s hs => hJ Ω s hs) Ω _ s hs

section Pic

variable {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- Torsion of the Jacobian specialization kernel gives `SpecKerTorsionK`. -/
theorem specKerTorsionK_of_datum (h : Setting k U T j π) {f : k[X]}
    (c : Chart (j ≫ P1.toSpec k) f) (R : RelJacobian h c) (L : Type u) [Field L] [Algebra k L]
    (D : RelJacobianK h c R L) (a : k) (ha : f.eval a ≠ 0)
    (hJ : ∀ s : Sec f R.J L, Sp f R.J L (algebraMap k L a) (isUnit_aeval_algebraMap f a ha) s = 1 →
      IsOfFinOrder s) :
    SpecKerTorsionK (j ≫ P1.toSpec k) π (c.pt a ha) L := by
  intro x hx
  have hxP := D.mem_of_trivial a ha x hx
  set y : D.P0 := ⟨x, hxP⟩ with hy
  obtain ⟨n, hn, hpow⟩ := (hJ (D.Φ (Multiplicative.ofAdd y)) (D.vanishes a ha y hx)).exists_pow_eq_one
  have h1 : D.Φ (Multiplicative.ofAdd (n • y)) = 1 := by
    rw [ofAdd_nsmul, map_pow]; exact hpow
  obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (D.ker_torsion _ h1)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  have : m • (n • (y : (baseChangeK (j ≫ P1.toSpec k) π L).picardGroup)) = 0 := by
    rw [← AddSubgroup.coe_nsmul, ← AddSubgroup.coe_nsmul]
    exact_mod_cast hmx
  rw [mul_nsmul']; simpa [hy] using this

/-- **D6. Néron torsion descent (NTD).**  `k` finitely generated over `ℚ`, `K ⊇ k` an arbitrary
field extension, `π : T → U ⊊ ℙ¹_k` as in `Setting`: for infinitely many rational points `u ∈ U(k)`
the kernel of `Pic(T_K) → Pic(T_{u,K})` is torsion. -/
theorem neron_torsion_descent [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (K : Type u) [Field K] [Algebra k K] (h : Setting k U T j π) :
    {u : RatPt (j ≫ P1.toSpec k) | SpecKerTorsionK (j ≫ P1.toSpec k) π u K}.Infinite := by
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  obtain ⟨f, hf, c, R, ⟨M⟩⟩ := exists_relJacobian_model h
  obtain ⟨N, hN, hgood⟩ := good_points (J := R.J) hk hf
  haveI : Infinite N := hN.to_subtype
  have key : ∀ a : N, ∃ ha : f.eval a.1 ≠ 0,
      SpecKerTorsionK (j ≫ P1.toSpec k) π (c.pt a.1 ha) K := by
    rintro ⟨a, haN⟩
    obtain ⟨ha, hJ⟩ := hgood a haN
    refine ⟨ha, specKerTorsionK_of_algClosure h _ K ?_⟩
    obtain ⟨D⟩ := relJacobian_baseChange h c R M (AlgebraicClosure K)
    exact specKerTorsionK_of_datum h c R _ D a ha (hJ _)
  choose hne hker using key
  refine Set.infinite_of_injective_forall_mem (f := fun a : N => c.pt a.1 (hne a)) ?_ hker
  intro a a' e
  exact Subtype.ext (c.pt_injective e)

end Pic

end KLOS.Descent

end
