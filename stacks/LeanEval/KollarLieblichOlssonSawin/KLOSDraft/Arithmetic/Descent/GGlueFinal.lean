module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueCFinal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueAbstract
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueSat
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueG0
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueN1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueG1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueG1b
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GGeomIntegral

set_option maxSynthPendingDepth 3

/-!
# Glue, final assembly over a general base: `exists_shiodaTate_data` and `glue_hfg`

Generalised-base version of `GlueFinal.lean`: the chart ring `Ab` is any regular finite-type
`k`-domain and the base curve `Cb` is any `GSetting` base curve (geometrically integral over `k`).

**Redesign w.r.t. the `k[X]_f` version.** `RelJacobianK.ker_torsion` is false for a general base curve
(`ker Φ` is `π^*Pic(U_K)` up to torsion, not torsion).  The Shioda–Tate map is therefore taken to
`Q' = Q / sat(Ψ(π^*Pic U_K))` (`GlueSat.lean`): it kills `π^*Pic(U_K)`, which `Φ` kills
(`D.pullback_mem`), and a class with `Ψ' x = 0` is, after a uniform multiple, `π^*u` plus a class of
`Pic^τ(T_K)` (so lies in the trace by G3).

`[GeometricallyIntegral cb]` is needed so that the base curve stays integral after base change to `K`
(`GSetting.baseChange`); it holds for `k` algebraically closed and `Cb` integral, and is trivially
satisfied for `K = k`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron Stacks.SheafOfModules
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT)

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G
open KLOS.Descent.Glue

universe u

namespace KLOS.Descent.G.Glue

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {h : GSetting k Cb U T cb j π} {K : Type u} [Field K] [Algebra k K]
  {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {c : Chart (j ≫ cb) Ab}
  {J : Over (Spec (CommRingCat.of Ab))} [GrpObj J]

/-- A regular projective surface carries an ample invertible sheaf. -/
theorem exists_ample_invertible [IsAlgClosed K] [CharZero K] (M : KModel h K) :
    ∃ (H : M.S.Modules) (_ : SheafOfModules.IsInvertible M.S.presheaf M.S.ringCatSheaf.2 H),
      Scheme.Modules.IsAmple M.S H := exists_ample_invertible' M

/-- **G123.** The Shioda–Tate data for `𝒥̄ = Jbar K J`: a finitely generated group `Q`, a
homomorphism `ψ : 𝒥̄(Ū) → Q` and `n > 0` with `ψ y = 1 ⇒ y^n ∈ τB(K)`.  Assembled from G0–G3:
`ψ := Ψ' ∘ Φ⁻¹` with `Ψ' = Ψ mod sat(Ψ(π^*Pic U_K))` (`Φ` onto by G1, `ker Φ` is `π^*Pic(U_K)` up to
torsion so killed by `Ψ'`), and `n := m · e · n₀` (G2, G3, saturation exponent). -/
theorem exists_shiodaTate_data [IsAlgClosed K] [CharZero K] [CharZero k] [GeometricallyIntegral cb]
    [IsDomain (K ⊗[k] Ab)] [Algebra.Smooth K (K ⊗[k] Ab)]
    [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of K))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun K (K ⊗[k] Ab)).obj B ⟶ Jbar (k := k) K J)
    (hτ : @IsMaxConstantPair' _ _ _ _ _ (Jbar (k := k) K J) (Jbar.grp (k := k) K J) B _ τ)
    (σ : U ⟶ T) (hσ : σ ≫ π = 𝟙 U) (D : RelJacobianK h c J K) (hD : D.Realizes)
    (hP : D.PoincareCompat σ hσ) :
    ∃ (Q : Type (u + 1)) (_ : CommGroup Q) (_ : Group.FG Q)
      (ψ : @MonoidHom (Sections (Jbar (k := k) K J)) Q _ _) (n : ℕ), 0 < n ∧
      ∀ y : Sections (Jbar (k := k) K J), ψ y = 1 →
        ∃ a : constPts B K,
          PtsAt.ofSection _ (baseChangeHom (k := K) (A := K ⊗[k] Ab) K) y ^ n =
            traceAt B _ τ a := by
  obtain ⟨M, hM⟩ := exists_kModel_overK' K h
  obtain ⟨H, _, hH⟩ := exists_ample_invertible M
  haveI : IsNoetherian M.S :=
    Lnt.Vertical.isNoetherian_of_regular_projective M.projective M.isRegular
  obtain ⟨Q, _, hQ, hQt, Ψ, e, he, hΨ1, hΨ2, hPD⟩ := exists_numMap_of_realizes M D hD
  haveI : IsAbelianScheme (Jbar (k := k) K J) := isAbelianScheme_pullback _ J
  haveI : IsCommMonObj (Jbar (k := k) K J) := pullback_isCommMonObj _ J
  obtain ⟨m, hm, hG3⟩ := picTau_mem_trace_of_realizes M hM H hH D hD B τ hτ
  have hΦ := relJacobianK_surjective_of_section (K := K) (c := c) (J := J) σ hσ D hP
  -- the saturation of `Ψ(π^* Pic U_K)`
  let N : AddSubgroup (baseChangeK (j ≫ cb) π K).picardGroup :=
    (pullbackPicardHom (baseChangeπ (j ≫ cb) π K)).range
  let S : AddSubgroup Q := N.map Ψ
  obtain ⟨n₀, hn₀, hsat⟩ := exists_uniform_sat S
  let Q' := Q ⧸ satSubgroup S
  haveI : NoZeroSMulDivisors ℤ Q' := noZeroSMulDivisors_quot_sat S
  haveI : AddGroup.FG Q' := inferInstance
  let Ψ' : (baseChangeK (j ≫ cb) π K).picardGroup →+ Q' :=
    (QuotientAddGroup.mk' (satSubgroup S)).comp Ψ
  have hN : ∀ z ∈ N, Ψ' z = 0 := by
    intro z hz
    show QuotientAddGroup.mk (Ψ z) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact le_satSubgroup S ⟨z, hz, rfl⟩
  have hker0 : ∀ x : D.P0, D.Φ (Multiplicative.ofAdd x) = 1 → Ψ' (x : _) = 0 := by
    intro x hx
    obtain ⟨M0, hM0, y, hy⟩ := D.ker_pullback x hx
    have h1 : M0 • Ψ' (x : _) = 0 := by
      rw [← map_nsmul, ← hy]
      exact hN _ ⟨y, rfl⟩
    have h2 : (M0 : ℤ) • Ψ' (x : _) = 0 := by rwa [natCast_zsmul]
    rcases smul_eq_zero.1 h2 with h0 | h0
    · exact absurd (by exact_mod_cast h0) hM0.ne'
    · exact h0
  let ψ0 : Multiplicative D.P0 →* Multiplicative Q' :=
    AddMonoidHom.toMultiplicative (Ψ'.comp D.P0.subtype)
  have hker : MonoidHom.ker D.Φ ≤ MonoidHom.ker ψ0 := by
    intro x hx
    have := hker0 (Multiplicative.toAdd x) (by simpa using hx)
    show Ψ' ((Multiplicative.toAdd x : D.P0) : _) = 0
    exact this
  let ψ : Sec (k := k) Ab J K →* Multiplicative Q' :=
    (QuotientGroup.lift (MonoidHom.ker D.Φ) ψ0 hker).comp
      (QuotientGroup.quotientKerEquivOfSurjective D.Φ hΦ).symm.toMonoidHom
  have hψ : ∀ x, ψ (D.Φ x) = ψ0 x := by
    intro x
    have : (QuotientGroup.quotientKerEquivOfSurjective D.Φ hΦ).symm (D.Φ x) =
        QuotientGroup.mk x :=
      (QuotientGroup.quotientKerEquivOfSurjective D.Φ hΦ).symm_apply_eq.2 rfl
    simp [ψ, this]
  refine ⟨Multiplicative Q', inferInstance, inferInstance,
    ψ.comp (secEquiv Ab K J).toMonoidHom, m * e * n₀,
    Nat.mul_pos (Nat.mul_pos hm he) hn₀, ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := hΦ (secEquiv Ab K J y)
  have hΨx : Ψ' ((Multiplicative.toAdd x : D.P0) : _) = 0 := by
    have : ψ (D.Φ x) = 1 := by rw [hx]; exact hy
    rw [hψ] at this
    exact this
  -- `Ψ x ∈ sat(Ψ(π^*Pic U_K))`, so `n₀ • Ψ x = Ψ (π^* u)`
  have hsatx : Ψ ((Multiplicative.toAdd x : D.P0) : _) ∈ satSubgroup S := by
    have := hΨx
    change QuotientAddGroup.mk (Ψ _) = 0 at this
    exact (QuotientAddGroup.eq_zero_iff _).1 this
  obtain ⟨z0, ⟨u, rfl⟩, hz0⟩ := hsat _ hsatx
  obtain ⟨hu, hΦu⟩ := D.pullback_mem u
  set x' : D.P0 := Multiplicative.toAdd x with hx'
  set z₀ : D.P0 := ⟨pullbackPicardHom (baseChangeπ (j ≫ cb) π K) u, hu⟩ with hz₀
  have hzero : Ψ (n₀ • ((x' : D.P0) : (baseChangeK (j ≫ cb) π K).picardGroup) -
      ((z₀ : D.P0) : (baseChangeK (j ≫ cb) π K).picardGroup)) = 0 := by
    rw [map_sub, map_nsmul]
    show n₀ • Ψ ((x' : D.P0) : (baseChangeK (j ≫ cb) π K).picardGroup) -
      Ψ (pullbackPicardHom (baseChangeπ (j ≫ cb) π K) u) = 0
    rw [hz0, sub_self]
  have hmem : e • (n₀ • ((x' : D.P0) : (baseChangeK (j ≫ cb) π K).picardGroup) -
      ((z₀ : D.P0) : (baseChangeK (j ≫ cb) π K).picardGroup)) ∈ PicTau M := hΨ2 _ hzero
  obtain ⟨hmx, a, ha⟩ := hG3 _ hmem
  refine ⟨a, ?_⟩
  rw [← ha]
  have hpow : D.Φ (Multiplicative.ofAdd (⟨m • (e • (n₀ • ((x' : D.P0) : (baseChangeK (j ≫ cb) π K).picardGroup) - ((z₀ : D.P0) : (baseChangeK (j ≫ cb) π K).picardGroup))), hmx⟩ : D.P0)) =
      (secEquiv Ab K J y) ^ (m * e * n₀) := by
    have : (⟨m • (e • (n₀ • ((x' : D.P0) : (baseChangeK (j ≫ cb) π K).picardGroup) - ((z₀ : D.P0) : (baseChangeK (j ≫ cb) π K).picardGroup))), hmx⟩ : D.P0) =
        (m * e * n₀) • x' - (m * e) • z₀ := by
      apply Subtype.ext
      simp only [AddSubgroup.coe_sub, AddSubgroup.coe_nsmul]
      rw [smul_sub, smul_sub, mul_smul, mul_smul, mul_smul]
    rw [this, ofAdd_sub, _root_.map_div, ofAdd_nsmul, ofAdd_nsmul, map_pow, map_pow, hΦu, one_pow,
      div_one, ← hx]
    simp [hx', pow_mul]
  have e1 : (sectionsPullback (inclA (k := k) Ab K) J).symm
      ((secEquiv Ab K J y) ^ (m * e * n₀)) = y ^ (m * e * n₀) := by
    rw [map_pow]
    exact congrArg (· ^ (m * e * n₀)) ((secEquiv Ab K J).symm_apply_apply y)
  rw [hpow, e1]
  exact (map_pow (PtsAt.ofSection (Jbar (k := k) K J) (baseChangeHom (k := K)
    (A := K ⊗[k] Ab) K)) y (m * e * n₀)).symm

/-- **`glue_hfg`.** `hfg` of `traceData_of_maxConstantPair` for the abelian scheme `J` over `Ab`. -/
theorem glue_hfg [IsAlgClosed K] [CharZero K] [CharZero k] [GeometricallyIntegral cb]
    [IsDomain (K ⊗[k] Ab)] [Algebra.Smooth K (K ⊗[k] Ab)]
    [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of K))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun K (K ⊗[k] Ab)).obj B ⟶ Jbar (k := k) K J)
    (hτ : @IsMaxConstantPair' _ _ _ _ _ (Jbar (k := k) K J) (Jbar.grp (k := k) K J) B _ τ)
    (σ : U ⟶ T) (hσ : σ ≫ π = 𝟙 U) (D : RelJacobianK h c J K) (hD : D.Realizes)
    (hP : D.PoincareCompat σ hσ) :
    ∃ G : Finset (Sections (Jbar (k := k) K J)), ∀ s : Sections (Jbar (k := k) K J),
      ∃ a : constPts B K, ∃ g ∈ Subgroup.closure (G : Set _),
        PtsAt.ofSection _ (baseChangeHom (k := K) (A := K ⊗[k] Ab) K) s =
          traceAt B _ τ a *
            PtsAt.ofSection _ (baseChangeHom (k := K) (A := K ⊗[k] Ab) K) g := by
  haveI : IsAbelianScheme (Jbar (k := k) K J) := isAbelianScheme_pullback _ J
  haveI : IsCommMonObj (Jbar (k := k) K J) := pullback_isCommMonObj _ J
  obtain ⟨Q, _, _, ψ, n, hn, hker⟩ := exists_shiodaTate_data B τ hτ σ hσ D hD hP
  exact hfg_of_shiodaTate (Jbar (k := k) K J) B τ hτ ψ n hn hker (torsion_sections_finite J n hn)

/-- `glue_hfg` for `k` algebraically closed: the geometric integrality of `cb` is automatic. -/
theorem glue_hfg_of_isAlgClosed [IsAlgClosed k] [IsAlgClosed K] [CharZero K] [CharZero k]
    [IsDomain (K ⊗[k] Ab)] [Algebra.Smooth K (K ⊗[k] Ab)]
    [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of K))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun K (K ⊗[k] Ab)).obj B ⟶ Jbar (k := k) K J)
    (hτ : @IsMaxConstantPair' _ _ _ _ _ (Jbar (k := k) K J) (Jbar.grp (k := k) K J) B _ τ)
    (σ : U ⟶ T) (hσ : σ ≫ π = 𝟙 U) (D : RelJacobianK h c J K) (hD : D.Realizes)
    (hP : D.PoincareCompat σ hσ) :
    ∃ G : Finset (Sections (Jbar (k := k) K J)), ∀ s : Sections (Jbar (k := k) K J),
      ∃ a : constPts B K, ∃ g ∈ Subgroup.closure (G : Set _),
        PtsAt.ofSection _ (baseChangeHom (k := K) (A := K ⊗[k] Ab) K) s =
          traceAt B _ τ a *
            PtsAt.ofSection _ (baseChangeHom (k := K) (A := K ⊗[k] Ab) K) g := by
  haveI := h.geometricallyIntegral_of_isAlgClosed
  exact glue_hfg B τ hτ σ hσ D hD hP

end KLOS.Descent.G.Glue

end
