module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Hilbertian
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDTrace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GaloisAlgClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NormPoint
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FiniteKernel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDKernel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertNCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertFinEtaleSet
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FibreGroup

set_option maxSynthPendingDepth 3

/-!
# Descent cluster: D0 and the sorried nodes (see `blueprint/B-descent.md` §6–§7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec

universe u

namespace KLOS.Descent

section D0

variable {U T : Scheme.{u}} {k : Type u} [Field k]

/-- The structure morphism `Spec K ⟶ Spec k` of a field extension. -/
def specExt (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

/-- The base change `T_K = T ×_k Spec K` of a `k`-scheme `π ≫ p : T ⟶ Spec k`. -/
abbrev baseChangeK (p : U ⟶ Spec (.of k)) (π : T ⟶ U) (K : Type u) [Field K] [Algebra k K] :
    Scheme.{u} :=
  pullback (π ≫ p) (specExt k K)

/-- The fibre `T_{u,K} = T_u ×_k Spec K`. -/
abbrev fibreK (π : T ⟶ U) (u : Spec (.of k) ⟶ U) (K : Type u) [Field K] [Algebra k K] :
    Scheme.{u} :=
  pullback (fibreStructure π u) (specExt k K)

theorem fibreι_comp (p : U ⟶ Spec (.of k)) (π : T ⟶ U) (u : Spec (.of k) ⟶ U)
    (hu : u ≫ p = 𝟙 _) : fibreι π u ≫ π ≫ p = fibreStructure π u := by
  have h1 : pullback.fst π u ≫ π = pullback.snd π u ≫ u := pullback.condition
  show pullback.fst π u ≫ π ≫ p = pullback.snd π u
  rw [← Category.assoc, h1, Category.assoc, hu, Category.comp_id]

/-- The inclusion `T_{u,K} ⟶ T_K` (for a section `u` of `p`). -/
def fibreKι (p : U ⟶ Spec (.of k)) (π : T ⟶ U) (u : Spec (.of k) ⟶ U) (hu : u ≫ p = 𝟙 _)
    (K : Type u) [Field K] [Algebra k K] : fibreK π u K ⟶ baseChangeK p π K :=
  pullback.lift (pullback.fst _ _ ≫ fibreι π u) (pullback.snd _ _) (by
    rw [Category.assoc, fibreι_comp p π u hu]
    exact pullback.condition)

/-- **D0.** `SpecKerTorsionK K π u`: for the base change `T_K` and the fibre `T_{u,K}`, every
line-bundle class in `Pic(T_K)` whose pullback to `T_{u,K}` is trivial has finite additive order. For `K = k`
this is `SpecKerTorsion`. -/
def SpecKerTorsionK (p : U ⟶ Spec (.of k)) (π : T ⟶ U) (u : RatPt p) (K : Type u) [Field K]
    [Algebra k K] : Prop :=
  ∀ x : (baseChangeK p π K).picardGroup,
    pullbackPicardHom (fibreKι p π u.1 u.2 K) x = 0 → IsOfFinAddOrder x

end D0

/-! ### Algebraic helpers -/

variable {k : Type u} [Field k]

theorem isUnit_aeval_algebraMap {L : Type u} [Field L] [Algebra k L] (f : k[X]) (a : k)
    (h : f.eval a ≠ 0) : IsUnit (Polynomial.aeval (algebraMap k L a) f) := by
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  exact (isUnit_iff_ne_zero.mpr h).map (algebraMap k L)

/-! ### D1: the norm lemma -/

theorem ofSection_id_surjective {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    [GrpObj X] (x : PtsAt X (RingHom.id k)) :
    ∃ s : Sections X, PtsAt.ofSection X (RingHom.id k) s = x := by
  refine ⟨Over.homMk x.left (by simpa using Over.w x), ?_⟩
  apply Over.OverMorphism.ext
  have h1 := Over.w (CartesianMonoidalCategory.toUnit
    (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id k))) : Over (Spec (CommRingCat.of k))))
  simp only [PtsAt.ofSection, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, Over.homMk_left]
  have h2 : (CartesianMonoidalCategory.toUnit
    (Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id k))) : Over (Spec (CommRingCat.of k)))).left
      = 𝟙 _ := by simpa using h1
  rw [h2]; simp

/-- **D1** in the `PtsAt` form used by the assembly (derived from `norm_point_of_dominant`). -/
theorem norm_point_pts {k : Type u} [Field k] [CharZero k]
    {G H : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] (φ : G ⟶ H) [IsMonHom φ]
    (Ω : Type u) [Field Ω] (θ : k →+* Ω) (h : PtsAt H (RingHom.id k))
    (hΩ : ∃ g : PtsAt G θ, g ≫ φ = PtsAt.map H θ (RingHom.comp_id _) h) :
    ∃ n : ℕ, 0 < n ∧ ∃ g₁ : PtsAt G (RingHom.id k), g₁ ≫ φ = h ^ n := by
  letI : Algebra k Ω := θ.toAlgebra
  obtain ⟨g, hg⟩ := hΩ
  obtain ⟨s, rfl⟩ := ofSection_id_surjective H h
  have hmap : PtsAt.map H θ (RingHom.comp_id _) (PtsAt.ofSection H (RingHom.id k) s) =
      PtsAt.ofSection H (algebraMap k Ω) s := PtsAt.map_ofSection H θ _ s
  obtain ⟨n, hn, g₀, hg₀⟩ := norm_point_of_dominant G H φ Ω s g (hg.trans hmap)
  refine ⟨n, hn, PtsAt.ofSection G (RingHom.id k) g₀, ?_⟩
  rw [← map_pow, ← hg₀]
  simp only [PtsAt.ofSection, MonoidHom.coe_mk, OneHom.coe_mk, Category.assoc]

/-! ### D2: openness of the finite-kernel locus -/

variable {f : k[X]} {J : Over (Spec (CommRingCat.of (Localization.Away f)))} [GrpObj J]

/-! ### D5: Lang–Néron / Chow trace (LNT), in the form needed for NTD -/

/- `lnt_for_ntd` (D5) now lives in `NodesLnt.lean` (it needs `TraceBridgeMain`, which imports this file). -/

/-! ### D4: Néron's theorem over the finitely generated field `k₁`, Hilbert-set form -/

/-- **Bridge (base change of an abelian scheme to `k₁`).** The base change `J_{k₁}` of `J` along
`Spec k₁[X]_{f} ⟶ Spec k[X]_f` is an abelian scheme, and its sections are `J(k₁ ⊗ A)`
(`Sec f J k₁`), compatibly with vanishing of the specialization at `a ∈ k₁`. -/
theorem baseChange_abelian (k₁ : Type u) [Field k₁] [Algebra k k₁] (f : k[X])
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] [IsAbelianScheme J] :
    ∃ (J' : Over (Spec (CommRingCat.of (Localization.Away (f.map (algebraMap k k₁))))))
      (_ : GrpObj J') (_ : IsAbelianScheme J') (e : Sections J' ≃* Sec f J k₁),
      ∀ (a : k₁) (h : IsUnit (Polynomial.aeval a f))
        (h' : (f.map (algebraMap k k₁)).eval a ≠ 0) (s : Sections J'),
        VanishesAt J' (evalAway (f.map (algebraMap k k₁)) a h').toRingHom s ↔
          Sp f J k₁ a h (e s) = 1 :=
  baseChange_abelian_proof f k₁ J

/-! ### Bridge: the fibre `𝒥_a ×_k k₁` as a finite-type group scheme and `ρ_a = τ_a` -/

/-- **Bridge (Yoneda / base change of group schemes).** For a rational point `a ∈ k` of the chart
(`f(a) ≠ 0`) the fibre `𝒥_a ×_k k₁` is a commutative group scheme `H` of finite type over `k₁`
whose `L`-points are `𝒥(L over a)` (natural in the field `L ⊇ k₁`), and the natural
transformation `τ_{·,a} : B(L) → 𝒥_a(L)` is induced by a homomorphism `ρ : B ⟶ H` of group
schemes. -/
theorem fibre_group [IsCommMonObj J] (Tr : TraceData f J) (a : k) (ha : f.eval a ≠ 0) :
    ∃ (H : Over (Spec (CommRingCat.of Tr.k₁))) (_ : GrpObj H) (_ : IsCommMonObj H)
      (_ : LocallyOfFiniteType H.hom) (_ : QuasiCompact H.hom)
      (ρ : Tr.B ⟶ H) (_ : IsMonHom ρ)
      (e : ∀ (L : Type u) [Field L] [Algebra k L] (θ : Tr.k₁ →+* L)
        (_ : θ.comp (algebraMap k Tr.k₁) = algebraMap k L) (p : L) (_ : p = algebraMap k L a)
        (h : IsUnit (Polynomial.aeval p f)), PtsAt H θ ≃* PtsAt J (evalAwayR f p h).toRingHom),
      (∀ (L : Type u) [Field L] [Algebra k L] (θ : Tr.k₁ →+* L)
        (hθ : θ.comp (algebraMap k Tr.k₁) = algebraMap k L) (p : L) (hp : p = algebraMap k L a)
        (h : IsUnit (Polynomial.aeval p f)) (x : PtsAt Tr.B θ),
        e L θ hθ p hp h (x ≫ ρ) =
          Tr.τ θ (evalAwayR f p h).toRingHom (Tr.compat_pt L θ hθ p h) x) ∧
      (∀ (L L' : Type u) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (ι : L →ₐ[k] L')
        (θ : Tr.k₁ →+* L) (θ' : Tr.k₁ →+* L') (hθι : ι.toRingHom.comp θ = θ')
        (hθ : θ.comp (algebraMap k Tr.k₁) = algebraMap k L)
        (hθ' : θ'.comp (algebraMap k Tr.k₁) = algebraMap k L') (p : L) (hp : p = algebraMap k L a)
        (hp' : ι p = algebraMap k L' a) (h : IsUnit (Polynomial.aeval p f))
        (h' : IsUnit (Polynomial.aeval (ι p) f)) (y : PtsAt H θ),
        e L' θ' hθ' (ι p) hp' h' (PtsAt.map H ι.toRingHom hθι y) =
          FibMap f J ι p h h' (e L θ hθ p hp h y)) :=
  fibre_group_proof Tr a ha

/-! ### Jacobian bookkeeping over an extension field -/

section JacobianK

variable {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- The relative Jacobian data of `RelJacobian` base changed to a field `L ⊇ k`: the degree-zero
classes `P0 ≤ Pic(T_L)` and `Φ : P0 → 𝒥(L ⊗ A)` with the same three properties. -/
structure RelJacobianK (h : Setting k U T j π) {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f)
    (R : RelJacobian h c) (L : Type u) [Field L] [Algebra k L] where
  P0 : AddSubgroup (baseChangeK (j ≫ P1.toSpec k) π L).picardGroup
  mem_of_trivial : ∀ (a : k) (ha : f.eval a ≠ 0) (x : (baseChangeK (j ≫ P1.toSpec k) π L).picardGroup),
    pullbackPicardHom (fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2 L) x = 0 → x ∈ P0
  Φ : Multiplicative P0 →* Sec f R.J L
  vanishes : ∀ (a : k) (ha : f.eval a ≠ 0) (x : P0),
    pullbackPicardHom (fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2 L) (x : _) = 0 →
      Sp f R.J L (algebraMap k L a) (isUnit_aeval_algebraMap f a ha)
        (Φ (Multiplicative.ofAdd x)) = 1
  ker_torsion : ∀ x : P0, Φ (Multiplicative.ofAdd x) = 1 → IsOfFinAddOrder (x : _)

/-- The kernel of `Pic(T_K) → Pic(T_{K̄})` is torsion (a class dying over `K̄` dies over a finite
subextension, `GaloisKernel`/`GaloisFiniteTriv`, and is killed by its degree), so torsion of the
specialization kernel descends from the algebraic closure. -/
theorem specKerTorsionK_of_algClosure (h : Setting k U T j π) (u : RatPt (j ≫ P1.toSpec k))
    (K : Type u) [Field K] [Algebra k K]
    (hK : SpecKerTorsionK (j ≫ P1.toSpec k) π u (AlgebraicClosure K)) :
    SpecKerTorsionK (j ≫ P1.toSpec k) π u K := by
  intro x hx
  haveI := h.isOpenImmersion
  haveI := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsSeparated (π ≫ j ≫ P1.toSpec k) := by
    haveI : IsSeparated (P1.toSpec k) := inferInstance
    infer_instance
  haveI := h.compactSpace_T
  obtain ⟨hh, hf, hs, htor⟩ := exists_towerMap_torsion (k := k) (K := K) (K' := AlgebraicClosure K)
    (π ≫ j ≫ P1.toSpec k)
  -- the comparison of the fibres
  have hcond : pullback.fst (fibreStructure π u.1) (specExt k (AlgebraicClosure K)) ≫
      fibreStructure π u.1 =
      (pullback.snd (fibreStructure π u.1) (specExt k (AlgebraicClosure K)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ≫ specExt k K := by
    rw [Category.assoc, show Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
      specExt k K = specExt k (AlgebraicClosure K) from spec_map_tower k K (AlgebraicClosure K)]
    exact pullback.condition
  let hF : fibreK π u.1 (AlgebraicClosure K) ⟶ fibreK π u.1 K :=
    pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) hcond
  have hcomm : fibreKι (j ≫ P1.toSpec k) π u.1 u.2 (AlgebraicClosure K) ≫ hh =
      hF ≫ fibreKι (j ≫ P1.toSpec k) π u.1 u.2 K := by
    have hF1 : hF ≫ pullback.fst (fibreStructure π u.1) (specExt k K) =
        pullback.fst (fibreStructure π u.1) (specExt k (AlgebraicClosure K)) :=
      pullback.lift_fst _ _ _
    have hF2 : hF ≫ pullback.snd (fibreStructure π u.1) (specExt k K) =
        pullback.snd (fibreStructure π u.1) (specExt k (AlgebraicClosure K)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) :=
      pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · unfold fibreKι
      erw [Category.assoc, hf, pullback.lift_fst, Category.assoc, pullback.lift_fst]
      exact ((congrArg (fun m => m ≫ fibreι π u.1) hF1).symm).trans (Category.assoc _ _ _)
    · unfold fibreKι
      erw [Category.assoc, hs]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (fun m => m ≫ Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
          (pullback.lift_snd _ _ _))).trans
        (((Category.assoc _ _ _).trans (congrArg (fun m => hF ≫ m) (pullback.lift_snd _ _ _))).trans
          hF2).symm.symm.symm
  have hx' : Stacks.SheafOfModules.pullbackPicardHom
      (fibreKι (j ≫ P1.toSpec k) π u.1 u.2 (AlgebraicClosure K))
      (Stacks.SheafOfModules.pullbackPicardHom hh x) = 0 := by
    have e1 := Stacks.SheafOfModules.pullbackPicardHom_comp_apply
      (fibreKι (j ≫ P1.toSpec k) π u.1 u.2 (AlgebraicClosure K)) hh x
    have e2 := Stacks.SheafOfModules.pullbackPicardHom_comp_apply hF
      (fibreKι (j ≫ P1.toSpec k) π u.1 u.2 K) x
    exact e1.symm.trans ((congrArg (fun f => Stacks.SheafOfModules.pullbackPicardHom f x) hcomm).trans
      (e2.trans ((congrArg (Stacks.SheafOfModules.pullbackPicardHom hF) hx).trans (map_zero _))))
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hK _ hx')
  have hfin := htor (n • x) ((map_nsmul (Stacks.SheafOfModules.pullbackPicardHom hh) n x).trans hnx)
  obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * n, Nat.mul_pos hm hn, by rw [mul_smul]; exact hmx⟩

end JacobianK

end KLOS.Descent

end
