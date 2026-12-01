module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm2a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmEV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmGen

set_option maxSynthPendingDepth 3

/-!
# The core assembly (node `HT-3`)

For `N0` ample on a proper `L`-scheme `Y`, `a ≫ 0`, a spanning family `σ` of `Γ(N0^a)` and an
isomorphism `θ : g^*(N0^a) ≅ N0^{e a}`, the sections `θ(g^* σ_j)` are homogeneous polynomials
`P_j(σ)` of degree `e` (piece (b)), the ideal `J` of relations of `σ` is homogeneous, vanishes on
all coordinate vectors, `X_i^m ∈ (P) + J`, and `P` computes the coordinates of `g z` from those of
`z` at rational points.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Stacks.Ample

namespace KLOS.MordellWeil.Height.Asm

universe u v

open KLOS.MordellWeil.Height.EmbedMult

variable {L : Type u} [Field L]

theorem app_comp_apply {Y : Scheme.{u}} {M N P : Y.Modules} (A : M ⟶ N) (B : N ⟶ P) (x : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app (A ≫ B) ⊤ x = Scheme.Modules.Hom.app B ⊤ (Scheme.Modules.Hom.app A ⊤ x) :=
  rfl

/-- Coordinates are compatible with pulling back along `g` and transporting along `θ`. -/
theorem coordAt_transport {Y : Scheme.{u}} (g : Y ⟶ Y) (z : SpecL L ⟶ Y) (M N : Y.Modules)
    (θ : (Scheme.Modules.pullback g).obj M ≅ N)
    (ψ : (Scheme.Modules.pullback (z ≫ g)).obj M ≅ unitModule (SpecL L)) (s : Γ(M, ⊤)) :
    coordAt z N ((Scheme.Modules.pullback z).mapIso θ.symm ≪≫
        (Scheme.Modules.pullbackComp z g).app M ≪≫ ψ)
      (Scheme.Modules.Hom.app θ.hom ⊤ (pullbackGlobalSections g M s)) = coordAt (z ≫ g) M ψ s := by
  unfold coordAt
  have h1 := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp z g M s
  have h2 := Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality_app z θ.hom
  have e1 : ∀ t : Γ((Scheme.Modules.pullback g).obj M, ⊤), pullbackGlobalSections z N (Scheme.Modules.Hom.app θ.hom ⊤ t) =
      Scheme.Modules.Hom.app ((Scheme.Modules.pullback z).map θ.hom) ⊤
        (pullbackGlobalSections z _ t) := fun t =>
    (ConcreteCategory.congr_hom h2 t).symm
  rw [e1]
  have hφ : ((Scheme.Modules.pullback z).mapIso θ.symm ≪≫ (Scheme.Modules.pullbackComp z g).app M ≪≫ ψ).hom
      = (Scheme.Modules.pullback z).map θ.inv ≫ ((Scheme.Modules.pullbackComp z g).hom.app M ≫ ψ.hom) := by
    simp
  rw [hφ, app_comp_apply, app_comp_apply, ← app_comp_apply (Scheme.Modules.pullback z |>.map θ.hom)
    ((Scheme.Modules.pullback z).map θ.inv)]
  rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun t => (ιG L).symm (Scheme.Modules.Hom.app ψ.hom ⊤ t)) h1

theorem pow_mem_piece {X : Scheme.{u}} (ℒ : X.Modules) [IsInvertibleModule X ℒ] {x : GR ℒ} {a : ℕ}
    (hx : x ∈ piece ℒ a) (m : ℕ) : x ^ m ∈ piece ℒ (m * a) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_mul]
    exact SetLike.GradedOne.one_mem
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact piece_mul_mem ℒ _ _ _ _ ih hx

/-- **Core assembly.**  See the module docstring. -/
theorem core {Y : Scheme.{u}} (f : Y ⟶ Spec (.of L)) [IsProper f] (N0 : Y.Modules)
    [IsInvertibleModule Y N0] (hN0 : IsAmple Y N0) (g : Y ⟶ Y) (e : ℕ) (he : 1 ≤ e) :
    ∃ N : ℕ, ∀ a : ℕ, N ≤ a → ∀ {ι : Type v} [Fintype ι]
      (σ : ι → Stacks.Bertini.globalSections L f (tensorPowModule Y N0 (a : ℤ))),
      Submodule.span L (Set.range σ) = ⊤ →
      ∀ θ : (Scheme.Modules.pullback g).obj (tensorPowModule Y N0 (a : ℤ)) ≅
          tensorPowModule Y N0 ((e * a : ℕ) : ℤ),
      ∃ (J : Ideal (MvPolynomial ι L)) (P : ι → MvPolynomial ι L),
        (∀ p ∈ J, ∀ n, MvPolynomial.homogeneousComponent n p ∈ J) ∧
        (∀ j, (P j).IsHomogeneous e) ∧
        (∃ m : ℕ, ∀ i, (MvPolynomial.X i : MvPolynomial ι L) ^ m ∈
          Ideal.span (Set.range P) ⊔ J) ∧
        (∀ z : SpecL L ⟶ Y, z ≫ f = 𝟙 _ →
          ∀ v ∈ CoordSet z (tensorPowModule Y N0 (a : ℤ))
            (fun i => (σ i : Γ(tensorPowModule Y N0 (a : ℤ), ⊤))),
            ∀ p ∈ J, MvPolynomial.eval v p = 0) ∧
        (∀ z : SpecL L ⟶ Y, z ≫ f = 𝟙 _ →
          ∀ v ∈ CoordSet z (tensorPowModule Y N0 (a : ℤ))
            (fun i => (σ i : Γ(tensorPowModule Y N0 (a : ℤ), ⊤))),
          ∀ w ∈ CoordSet (z ≫ g) (tensorPowModule Y N0 (a : ℤ))
            (fun i => (σ i : Γ(tensorPowModule Y N0 (a : ℤ), ⊤))),
            ∃ c : L, c ≠ 0 ∧ c • w = fun j => MvPolynomial.eval v (P j)) := by
  obtain ⟨N₁, hN₁⟩ := exists_polynomial_form_k N0 f hN0
  obtain ⟨N₂, hN₂⟩ := exists_basepointfree N0 hN0
  refine ⟨max N₁ (max N₂ 1), fun a ha ι _ σ hσ θ => ?_⟩
  have ha1 : N₁ ≤ a := le_trans (le_max_left _ _) ha
  have ha2 : N₂ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have ha3 : 1 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  set σ' : ι → Γ(tensorPowModule Y N0 (a : ℤ), ⊤) := fun i => (σ i : Γ(tensorPowModule Y N0 (a : ℤ), ⊤))
    with hσ'
  have hgen : Stacks.ProjectiveFromSections.GeneratesStalks σ' :=
    generatesStalks_of_span_basepointfree f _ (hN₂ a ha2) σ hσ
  set F : ι → Γ(tensorPowModule Y N0 ((e * a : ℕ) : ℤ), ⊤) := fun j =>
    Scheme.Modules.Hom.app θ.hom ⊤ (pullbackGlobalSections g _ (σ' j)) with hF
  have hFgen : Stacks.ProjectiveFromSections.GeneratesStalks F :=
    generatesStalks_pullback_iso g θ σ' hgen
  choose P hPh hPe using fun j => hN₁ a ha1 σ hσ e he (F j)
  set α := alphaHom N0 (Stacks.Bertini.baseRingHom L f) with hα
  set x : ι → GR N0 := fun i => DirectSum.of (fun n : ℕ => Sec N0 n) a (Phi N0 a (σ' i)) with hx
  have hxp : ∀ i, x i ∈ piece N0 a := fun i => of_mem_piece N0 a _
  set ev : MvPolynomial ι L →+* GR N0 := MvPolynomial.eval₂Hom α x with hev
  have hev' : ∀ p, ev p = MvPolynomial.eval₂ α x p := fun p => rfl
  refine ⟨RingHom.ker ev, P, ?_, hPh, ?_, ?_, ?_⟩
  · intro p hp n
    rw [RingHom.mem_ker, hev'] at hp ⊢
    exact eval₂_homogeneousComponent_eq_zero N0 _ a ha3 x hxp p hp n
  · obtain ⟨n₀, hn₀⟩ := exists_piece_le_sum_generating f N0 hN0 (e * a) F hFgen
    set n₁ := max 1 n₀ with hn₁
    have hn₁1 : 1 ≤ n₁ := le_max_left _ _
    have hn₁a : n₀ ≤ n₁ * a := le_trans (le_max_right _ _) (Nat.le_mul_of_pos_right n₁ ha3)
    refine ⟨n₁ + e, fun i => ?_⟩
    have hy : x i ^ (n₁ + e) ∈ piece N0 (n₁ * a + e * a) := by
      have := pow_mem_piece N0 (hxp i) (n₁ + e)
      rwa [Nat.add_mul] at this
    obtain ⟨v, hv, hyv⟩ := hn₀ (n₁ * a) hn₁a _ hy
    have hQ : ∀ j, ∃ Q : MvPolynomial ι L, ev Q = v j := by
      intro j
      obtain ⟨u, hu⟩ := hv j
      obtain ⟨t, rfl⟩ := Phi_surjective N0 (n₁ * a) u
      obtain ⟨Q, -, hQe⟩ := hN₁ a ha1 σ hσ n₁ hn₁1 t
      exact ⟨Q, by rw [hev']; exact hQe.symm.trans hu⟩
    choose Q hQ using hQ
    have hmem : (MvPolynomial.X i : MvPolynomial ι L) ^ (n₁ + e) - ∑ j, Q j * P j ∈
        RingHom.ker ev := by
      rw [RingHom.mem_ker, map_sub, map_pow, map_sum]
      have e1 : ev (MvPolynomial.X i) = x i := MvPolynomial.eval₂Hom_X' α x i
      have e2 : ∀ j, ev (Q j * P j) = v j * DirectSum.of (fun n : ℕ => Sec N0 n) (e * a)
          (Phi N0 (e * a) (F j)) := fun j => by
        rw [map_mul, hQ j, hev', ← hPe j]
      rw [e1, hyv]
      simp only [e2]
      exact sub_self _
    have h2 : ∑ j, Q j * P j ∈ Ideal.span (Set.range P) :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have h3 : (MvPolynomial.X i : MvPolynomial ι L) ^ (n₁ + e) = ∑ j, Q j * P j +
        ((MvPolynomial.X i : MvPolynomial ι L) ^ (n₁ + e) - ∑ j, Q j * P j) := by ring
    rw [h3]
    exact Submodule.add_mem_sup h2 hmem
  · intro z hz v hv p hp
    obtain ⟨φ₁, rfl⟩ := hv
    have hp' : MvPolynomial.eval₂ α x p = 0 := hp
    have key : ∀ d, MvPolynomial.eval (fun i => coordAt z _ φ₁ (σ' i))
        (MvPolynomial.homogeneousComponent d p) = 0 := by
      intro d
      have hd : MvPolynomial.eval₂ α x (MvPolynomial.homogeneousComponent d p) = 0 :=
        eval₂_homogeneousComponent_eq_zero N0 _ a ha3 x hxp p hp' d
      obtain ⟨φ₂⟩ := nonempty_iso_unit_pullback z (tensorPowModule Y N0 ((d * a : ℕ) : ℤ))
      obtain ⟨c, hc, h⟩ := exists_eval_coord f N0 a d z hz φ₁ φ₂
      have hPhi0 : Phi N0 (d * a) 0 = 0 := map_zero (PhiAdd N0 (d * a))
      have h1 := h σ' (MvPolynomial.homogeneousComponent d p)
        (MvPolynomial.homogeneousComponent_isHomogeneous d p) 0 (by
          rw [hPhi0, map_zero]; exact hd.symm)
      have h0 : coordAt z _ φ₂ 0 = 0 := by simp [coordAt]; exact map_zero (ιG L).symm
      rw [h0, mul_zero] at h1
      exact h1.symm
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    simp only [map_sum, key, Finset.sum_const_zero]
  · intro z hz v hv w hw
    obtain ⟨φ₁, rfl⟩ := hv
    obtain ⟨ψ, rfl⟩ := hw
    let φ₂ := (Scheme.Modules.pullback z).mapIso θ.symm ≪≫
      (Scheme.Modules.pullbackComp z g).app (tensorPowModule Y N0 (a : ℤ)) ≪≫ ψ
    obtain ⟨c, hc, h⟩ := exists_eval_coord f N0 a e z hz φ₁ φ₂
    refine ⟨c, hc, funext fun j => ?_⟩
    have h1 := h σ' (P j) (hPh j) (F j) (hPe j)
    have h2 := coordAt_transport g z (tensorPowModule Y N0 (a : ℤ))
      (tensorPowModule Y N0 ((e * a : ℕ) : ℤ)) θ ψ (σ' j)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← h2]
    exact h1

end KLOS.MordellWeil.Height.Asm

end
