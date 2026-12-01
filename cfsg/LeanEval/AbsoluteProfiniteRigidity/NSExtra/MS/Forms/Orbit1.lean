module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit1.Core

/-!
# Orbit count O1: totally isotropic subspaces (Witt)

`BLUEPRINT-MSForms.md` §3.  Nonzero totally isotropic subspaces lie in few orbits of the isometry
group: one per dimension for alternating/hermitian forms and for quadratic forms in odd
characteristic (Witt's extension theorem: any linear isomorphism between totally singular
subspaces is an isometry and extends); for quadratic forms in characteristic 2 a subspace that is
totally isotropic for the polar form is determined up to isometry by its dimension and whether
`Q` vanishes on it (`Q` restricted to it is the square of a linear functional).

References: Witt's extension theorem; Kleidman–Liebeck ch. 4 (Aschbacher class C1, parabolic
subgroups); the counts feed the case-1 scheme of `Schemes.lean` in the Nikolov–Segal class
bound (Ann. Math. 165 (2007), arXiv 1102.3037).  Main results: `totIso_orbits_sesq`,
`totIso_orbits_quad`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix RandomGeneration.FormsWitt

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- A subspace of `ι → K` has dimension at most `|ι|`. -/
theorem finrank_le_card (W : Submodule K (ι → K)) : Module.finrank K W ≤ Fintype.card ι := by
  simpa using Submodule.finrank_le W

/-- `g W = W'` for a linear automorphism `g`, from its restriction. -/
theorem map_eq_of_restrict {V : Type*} [AddCommGroup V] [Module K V] {W W' : Submodule K V}
    (g : V ≃ₗ[K] V) (f : W ≃ₗ[K] W') (hg : ∀ u : W, g u = f u) :
    W.map (g : V →ₗ[K] V) = W' := by
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [hg ⟨u, hu⟩]
    exact (f ⟨u, hu⟩).2
  · intro hy
    obtain ⟨u, hu⟩ := f.surjective ⟨y, hy⟩
    refine ⟨u, u.2, ?_⟩
    rw [hg u, hu]

/-- Nondegeneracy in the `NondegOn ⊤` sense plus symmetry of orthogonality gives
`LinearMap.Nondegenerate`. -/
theorem nondegenerate_of_nondegOn {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤) (hsym : ∀ u v, B u v = 0 → B v u = 0) :
    B.Nondegenerate := by
  refine ⟨fun x hx => hnd x trivial (fun w _ => hx w), fun y hy => ?_⟩
  exact hnd y trivial (fun w _ => hsym _ _ (hy w))

/-- Orbit count O1 (sesquilinear kind): for a nondegenerate alternating or hermitian form, the totally isotropic subspaces fall into at most `|ι| + 1` orbits of the isometry group `isomGL B` (one per dimension, by Witt's extension theorem). -/
theorem totIso_orbits_sesq {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤) :
    SubspaceOrbitBound (isomGL B) (totIsoSubs B) (Fintype.card ι + 1) := by
  -- a Witt extension for each pair of totally isotropic subspaces
  have key : ∀ W ∈ totIsoSubs B, ∀ W' ∈ totIsoSubs B,
      Module.finrank K W = Module.finrank K W' →
      ∃ g : (ι → K) ≃ₗ[K] (ι → K), (∀ u v, B (g u) (g v) = B u v) ∧
        W.map (g : (ι → K) →ₗ[K] (ι → K)) = W' := by
    intro W hW W' hW' hfr
    let f := LinearEquiv.ofFinrankEq W W' hfr
    have hiso : ∀ x y : W, B (W'.subtype (f x)) (W'.subtype (f y)) = B x y := by
      intro x y
      show B (f x : ι → K) (f y : ι → K) = _
      rw [hW.2 x x.2 y y.2, hW'.2 _ (f x).2 _ (f y).2]
    have hinj : Function.Injective (W'.subtype ∘ₗ f.toLinearMap) :=
      W'.subtype_injective.comp f.injective
    rcases hB with ⟨hσ, halt⟩ | ⟨hne, hinv, hherm⟩
    · subst hσ
      have hsym : ∀ u v, B u v = 0 → B v u = 0 := by
        intro u v h
        have := halt (u + v)
        simp only [map_add, LinearMap.add_apply, halt, h, zero_add] at this
        simpa using this
      have hB' : B.Nondegenerate := nondegenerate_of_nondegOn hnd hsym
      have hal : LinearMap.BilinForm.IsAlt B := fun x => halt x
      obtain ⟨g, hg, hgU⟩ := witt_extension_bilin hB' (Or.inl hal) W
        (W'.subtype ∘ₗ f.toLinearMap) hinj (fun x y => hiso x y)
      exact ⟨g, hg, map_eq_of_restrict g f (fun u => hgU u)⟩
    · let σ' : K ≃+* K := RingEquiv.mk (Equiv.mk σ σ hinv hinv) (map_mul σ) (map_add σ)
      have hsym : ∀ u v, B u v = 0 → B v u = 0 := by
        intro u v h; rw [hherm u v, h, map_zero]
      have hB' : B.Nondegenerate := nondegenerate_of_nondegOn hnd hsym
      obtain ⟨g, hg, hgU⟩ := witt_extension_herm σ' hinv
        (fun h => hne (RingHom.ext fun x => congrArg (fun e : K ≃+* K => e x) h)) hB' hherm W
        (W'.subtype ∘ₗ f.toLinearMap) hinj (fun x y => hiso x y)
      exact ⟨g, hg, map_eq_of_restrict g f (fun u => hgU u)⟩
  refine subspaceOrbitBound_of_invariant (isomGL B) (totIsoSubs B)
    (fun W => Module.finrank K W) (Finset.range (Fintype.card ι + 1)) _ (by simp) ?_ ?_
  · intro W _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (finrank_le_card W))
  · intro W hW W' hW' hfr
    obtain ⟨g, hg, hgW⟩ := key W hW W' hW' hfr
    obtain ⟨h, hh, hmap⟩ := exists_GL_map_eq g W
    refine ⟨h, fun u v => ?_, by rw [hmap, hgW]⟩
    simp only [hh, hg]
  

/-! ### Quadratic kind -/

section Quad

variable (Q : QuadraticForm K (ι → K))

/-- In characteristic `2`, on a subspace totally isotropic for the polar form, `Q` is the square
of a linear functional. -/
theorem exists_sqrt_functional (h2 : (2 : K) = 0) (W : Submodule K (ι → K))
    (hW : IsTotIso (QuadraticMap.polarBilin Q) W) :
    ∃ ℓ : W →ₗ[K] K, ∀ x, ℓ x * ℓ x = Q x := by
  have hsq : ∀ r s : K, r * r = s * s → r = s := by
    intro r s h
    have h' : (r - s) * (r - s) = 0 := by linear_combination h + (s * s - r * s) * h2
    exact sub_eq_zero.mp (mul_self_eq_zero.mp h')
  have hex : ∀ a : K, ∃ r, r * r = a := fun a => Sym.exists_mul_self h2 a
  choose s hs using hex
  have hQadd : ∀ x y : W, Q ((x : ι → K) + y) = Q x + Q y := by
    intro x y
    have h := QuadraticMap.map_add Q (x : ι → K) y
    have := hW x x.2 y y.2
    simp only [QuadraticMap.polarBilin_apply_apply] at this
    rw [h, this, add_zero]
  refine ⟨{ toFun := fun x => s (Q x)
            map_add' := fun x y => ?_
            map_smul' := fun c x => ?_ }, fun x => hs _⟩
  · show s (Q ((x + y : W) : ι → K)) = s (Q x) + s (Q y)
    apply hsq
    have hx := hs (Q x); have hy := hs (Q y)
    rw [hs, Submodule.coe_add, hQadd]
    linear_combination (-1) * hx + (-1) * hy + (-(s (Q x) * s (Q y))) * h2
  · show s (Q ((c • x : W) : ι → K)) = c * s (Q x)
    apply hsq
    have hx := hs (Q x)
    rw [hs, Submodule.coe_smul, QuadraticMap.map_smul, smul_eq_mul]
    linear_combination (-(c * c)) * hx

/-- Isometric parametrisation of two totally isotropic subspaces of the same dimension and the same
`Q`-vanishing type. -/
theorem exists_quad_iso {W W' : Submodule K (ι → K)}
    (hW : IsTotIso (QuadraticMap.polarBilin Q) W) (hW' : IsTotIso (QuadraticMap.polarBilin Q) W')
    (hfr : Module.finrank K W = Module.finrank K W')
    (hz : (∀ x ∈ W, Q x = 0) ↔ (∀ x ∈ W', Q x = 0)) :
    ∃ f : W ≃ₗ[K] W', ∀ x : W, Q (f x : ι → K) = Q x := by
  by_cases h2 : (2 : K) = 0
  · obtain ⟨ℓ, hℓ⟩ := exists_sqrt_functional Q h2 W hW
    obtain ⟨ℓ', hℓ'⟩ := exists_sqrt_functional Q h2 W' hW'
    have hsq0 : ∀ r : K, r * r = 0 → r = 0 := fun r h => mul_self_eq_zero.mp h
    have hcond : ℓ = 0 ↔ ℓ' = 0 := by
      have e1 : ℓ = 0 ↔ ∀ x ∈ W, Q x = 0 := by
        constructor
        · intro h x hx
          rw [← hℓ ⟨x, hx⟩]; simp [h]
        · intro h; ext x
          exact hsq0 _ (by rw [hℓ]; exact h x x.2)
      have e2 : ℓ' = 0 ↔ ∀ x ∈ W', Q x = 0 := by
        constructor
        · intro h x hx
          rw [← hℓ' ⟨x, hx⟩]; simp [h]
        · intro h; ext x
          exact hsq0 _ (by rw [hℓ']; exact h x x.2)
      rw [e1, e2, hz]
    obtain ⟨f, hf⟩ := exists_equiv_functional hfr ℓ ℓ' hcond
    exact ⟨f, fun x => by rw [← hℓ, ← hℓ', hf]⟩
  · have hzero : ∀ U : Submodule K (ι → K), IsTotIso (QuadraticMap.polarBilin Q) U →
        ∀ x ∈ U, Q x = 0 := by
      intro U hU x hx
      have := hU x hx x hx
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul] at this
      have h2' : (2 : K) * Q x = 0 := by rw [two_mul]; exact this
      exact (mul_eq_zero.mp h2').resolve_left h2
    refine ⟨LinearEquiv.ofFinrankEq W W' hfr, fun x => ?_⟩
    rw [hzero W hW x x.2, hzero W' hW' _ (LinearEquiv.ofFinrankEq W W' hfr x).2]

end Quad

open Classical in
/-- **O1, quadratic kind.** -/
theorem totIso_orbits_quad (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    SubspaceOrbitBound (isomQ Q) (totIsoSubs (QuadraticMap.polarBilin Q))
      (2 * (Fintype.card ι + 1)) := by
  refine subspaceOrbitBound_of_invariant (isomQ Q) _
    (fun W => (Module.finrank K W, decide (∀ x ∈ W, Q x = 0)))
    (Finset.range (Fintype.card ι + 1) ×ˢ (Finset.univ : Finset Bool)) _
    (by simp [Finset.card_product, mul_comm]) ?_ ?_
  · intro W _
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    exact Nat.lt_succ_of_le (finrank_le_card W)
  · intro W hW W' hW' hinv
    simp only [Prod.mk.injEq, decide_eq_decide] at hinv
    obtain ⟨f, hf⟩ := exists_quad_iso Q hW.2 hW'.2 hinv.1 hinv.2
    obtain ⟨g, hg, hgU⟩ := witt_extension_quad hnd W (W'.subtype ∘ₗ f.toLinearMap)
      (W'.subtype_injective.comp f.injective) (fun x => hf x)
    obtain ⟨h, hh, hmap⟩ := exists_GL_map_eq g W
    refine ⟨h, fun v => ?_, ?_⟩
    · rw [hh]; exact hg v
    · rw [hmap]; exact map_eq_of_restrict g f (fun u => hgU u)

end NikolovSegal.MS.Forms
