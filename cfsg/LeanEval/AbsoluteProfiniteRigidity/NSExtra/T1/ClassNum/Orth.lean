module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Class numbers: orthogonal complements and adjoints (step D1)

Blueprint node: step D1 (orthogonal complement) of `BLUEPRINT-ClassNumber.md`, part of the bound
`k(Isom(V,B)) ≤ (4q³)^dim V` (node KC of `BLUEPRINT.md`, feeding `LieClassNumberPoly`).

If `U ≤ W` are `g`-stable for an isometry `g` of a nondegenerate `ε`-hermitian form and `B` is
nondegenerate on `W` and on `U`, then `U^⊥ ∩ W` is `g`-stable, complements `U` in `W` (`isCompl_orthIn`),
and `B` is nondegenerate on it.  We also record the `g`-stability of `twoGen g v w` and the adjoint
formula for powers of an isometry (`isometry_pow_adjoint`).

Reference: G. E. Wall, *On the conjugacy classes in the unitary, symplectic and orthogonal groups*,
J. Austral. Math. Soc. 3 (1963) (only an upper bound is needed here, so Wall's classification is
avoided).  The crude polynomial bound is what the Nikolov–Segal argument (Ann. of Math. 165 (2007),
arXiv:1102.3037) consumes, in place of the sharp Liebeck–Shalev / Fulman–Guralnick bounds.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.ClassNum

open Module

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {σ : F →+* F} {ε : F} {B : V →ₗ[F] V →ₛₗ[σ] F} {g : V ≃ₗ[F] V}

/-- `U^⊥ ∩ W`. -/
def orthIn (B : V →ₗ[F] V →ₛₗ[σ] F) (U W : Submodule F V) : Submodule F V where
  carrier := {x | x ∈ W ∧ ∀ u ∈ U, B u x = 0}
  add_mem' {x y} hx hy := ⟨W.add_mem hx.1 hy.1, fun u hu => by
    rw [map_add, hx.2 u hu, hy.2 u hu, add_zero]⟩
  zero_mem' := ⟨W.zero_mem, fun u _ => map_zero _⟩
  smul_mem' c x hx := ⟨W.smul_mem c hx.1, fun u hu => by
    rw [map_smulₛₗ, hx.2 u hu, smul_zero]⟩

/-- Membership in `orthIn B U W`: `x ∈ W` and `B u x = 0` for all `u ∈ U`. -/
theorem orthIn_spec {U W : Submodule F V} {x : V} :
    x ∈ orthIn B U W ↔ x ∈ W ∧ ∀ u ∈ U, B u x = 0 := Iff.rfl

/-- For an `ε`-hermitian form, orthogonality is a symmetric relation. -/
theorem IsEpsHermitian.eq_zero_iff (hB : IsEpsHermitian σ ε B) {u v : V} :
    B u v = 0 ↔ B v u = 0 := by
  constructor
  · intro h; rw [hB.symm u v, h, map_zero, mul_zero]
  · intro h; rw [hB.symm v u, h, map_zero, mul_zero]

/-- Representation of functionals on a nondegenerate subspace. -/
theorem exists_rep [FiniteDimensional F V] (hB : IsEpsHermitian σ ε B) {U : Submodule F V}
    (hU : NondegOn B U) (f : Dual F U) : ∃ u : U, ∀ u' : U, B u' u = f u' := by
  let Φ : U →ₛₗ[σ] Dual F U :=
    { toFun := fun u =>
        { toFun := fun u' => B u' u
          map_add' := fun a b => by simp
          map_smul' := fun c a => by simp }
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  have hΦ : ∀ u u', Φ u u' = B u' u := fun _ _ => rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have : ∀ u' : U, B u' u = 0 := fun u' => by rw [← hΦ, hu]; rfl
    refine Subtype.ext (hU u u.2 fun w hw => ?_)
    exact hB.eq_zero_iff.1 (this ⟨w, hw⟩)
  let b := Module.finBasis F U
  have hli : LinearIndependent F (fun i => Φ (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h2 : Φ (∑ j, σ (g j) • b j) = 0 := by
      rw [map_sum, ← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smulₛₗ, hB.invol]
    have h3 := hinj (h2.trans (map_zero Φ).symm)
    have := Fintype.linearIndependent_iff.1 b.linearIndependent (fun j => σ (g j)) h3 i
    have h5 := congrArg σ this
    rwa [hB.invol, map_zero] at h5
  have hspan : Submodule.span F (Set.range fun i => Φ (b i)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_fin, Subspace.dual_finrank_eq])
  have hf : f ∈ Submodule.span F (Set.range fun i => Φ (b i)) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hf
  refine ⟨∑ j, σ (c j) • b j, fun u' => ?_⟩
  rw [← hΦ, map_sum, ← hc]
  simp [map_smulₛₗ, hB.invol]


/-- D1: complement. -/
theorem isCompl_orthIn [FiniteDimensional F V] (hB : IsEpsHermitian σ ε B) {U W : Submodule F V}
    (hUW : U ≤ W) (hW : NondegOn B W) (hU : NondegOn B U) :
    U ⊓ orthIn B U W = ⊥ ∧ U ⊔ orthIn B U W = W ∧ NondegOn B (orthIn B U W) ∧
      Orthogonal B U (orthIn B U W) := by
  have hsup : U ⊔ orthIn B U W = W := by
    refine le_antisymm (sup_le hUW fun x hx => hx.1) fun x hx => ?_
    obtain ⟨u, hu⟩ := exists_rep hB hU ((B.flip x).comp U.subtype)
    refine Submodule.mem_sup.2 ⟨u, u.2, x - u, ⟨W.sub_mem hx (hUW u.2), fun u' hu' => ?_⟩, by simp⟩
    have := hu ⟨u', hu'⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
      LinearMap.flip_apply] at this
    rw [map_sub, this, sub_self]
  refine ⟨?_, hsup, ?_, fun u hu u' hu' => hu'.2 u hu⟩
  · rw [eq_bot_iff]
    rintro x ⟨hxU, hxo⟩
    exact hU x hxU fun w hw => hB.eq_zero_iff.1 (hxo.2 w hw)
  · intro y hy hy0
    refine hW y hy.1 fun w hw => ?_
    rw [← hsup] at hw
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add, hy0 c hc, add_zero]
    exact hB.eq_zero_iff.1 (hy.2 a ha)

/-- The relative orthogonal complement of a `g`-stable subspace inside a `g`-stable subspace is
`g`-stable, for an isometry `g`. -/
theorem orthIn_stable {U W : Submodule F V} (hg : IsIsometry B g) (hU : ∀ x ∈ U, g x ∈ U)
    (hUfin : FiniteDimensional F U) (hW : ∀ x ∈ W, g x ∈ W) :
    ∀ x ∈ orthIn B U W, g x ∈ orthIn B U W := by
  intro x hx
  refine ⟨hW x hx.1, fun u hu => ?_⟩
  let r : U →ₗ[F] U := (g : V →ₗ[F] V).restrict hU
  have hr : Function.Injective r := fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h))
  obtain ⟨u', hu'⟩ := (LinearMap.injective_iff_surjective.1 hr) ⟨u, hu⟩
  have : g u' = u := congrArg Subtype.val hu'
  rw [← this, hg, hx.2 u' u'.2]

/-- The subspace `twoGen g v w` is stable under `g`. -/
theorem twoGen_stable (g : V ≃ₗ[F] V) (v w : V) : ∀ x ∈ twoGen g v w, g x ∈ twoGen g v w := by
  have : twoGen g v w ≤ (twoGen g v w).comap (g : V →ₗ[F] V) := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨n, rfl⟩ | ⟨n, rfl⟩) <;> refine Submodule.subset_span ?_
    · exact Or.inl ⟨n + 1, by show (g ^ (n + 1)) _ = g ((g ^ n) _); rw [pow_succ']; rfl⟩
    · exact Or.inr ⟨n + 1, by show (g ^ (n + 1)) _ = g ((g ^ n) _); rw [pow_succ']; rfl⟩
  exact fun x hx => this hx

/-- If `v, w` lie in a `g`-stable subspace `W`, then `twoGen g v w ≤ W`. -/
theorem twoGen_le {W : Submodule F V} (hW : ∀ x ∈ W, g x ∈ W) {v w : V} (hv : v ∈ W)
    (hw : w ∈ W) : twoGen g v w ≤ W := by
  have key : ∀ (n : ℕ) (x : V), x ∈ W → (g ^ n) x ∈ W := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; rw [pow_succ]; exact ih _ (hW x hx)
  refine Submodule.span_le.2 ?_
  rintro x (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · exact key n v hv
  · exact key n w hw

/-- The adjoint of `g ^ n` for an isometry `g` is `g⁻¹ ^ n`: `B (g^n u) w = B u (g⁻¹^n w)`. -/
theorem isometry_pow_adjoint (hg : IsIsometry B g) (n : ℕ) (u w : V) :
    B ((((g : V ≃ₗ[F] V) : Module.End F V) ^ n) u) w =
      B u ((((g.symm : V ≃ₗ[F] V) : Module.End F V) ^ n) w) := by
  induction n generalizing u w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    have := hg u (g.symm ((((g.symm : V ≃ₗ[F] V) : Module.End F V) ^ n) w))
    simpa using this

/-- Adjoint of polynomials in an isometry: `B(p(g) u, w) = B(u, p†(g) w)` with
`p†(g) = (σ p)(g⁻¹)`. -/
theorem isometry_aeval_adjoint (hB : IsEpsHermitian σ ε B) (hg : IsIsometry B g)
    (p : Polynomial F) (u w : V) :
    B (Polynomial.aeval (g : Module.End F V) p u) w =
      B u (Polynomial.aeval ((g.symm : V ≃ₗ[F] V) : Module.End F V) (p.map σ) w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.aeval_monomial, isometry_pow_adjoint hg, hB.invol, Module.algebraMap_end_apply]

end NikolovSegal.KeyThm.T1.ClassNum
