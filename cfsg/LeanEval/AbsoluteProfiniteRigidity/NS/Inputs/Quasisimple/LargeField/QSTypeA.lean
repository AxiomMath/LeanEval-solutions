module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SLAut
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.BridgeA
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeA.Section

/-!
# Quasisimple groups of type `A` over large fields (`AutCover`)

A perfect `S` with `S/Z(S) ≃* PSL_n(K)` is a quotient `Φ : SL_n(K) → S` (`exists_hom_of_psl`);
automorphisms of `S` lift to `SL_n(K)` because `SL_n(K)` is centrally closed and perfect; then
`sl_autCover` is pushed down along `Φ`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField

open Matrix
open scoped MatrixGroups
open NikolovSegal.Quasisimple.DStar.TypeA (GoodRange exists_section exists_hom_of_psl)

universe u

/-- Homomorphisms from a perfect group whose pointwise "deviation" is central are equal. -/
theorem central_dev_eq {G H : Type*} [Group G] [Group H] (hG : commutator G = ⊤) (f g : G →* H)
    (hdev : ∀ x, (g x)⁻¹ * f x ∈ Subgroup.center H) : f = g := by
  let φ : G →* Subgroup.center H :=
    MonoidHom.mk' (fun x => ⟨(g x)⁻¹ * f x, hdev x⟩) (fun x y => by
      apply Subtype.ext
      have hc := Subgroup.mem_center_iff.mp (hdev x) (g y)⁻¹
      show (g (x * y))⁻¹ * f (x * y) = ((g x)⁻¹ * f x) * ((g y)⁻¹ * f y)
      rw [map_mul, map_mul, _root_.mul_inv_rev]
      calc (g y)⁻¹ * (g x)⁻¹ * (f x * f y) = (g y)⁻¹ * ((g x)⁻¹ * f x) * f y := by group
        _ = ((g y)⁻¹ * ((g x)⁻¹ * f x)) * f y := rfl
        _ = (((g x)⁻¹ * f x) * (g y)⁻¹) * f y := by rw [hc]
        _ = ((g x)⁻¹ * f x) * ((g y)⁻¹ * f y) := by group)
  ext x
  have hk : x ∈ φ.ker := Abelianization.commutator_subset_ker φ (by rw [hG]; trivial)
  have h1 := congrArg Subtype.val (show φ x = 1 from hk)
  have h2 : (g x)⁻¹ * f x = 1 := h1
  exact (inv_mul_eq_one.mp h2).symm

/-- Lifting homomorphisms along a central extension `Φ : SL_n(K) → S`, using that `SL_n(K)` is
centrally closed. -/
theorem lift_hom {n : ℕ} {K : Type} [Field K] [Finite K] (hr : GoodRange n K)
    {S : Type u} [Group S] (Φ : SpecialLinearGroup (Fin n) K →* S) (hΦ : Function.Surjective Φ)
    (hker : Φ.ker ≤ Subgroup.center (SpecialLinearGroup (Fin n) K))
    (ψ : SpecialLinearGroup (Fin n) K →* S) :
    ∃ ψ' : SpecialLinearGroup (Fin n) K →* SpecialLinearGroup (Fin n) K, ∀ h, Φ (ψ' h) = ψ h := by
  let E : Subgroup (SpecialLinearGroup (Fin n) K × SpecialLinearGroup (Fin n) K) :=
    MonoidHom.eqLocus (Φ.comp (MonoidHom.fst _ _)) (ψ.comp (MonoidHom.snd _ _))
  let π : E →* SpecialLinearGroup (Fin n) K := (MonoidHom.snd _ _).comp E.subtype
  have hπ : Function.Surjective π := by
    intro h
    obtain ⟨g, hg⟩ := hΦ (ψ h)
    exact ⟨⟨(g, h), hg⟩, rfl⟩
  have hcen : π.ker ≤ Subgroup.center E := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hx1 : x.1.2 = 1 := hx
    have hxc : x.1.1 ∈ Subgroup.center (SpecialLinearGroup (Fin n) K) := by
      apply hker
      have : Φ x.1.1 = ψ x.1.2 := x.2
      rw [hx1, map_one] at this
      exact this
    apply Subtype.ext
    apply Prod.ext
    · exact Subgroup.mem_center_iff.1 hxc y.1.1
    · simp [hx1]
  obtain ⟨σ, hσ⟩ := exists_section hr hπ hcen
  refine ⟨(MonoidHom.fst _ _).comp (E.subtype.comp σ), fun h => ?_⟩
  have h1 : Φ (σ h).1.1 = ψ (σ h).1.2 := (σ h).2
  have h2 : (σ h).1.2 = h := hσ h
  rw [h2] at h1
  exact h1

/-- Automorphisms of `S` lift to automorphisms of `SL_n(K)`. -/
theorem lift_aut {n : ℕ} (hn : 3 ≤ n) {K : Type} [Field K] [Finite K] (hr : GoodRange n K)
    {S : Type u} [Group S] (Φ : SpecialLinearGroup (Fin n) K →* S) (hΦ : Function.Surjective Φ)
    (hker : Φ.ker ≤ Subgroup.center (SpecialLinearGroup (Fin n) K)) (β : MulAut S) :
    ∃ β' : MulAut (SpecialLinearGroup (Fin n) K), ∀ x, Φ (β' x) = β (Φ x) := by
  have hperf : commutator (SpecialLinearGroup (Fin n) K) = ⊤ :=
    CFSG.ClassicalModels.specialLinear_commutator_eq_top_of_three_le hn
  obtain ⟨b1, hb1⟩ := lift_hom hr Φ hΦ hker ((β : S →* S).comp Φ)
  obtain ⟨b2, hb2⟩ := lift_hom hr Φ hΦ hker (((β⁻¹ : MulAut S) : S →* S).comp Φ)
  have hdev : ∀ (c d : SpecialLinearGroup (Fin n) K →* SpecialLinearGroup (Fin n) K),
      (∀ x, Φ (c x) = Φ (d x)) → ∀ x, (d x)⁻¹ * c x ∈ Subgroup.center (SpecialLinearGroup (Fin n) K) := by
    intro c d h x
    apply hker
    show Φ ((d x)⁻¹ * c x) = 1
    rw [map_mul, map_inv, h x, inv_mul_cancel]
  have e1 : b1.comp b2 = MonoidHom.id _ := by
    apply central_dev_eq hperf
    apply hdev
    intro x
    simp [hb1, hb2]
  have e2 : b2.comp b1 = MonoidHom.id _ := by
    apply central_dev_eq hperf
    apply hdev
    intro x
    simp [hb1, hb2]
  have l1 : ∀ x, b2 (b1 x) = x := fun x => congrArg (fun f : _ →* _ => f x) e2
  have l2 : ∀ x, b1 (b2 x) = x := fun x => congrArg (fun f : _ →* _ => f x) e1
  exact ⟨{ toFun := b1, invFun := b2, left_inv := l1, right_inv := l2, map_mul' := map_mul b1 },
    fun x => hb1 x⟩

/-- (`qs-lf-typeA`) Large-field `AutCover` for every perfect `S` with `S/Z(S) ≃* PSL_n(K)`. -/
theorem qs_typeA_autCover : ∃ K₀ M : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ {S : Type u} [Group S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* PSL(n, K)) → AutCover S M := by
  obtain ⟨K₀, M, h⟩ := sl_autCover
  refine ⟨max K₀ 4, M, fun n hn K _ _ hK S _ hperf e => ?_⟩
  have hK4 : 4 < Nat.card K := lt_of_le_of_lt (le_max_right _ _) hK
  have hr : GoodRange n K := Or.inr ⟨hn, by omega, by omega⟩
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_hom_of_psl hr hperf e
  have hker : Φ.ker ≤ Subgroup.center (SpecialLinearGroup (Fin n) K) := by
    intro g hg
    have h1 : Φ g = 1 := hg
    have := hΦe g
    rw [h1, QuotientGroup.mk_one, map_one] at this
    exact (QuotientGroup.eq_one_iff g).mp this.symm
  have hSL := h n hn K (lt_of_le_of_lt (le_max_left _ _) hK)
  intro β
  choose β' hβ' using fun i => lift_aut hn hr Φ hΦ hker (β i)
  obtain ⟨ã, hã⟩ := hSL β'
  refine ⟨fun i => Φ (ã i), fun g => ?_⟩
  have hcov : A.CoverSet (Set.univ : Set (SpecialLinearGroup (Fin n) K)) Set.univ
      (fun i => β' i * MulAut.conj (ã i)) := fun g _ => by
    obtain ⟨x, hx⟩ := hã g
    exact ⟨x, fun _ => trivial, hx⟩
  have hm := hcov.map Φ (β' := fun i => β i * MulAut.conj (Φ (ã i))) (fun i x => by
    simp [MulAut.mul_apply, MulAut.conj_apply, hβ'])
  obtain ⟨g0, hg0⟩ := hΦ g
  obtain ⟨x, -, hx⟩ := hm g ⟨g0, trivial, hg0⟩
  exact ⟨fun i => x i, hx⟩

/-- Catalogue form: `d.1 = .A r q`, `r ≥ 2`. -/
theorem qs_typeA_catalog_autCover : ∃ K₀ M : ℕ, ∀ (d : TauCeti.ValidLieTypeIndex) (r : ℕ)
    (q : TauCeti.PrimePower), d.1 = .A r q → 2 ≤ r → K₀ < d.fieldOrder →
    ∀ {S : Type u} [Group S], Group.IsPerfect S → (S ⧸ Subgroup.center S ≃* d.Group) →
    AutCover S M := by
  obtain ⟨K₀, M, h⟩ := qs_typeA_autCover.{u}
  refine ⟨K₀, M, fun d r q hd hr hK S _ hperf e => ?_⟩
  obtain ⟨K, _, _, h3, hKc, ⟨f⟩⟩ := bridgeA d r q hd hr
  let e' : (S ⧸ Subgroup.center S) ≃* Matrix.ProjectiveSpecialLinearGroup (Fin (r + 1)) K :=
    (e.trans f).trans
      (CFSG.LocalAnalysis.ComponentInitial.LinearCover.projectiveSpecialLinearEquivProjectiveSL
        (r + 1) K).symm
  exact h (r + 1) h3 K (by rw [hKc]; exact hK) hperf e'

end NikolovSegal.Quasisimple.LargeField
