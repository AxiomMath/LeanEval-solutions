module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Basis.Fin

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

open Module

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- A linear automorphism of any prescribed determinant fixing an independent set of fewer than
`finrank` vectors pointwise. -/
theorem exists_scale (S : Set V) (hS : LinearIndepOn F id S) (hlt : S.ncard < finrank F V)
    (d : Fˣ) : ∃ c : V ≃ₗ[F] V, (∀ x ∈ S, c x = x) ∧ LinearEquiv.det c = d := by
  classical
  let B := Basis.extend hS
  haveI : Fintype ↑(hS.extend (Set.subset_univ S)) := Fintype.ofFinite _
  have hcard : Fintype.card ↑(hS.extend (Set.subset_univ S)) = finrank F V :=
    (finrank_eq_card_basis B).symm
  have hsub : S ⊆ hS.extend (Set.subset_univ S) := hS.subset_extend _
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ↑(hS.extend (Set.subset_univ S)), (i₀ : V) ∉ S := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have : (hS.extend (Set.subset_univ S)) ⊆ S := fun x hx => hcon ⟨x, hx⟩
    have h2 : S = hS.extend (Set.subset_univ S) := Set.Subset.antisymm hsub this
    have h3 : S.ncard = (hS.extend (Set.subset_univ S)).ncard := congrArg Set.ncard h2
    have h4 : (hS.extend (Set.subset_univ S)).ncard = Fintype.card ↑(hS.extend (Set.subset_univ S)) := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    omega
  let w : ↑(hS.extend (Set.subset_univ S)) → Fˣ := Function.update 1 i₀ d
  let c : V ≃ₗ[F] V := B.equiv (B.unitsSMul w) (Equiv.refl _)
  refine ⟨c, ?_, ?_⟩
  · intro x hx
    have hxe : x ∈ hS.extend (Set.subset_univ S) := hsub hx
    have hne : (⟨x, hxe⟩ : ↑(hS.extend (Set.subset_univ S))) ≠ i₀ := by
      intro h; apply hi₀; rw [← h]; exact hx
    have := B.equiv_apply (⟨x, hxe⟩ : ↑(hS.extend (Set.subset_univ S))) (B.unitsSMul w) (Equiv.refl _)
    simp only [Equiv.refl_apply] at this
    show c x = x
    have hB : B ⟨x, hxe⟩ = x := Basis.extend_apply_self hS _
    rw [← hB]
    refine this.trans ?_
    simp [Basis.unitsSMul_apply, w, Function.update_of_ne hne, hB]
  · apply Units.ext
    rw [LinearEquiv.coe_det]
    have h1 := B.det_comp (c : V →ₗ[F] V) B
    have h2 : (⇑(c : V →ₗ[F] V)) ∘ B = ⇑(B.unitsSMul w) := by
      ext i
      simp [c, Basis.equiv_apply]
    rw [h2, Basis.det_unitsSMul_self, Basis.det_self, mul_one] at h1
    rw [← h1]
    rw [Finset.prod_eq_single i₀]
    · simp [w]
    · intro j _ hj; simp [w, Function.update_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem exists_sl_tuple {k : ℕ} (hk : k < finrank F V) {t s : Fin k → V}
    (ht : LinearIndependent F t) (hs : LinearIndependent F s) :
    ∃ ℓ : V ≃ₗ[F] V, LinearEquiv.det ℓ = 1 ∧ ∀ j, ℓ (t j) = s j := by
  let f : Submodule.span F (Set.range t) ≃ₗ[F] Submodule.span F (Set.range s) :=
    (Basis.span ht).equiv (Basis.span hs) (Equiv.refl _)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  have hgt : ∀ j, g (t j) = s j := by
    intro j
    have h1 := hg ((Basis.span ht) j)
    rw [Basis.equiv_apply, Equiv.refl_apply] at h1
    simp only [Basis.span_apply] at h1
    exact h1.symm
  have hnc : (Set.range t).ncard < finrank F V := by
    have : (Set.range t).ncard ≤ k := by
      calc (Set.range t).ncard = (Set.univ.image t).ncard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set (Fin k)).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = k := by simp [Set.ncard_univ]
    omega
  obtain ⟨c, hc1, hc2⟩ := exists_scale (Set.range t) (ht.linearIndepOn_id' rfl) hnc
    (LinearEquiv.det g)⁻¹
  refine ⟨c.trans g, ?_, ?_⟩
  · rw [show c.trans g = g * c from rfl, map_mul, hc2, mul_inv_cancel]
  · intro j
    show g (c (t j)) = s j
    rw [hc1 _ ⟨j, rfl⟩, hgt]


theorem exists_scale_basis {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι F V) (i₀ : ι)
    (d : Fˣ) : ∃ c : V ≃ₗ[F] V, (∀ i, i ≠ i₀ → c (b i) = b i) ∧ c (b i₀) = (d : F) • b i₀ ∧
      LinearEquiv.det c = d := by
  let w : ι → Fˣ := Function.update 1 i₀ d
  let c : V ≃ₗ[F] V := b.equiv (b.unitsSMul w) (Equiv.refl _)
  have hc : ∀ i, c (b i) = w i • b i := by
    intro i; simp [c, Basis.equiv_apply, Basis.unitsSMul_apply]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i hi; rw [hc]; simp [w, Function.update_of_ne hi]
  · rw [hc]; simp [w, Units.smul_def]
  · apply Units.ext
    rw [LinearEquiv.coe_det]
    have h1 := b.det_comp (c : V →ₗ[F] V) b
    have h2 : (⇑(c : V →ₗ[F] V)) ∘ b = ⇑(b.unitsSMul w) := by
      ext i
      simp [c, Basis.equiv_apply]
    rw [h2, Basis.det_unitsSMul_self, Basis.det_self, mul_one] at h1
    rw [← h1]
    rw [Finset.prod_eq_single i₀]
    · simp [w]
    · intro j _ hj; simp [w, Function.update_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Rank-nullity for a nonzero functional. -/
theorem finrank_ker_dual {φ : Module.Dual F V} (hφ : φ ≠ 0) :
    finrank F (LinearMap.ker φ) + 1 = finrank F V := by
  have h := LinearMap.finrank_range_add_finrank_ker φ
  have hr : finrank F (LinearMap.range φ) = 1 := by
    have : LinearMap.range φ = ⊤ := by
      obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
        by_contra h; push Not at h; exact hφ (LinearMap.ext h)
      apply LinearMap.range_eq_top.mpr
      intro y
      exact ⟨(y / φ x) • x, by simp [hx]⟩
    rw [this, finrank_top, finrank_self]
  omega

theorem exists_scale_dual (hn : 2 ≤ finrank F V) {φ : Module.Dual F V} (hφ : φ ≠ 0) (d : Fˣ) :
    ∃ c : V ≃ₗ[F] V, (∀ x, φ (c x) = φ x) ∧ LinearEquiv.det c = d := by
  classical
  have hk := finrank_ker_dual hφ
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ LinearMap.ker φ, u ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro h
    rw [h, finrank_bot] at hk
    omega
  have hli : LinearIndepOn F id ({u} : Set V) := LinearIndepOn.singleton hu0
  let B := Basis.extend hli
  have hmem : u ∈ hli.extend (Set.subset_univ ({u} : Set V)) := hli.subset_extend _ rfl
  haveI : Fintype ↑(hli.extend (Set.subset_univ ({u} : Set V))) := Fintype.ofFinite _
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_scale_basis B ⟨u, hmem⟩ d
  refine ⟨c, ?_, hc3⟩
  have : φ ∘ₗ (c : V →ₗ[F] V) = φ := by
    apply B.ext
    intro i
    by_cases hi : i = ⟨u, hmem⟩
    · subst hi
      have hB : B ⟨u, hmem⟩ = u := Basis.extend_apply_self hli _
      have h0 : φ (c (B ⟨u, hmem⟩)) = 0 := by
        rw [hc2, map_smul, hB, LinearMap.mem_ker.mp hu, smul_zero]
      show φ (c (B ⟨u, hmem⟩)) = φ (B ⟨u, hmem⟩)
      rw [h0, hB]
      exact (LinearMap.mem_ker.mp hu).symm
    · simp [hc1 i hi]
  intro x
  exact LinearMap.congr_fun this x


/-- A basis of `V` adapted to a nonzero functional `φ`: first vector `v` with `φ v = 1`, rest in the
kernel. -/
theorem exists_adapted_basis {φ : Module.Dual F V} {k : ℕ} (hk : finrank F V = k + 1)
    {v : V} (hv : φ v = 1) (hφ : φ ≠ 0) :
    ∃ B : Basis (Fin (k + 1)) F V, B 0 = v ∧ ∀ i : Fin k, φ (B i.succ) = 0 := by
  have hker : finrank F (LinearMap.ker φ) = k := by
    have := finrank_ker_dual hφ; omega
  let b : Basis (Fin k) F (LinearMap.ker φ) := finBasisOfFinrankEq F _ hker
  have hli : ∀ c : F, ∀ x ∈ LinearMap.ker φ, c • v + x = 0 → c = 0 := by
    intro c x hx h
    have := congrArg φ h
    rw [map_add, map_smul, hv, LinearMap.mem_ker.mp hx] at this
    simpa using this
  have hsp : ∀ z : V, ∃ c : F, z + c • v ∈ LinearMap.ker φ := by
    intro z
    exact ⟨-φ z, by simp [LinearMap.mem_ker, hv]⟩
  refine ⟨Basis.mkFinCons v b hli hsp, ?_, ?_⟩
  · simp [Basis.coe_mkFinCons]
  · intro i
    simp [Basis.coe_mkFinCons, LinearMap.mem_ker.mp (b i).2]

theorem exists_gl_dual {φ ψ : Module.Dual F V} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    ∃ ℓ : V ≃ₗ[F] V, ∀ x, ψ (ℓ x) = φ x := by
  have hk := finrank_ker_dual hφ
  have hk' := finrank_ker_dual hψ
  obtain ⟨v, hv⟩ : ∃ v, φ v = 1 := by
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra h; push Not at h; exact hφ (LinearMap.ext h)
    exact ⟨(φ x)⁻¹ • x, by simp [hx]⟩
  obtain ⟨u, hu⟩ : ∃ u, ψ u = 1 := by
    obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by
      by_contra h; push Not at h; exact hψ (LinearMap.ext h)
    exact ⟨(ψ x)⁻¹ • x, by simp [hx]⟩
  obtain ⟨B, hB0, hB⟩ := exists_adapted_basis (k := finrank F (LinearMap.ker φ)) hk.symm hv hφ
  obtain ⟨B', hB0', hB'⟩ := exists_adapted_basis (k := finrank F (LinearMap.ker φ))
    (by omega) hu hψ
  refine ⟨B.equiv B' (Equiv.refl _), ?_⟩
  have : ψ ∘ₗ (B.equiv B' (Equiv.refl _) : V →ₗ[F] V) = φ := by
    apply B.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show ψ (B.equiv B' (Equiv.refl _) (B 0)) = φ (B 0)
      rw [Basis.equiv_apply, Equiv.refl_apply, hB0, hB0', hu, hv]
    · show ψ (B.equiv B' (Equiv.refl _) (B j.succ)) = φ (B j.succ)
      rw [Basis.equiv_apply, Equiv.refl_apply, hB, hB']
  intro x
  exact LinearMap.congr_fun this x

theorem exists_sl_dual (hn : 2 ≤ finrank F V) {φ ψ : Module.Dual F V} (hφ : φ ≠ 0)
    (hψ : ψ ≠ 0) :
    ∃ ℓ : V ≃ₗ[F] V, LinearEquiv.det ℓ = 1 ∧ ∀ x, ψ (ℓ x) = φ x := by
  obtain ⟨ℓ, hℓ⟩ := exists_gl_dual hφ hψ
  obtain ⟨c, hc1, hc2⟩ := exists_scale_dual hn hφ (LinearEquiv.det ℓ)⁻¹
  refine ⟨c.trans ℓ, ?_, ?_⟩
  · rw [show c.trans ℓ = ℓ * c from rfl, map_mul, hc2, mul_inv_cancel]
  · intro x
    show ψ (ℓ (c x)) = φ x
    rw [hℓ, hc1]

end CFSG.Applications.LeanEval.FiveTransitive.Patton
