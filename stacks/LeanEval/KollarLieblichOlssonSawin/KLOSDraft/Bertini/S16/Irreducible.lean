module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.MeetsOpen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.IrrModel.Assembly
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem

set_option maxSynthPendingDepth 3

/-!
# Bertini 10.1.16(1): reduction to a projective model

`exists_irreducible_model` (proved leaf) is the book's reduction: the closure `Y` of the image of
`Z ∖ W` under the morphism of the linear system `V_n(W)` (an immersion off `W`, Stacks 0FD5),
with the hyperplane sections.  Everything else (combination over `i`, openness, transport along the
open embedding) is proved here.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Bertini.S16

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

/-- **Leaf A: projective model of `Z ∖ W`** (book 10.1.16(1), first step): for `n ≫ 0` there is a
proper integral `k`-variety `Y` of dimension `≥ 2` (the closure of the image of `Z ∖ W` in
`|V_n(W)|^∨`) with the ample hyperplane bundle and its base point free linear system `VY`, a linear
surjection `ρ : V_n(W) → VY`, and an open embedding `φ : Z ∖ W → Y` carrying `Z(s) ∩ Z ∖ W` to
the hyperplane section `Z(ρ s) ∩ φ(Z ∖ W)`. -/
theorem exists_irreducible_model [CharZero k] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (W Z : X.IdealSheafData)
    (hZint : IsIntegral Z.subscheme)
    (hZdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Z.subscheme)
    (hZW : ¬ ((Z.support : Set X) ⊆ W.support)) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)],
      ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) (_ : IsIntegral Y) (_ : IsProper g)
        (M : Y.Modules) (_ : IsInvertibleModule Y M) (VY : LinSys g M)
        (_ : FiniteDimensional k VY) (ρ : vanishingSections k f W L n →ₗ[k] VY)
        (φ : ((Z.support : Set X) \ (W.support : Set X) : Set X) → Y),
        Scheme.Modules.IsAmple Y M ∧ IsBaseFree VY ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim Y ∧
        Function.Surjective ρ ∧ Topology.IsOpenEmbedding φ ∧
        (∀ s, φ ⁻¹' locus (ρ s) = {x | x.1 ∈ zeroLocus (tensorPowModule X L n) (sec s)}) :=
  IrrModel.exists_irreducible_model_aux f hL W Z hZint hZdim hZW

theorem irreducible_general_of_model [CharZero k] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (W Z : X.IdealSheafData)
    (hZint : IsIntegral Z.subscheme)
    (hZdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Z.subscheme)
    (hZW : ¬ ((Z.support : Set X) ⊆ W.support)) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)],
      IsGeneral (k := k) (V := vanishingSections k f W L n) (fun s =>
        IsIrreducible ((((Z.support : Set X) ∩ zeroLocus (tensorPowModule X L n) (sec s) : Set X)) \ (W.support : Set X))) := by
  haveI : Infinite k := CharZero.infinite k
  obtain ⟨n₀, hn₀⟩ := exists_irreducible_model f hL W Z hZint hZdim hZW
  refine ⟨n₀, fun n hn _ => ?_⟩
  obtain ⟨Y, g, hY, hYp, M, hM, VY, hVY, ρ, φ, hamp, hbpf, hYdim, hρ, hφ, hloc⟩ := hn₀ n hn
  have hdim := imageDimGE_of_ample g hamp VY hbpf 2 hYdim
  have hirr := bertini_irreducible g VY hbpf.isMobile hdim
  have hne := isGeneral_meets_open g hamp VY hbpf hYdim
    (Set.range φ) hφ.isOpen_range (Set.range_nonempty_iff_nonempty.2 ?_)
  swap
  · obtain ⟨x, hx, hxW⟩ := Set.not_subset.1 hZW
    exact ⟨⟨x, hx, hxW⟩⟩
  refine ((isGeneral_comap_surjective ρ hρ hirr).and (isGeneral_comap_surjective ρ hρ hne)).mono
    fun s ⟨hs, hs'⟩ => ?_
  have h1 : IsIrreducible (φ ⁻¹' locus (ρ s)) := hs.preimage hφ hs'
  rw [hloc s] at h1
  have h2 := h1.image Subtype.val continuous_subtype_val.continuousOn
  convert h2 using 1
  ext y
  simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_image, Set.mem_setOf_eq, Subtype.exists,
    exists_and_right, exists_eq_right]
  tauto

theorem irreducible_general_uniform [CharZero k] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)]
      (Z : X.IdealSheafData), IsIntegral Z.subscheme →
      (2 : WithBot ℕ∞) ≤ topologicalKrullDim Z.subscheme →
      ¬ ((Z.support : Set X) ⊆ W.support) →
      IsGeneral (k := k) (V := vanishingSections k f W L n) (fun s =>
        IsIrreducible ((((Z.support : Set X) ∩ zeroLocus (tensorPowModule X L n) (sec s) : Set X)) \ (W.support : Set X))) := by
  haveI : Infinite k := CharZero.infinite k
  obtain ⟨n₀, hn₀⟩ := IrrModel.exists_irreducible_model_uniform f hL W
  refine ⟨n₀, fun n hn _ Z hZint hZdim hZW => ?_⟩
  obtain ⟨Y, g, hY, hYp, M, hM, VY, hVY, ρ, φ, hamp, hbpf, hYdim, hρ, hφ, hloc⟩ := hn₀ n hn Z hZint hZdim hZW
  have hdim := imageDimGE_of_ample g hamp VY hbpf 2 hYdim
  have hirr := bertini_irreducible g VY hbpf.isMobile hdim
  have hne := isGeneral_meets_open g hamp VY hbpf hYdim
    (Set.range φ) hφ.isOpen_range (Set.range_nonempty_iff_nonempty.2 ?_)
  swap
  · obtain ⟨x, hx, hxW⟩ := Set.not_subset.1 hZW
    exact ⟨⟨x, hx, hxW⟩⟩
  refine ((isGeneral_comap_surjective ρ hρ hirr).and (isGeneral_comap_surjective ρ hρ hne)).mono
    fun s ⟨hs, hs'⟩ => ?_
  have h1 : IsIrreducible (φ ⁻¹' locus (ρ s)) := hs.preimage hφ hs'
  rw [hloc s] at h1
  have h2 := h1.image Subtype.val continuous_subtype_val.continuousOn
  convert h2 using 1
  ext y
  simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_image, Set.mem_setOf_eq, Subtype.exists,
    exists_and_right, exists_eq_right]
  tauto

theorem exists_irreducible_general [CharZero k] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData) {r : ℕ} (Z : Fin r → X.IdealSheafData)
    (hZint : ∀ i, IsIntegral (Z i).subscheme)
    (hZdim : ∀ i, (2 : WithBot ℕ∞) ≤ topologicalKrullDim (Z i).subscheme)
    (hZW : ∀ i, ¬ ((Z i).support : Set X) ⊆ W.support) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)],
      IsGeneral (k := k) (V := vanishingSections k f W L n)
        (fun s => ∀ i, IsIrreducible
          (((Z i).support ∩ zeroLocus (tensorPowModule X L n) (sec s) : Set X) \ W.support)) := by
  choose n₀ hn₀ using fun i => irreducible_general_of_model f hL W (Z i) (hZint i) (hZdim i) (hZW i)
  obtain ⟨M, hM⟩ := (Set.finite_range n₀).bddAbove
  refine ⟨M, fun n hn _ => ?_⟩
  exact IsGeneral.forall_finite fun i => hn₀ i n (le_trans (hM ⟨i, rfl⟩) hn)

end KLOS.Bertini.S16

end
