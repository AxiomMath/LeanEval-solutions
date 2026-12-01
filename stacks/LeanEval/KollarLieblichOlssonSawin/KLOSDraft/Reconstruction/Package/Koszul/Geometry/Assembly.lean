module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.Geometry.Dimension
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPointChain

set_option maxSynthPendingDepth 3

/-!
# The dimension-theoretic input of KLOS 3.3.12 (1)

`KLOS.exists_maximal_point_aux`: for two effective Cartier divisors `D_f, D_g` on an integral
scheme `Y` of finite type over a field, such that every component of `D_f ∩ D_g` has codimension
two and `D_f` meets every positive-dimensional irreducible closed subset, each component `C` of
`D_g` contains a point `x ∈ D_f` which is the generic point of a component of `D_f ∩ D_g` with
`dim 𝒪_{Y,x} = 2`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS

/-- Every irreducible subset of `A` lies in a maximal irreducible subset of `A`. -/
theorem exists_maximal_irreducible_of_subset {X : Type*} [TopologicalSpace X] {A T : Set X}
    (hT : IsIrreducible T) (hTA : T ⊆ A) :
    ∃ W, Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ A) W ∧ T ⊆ W := by
  obtain ⟨m, hsm, hm⟩ :=
    zorn_subset_nonempty {t : Set X | IsPreirreducible t ∧ t ⊆ A}
      (fun c hc hcc _ => ⟨⋃₀ c, ⟨fun u v hu hv ⟨y, hy, hyu⟩ ⟨x, hx, hxv⟩ =>
          let ⟨p, hpc, hyp⟩ := Set.mem_sUnion.1 hy
          let ⟨q, hqc, hxq⟩ := Set.mem_sUnion.1 hx
          Or.casesOn (hcc.total hpc hqc)
            (fun hpq : p ⊆ q =>
              let ⟨x, hxp, hxuv⟩ := (hc hqc).1 u v hu hv ⟨y, hpq hyp, hyu⟩ ⟨x, hxq, hxv⟩
              ⟨x, Set.mem_sUnion_of_mem hxp hqc, hxuv⟩)
            fun hqp : q ⊆ p =>
            let ⟨x, hxp, hxuv⟩ := (hc hpc).1 u v hu hv ⟨y, hyp, hyu⟩ ⟨x, hqp hxq, hxv⟩
            ⟨x, Set.mem_sUnion_of_mem hxp hpc, hxuv⟩,
          Set.sUnion_subset fun t ht => (hc ht).2⟩,
        fun _ hxc => Set.subset_sUnion_of_mem hxc⟩)
      T ⟨hT.isPreirreducible, hTA⟩
  refine ⟨m, ⟨⟨⟨hT.nonempty.mono hsm, hm.prop.1⟩, hm.prop.2⟩, fun u hu hmu => ?_⟩, hsm⟩
  exact (hm.eq_of_subset ⟨hu.1.isPreirreducible, hu.2⟩ hmu).symm.le

/-- A maximal irreducible subset of a closed set is closed. -/
theorem isClosed_of_maximal_irreducible {X : Type*} [TopologicalSpace X] {A W : Set X}
    (hA : IsClosed A) (hW : Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ A) W) :
    IsClosed W :=
  closure_subset_iff_isClosed.mp
    (hW.2 ⟨hW.1.1.closure, closure_minimal hW.1.2 hA⟩ subset_closure)

/-- An effective Cartier divisor on a nonempty scheme is not everything. -/
theorem not_univ_subset_support_of_isEffectiveCartierDivisor {X : Scheme.{u}} [Nonempty X]
    (I : X.IdealSheafData) (hI : Stacks.Divisors.IsEffectiveCartierDivisor I) :
    ¬ Set.univ ⊆ (I.support : Set X) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨V, hxV, f, hf, hIV⟩ :=
    (Stacks.CartierAffineLocalConverse.isEffectiveCartierDivisor_iff_isRegular I).mp hI x
      (h (Set.mem_univ x))
  have hV : IsAffineOpen V.1 := V.2
  have hnil : IsNilpotent f := by
    rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
    intro J hJ
    let p : Spec Γ(X, V.1) := ⟨J, hJ⟩
    have hpV : hV.fromSpec p ∈ V.1 := by
      rw [← SetLike.mem_coe, ← hV.range_fromSpec]; exact ⟨p, rfl⟩
    have : hV.fromSpec p ∈ I.support := h (Set.mem_univ (hV.fromSpec p))
    rw [I.mem_support_iff_of_mem hpV, hIV, ← Set.mem_preimage, hV.fromSpec_preimage_zeroLocus]
      at this
    exact this (Ideal.subset_span (Set.mem_singleton f))
  obtain ⟨n, hn⟩ := hnil
  have hreg : IsRegular (f ^ n) := hf.pow n
  have : Subsingleton Γ(X, V.1) := by
    rw [hn] at hreg
    exact ⟨fun a b => hreg.left (show 0 * a = 0 * b by simp)⟩
  have : IsEmpty (PrimeSpectrum Γ(X, V.1)) := inferInstance
  exact this.elim (hV.primeIdealOf ⟨x, hxV⟩)

variable {Y : Scheme.{u}} {k : Type u} [Field k]

/-- The dimension of the closure of a point, as a natural number: the transcendence degree of
the residue field. -/
theorem topologicalKrullDim_closure_eq_natTrdeg (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (x : Y) :
    topologicalKrullDim (closure ({x} : Set Y)) =
      ((natTrdegResidueField k Y π x : ℕ) : WithBot ℕ∞) := by
  let : Algebra k (Y.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ Y.Γevaluation x).hom.toAlgebra
  let : FinTrdeg k (Y.residueField x) := residueField_finTrdeg k π x
  rw [topologicalKrullDim_closure_singleton_eq_trdeg k Y π x, natTrdegResidueField]
  have hc := Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k (Y.residueField x))
  have : Cardinal.toENat (Algebra.trdeg k (Y.residueField x)) =
      ((Cardinal.toNat (Algebra.trdeg k (Y.residueField x)) : ℕ) : ℕ∞) := by
    conv_lhs => rw [← hc]
    exact Cardinal.toENat_nat _
  rw [this]
  rfl

/-- Two irreducible closed subsets `W ⊆ W'` of the same dimension coincide. -/
theorem eq_of_subset_of_closure_dim_eq (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    {x x' : Y} (h : x' ⤳ x)
    (hd : topologicalKrullDim (closure ({x} : Set Y)) =
      topologicalKrullDim (closure ({x'} : Set Y))) : x = x' := by
  by_contra hne
  rw [topologicalKrullDim_closure_eq_natTrdeg π, topologicalKrullDim_closure_eq_natTrdeg π] at hd
  have := natTrdegResidueField_lt_of_specializes k Y π h (Ne.symm hne)
  have hd' : natTrdegResidueField k Y π x = natTrdegResidueField k Y π x' := by exact_mod_cast hd
  omega

theorem eq_natCast_of_add_natCast_eq {r : WithBot ℕ∞} {a b : ℕ}
    (h : r + (a : WithBot ℕ∞) = (b : WithBot ℕ∞)) : r = ((b - a : ℕ) : WithBot ℕ∞) := by
  rw [← WithBot.coe_natCast, ← WithBot.coe_natCast] at h
  rw [← WithBot.coe_natCast]
  induction r using WithBot.recBotCoe with
  | bot => exact absurd h (by rw [WithBot.bot_add]; exact WithBot.bot_ne_coe)
  | coe e =>
    rw [← WithBot.coe_add, WithBot.coe_inj] at h
    rw [WithBot.coe_inj]
    induction e using ENat.recTopCoe with
    | top => exact absurd h (by rw [top_add]; exact ENat.top_ne_coe b)
    | coe m =>
      have h' : m + a = b := by exact_mod_cast h
      have : m = b - a := by omega
      rw [this]

/-- An irreducible closed subset has the dimension of the closure of its generic point. -/
theorem exists_natTrdeg_of_isIrreducible_isClosed (π : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType π] {C : Set Y} (hC : IsIrreducible C) (hCc : IsClosed C) :
    ∃ c, closure {c} = C ∧
      topologicalKrullDim C = ((natTrdegResidueField k Y π c : ℕ) : WithBot ℕ∞) := by
  have h := hC.isGenericPoint_genericPoint_closure
  rw [hCc.closure_eq] at h
  refine ⟨hC.genericPoint, h.def, ?_⟩
  rw [← topologicalKrullDim_closure_eq_natTrdeg π, h.def]

/-- **The dimension-theoretic input of KLOS 3.3.12 (1)**, for two effective Cartier divisors
`V(I_f), V(I_g)` on an integral scheme of finite type over a field, given that every component of
`V(I_f) ∩ V(I_g)` has codimension two and that `V(I_f)` meets every positive-dimensional
irreducible closed subset. -/
theorem exists_maximal_point_aux [IsIntegral Y] (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (If Ig : Y.IdealSheafData) (hf : Stacks.Divisors.IsEffectiveCartierDivisor If)
    (hg : Stacks.Divisors.IsEffectiveCartierDivisor Ig) (hdim : 2 ≤ topologicalKrullDim Y)
    (hB : ∀ W, Maximal (fun S : Set Y => IsIrreducible S ∧
        S ⊆ (If.support : Set Y) ∩ Ig.support) W →
      topologicalKrullDim W + 2 = topologicalKrullDim Y)
    (hamp : ∀ C : Set Y, IsIrreducible C → IsClosed C → 1 ≤ topologicalKrullDim C →
      (C ∩ (If.support : Set Y)).Nonempty)
    (C : Set Y) (hC : Maximal (fun S : Set Y => IsIrreducible S ∧ S ⊆ Ig.support) C) :
    ∃ x ∈ C, x ∈ If.support ∧
      Maximal (fun S : Set Y => IsIrreducible S ∧ S ⊆ (If.support : Set Y) ∩ Ig.support)
        (closure {x}) ∧ ringKrullDim (Y.presheaf.stalk x) = 2 := by
  have hBc : IsClosed ((If.support : Set Y) ∩ Ig.support) :=
    If.support.isClosed.inter Ig.support.isClosed
  -- the dimension of `Y`
  obtain ⟨η, -, hYn⟩ := exists_natTrdeg_of_isIrreducible_isClosed π
    (IrreducibleSpace.isIrreducible_univ Y) isClosed_univ
  rw [topologicalKrullDim_univ] at hYn
  set nY := natTrdegResidueField k Y π η
  rw [hYn] at hdim hB
  have hdim' : 2 ≤ nY := by exact_mod_cast hdim
  -- the dimension of `C`
  have hCc : IsClosed C := isClosed_of_maximal_irreducible Ig.support.isClosed hC
  obtain ⟨c, hcC, hCn⟩ := exists_natTrdeg_of_isIrreducible_isClosed π hC.1.1 hCc
  set nC := natTrdegResidueField k Y π c
  have hC1 : nC + 1 = nY := by
    have hCu : Maximal (fun S : Set Y => IsIrreducible S ∧ S ⊆ Set.univ ∩ Ig.support) C := by
      simpa only [Set.univ_inter] using hC
    have h := dim_component_cartier_aux π Ig hg Set.univ (IrreducibleSpace.isIrreducible_univ Y)
      isClosed_univ (not_univ_subset_support_of_isEffectiveCartierDivisor Ig hg) C hCu
    rw [topologicalKrullDim_univ, hYn, hCn] at h
    exact_mod_cast h
  -- `C` is not contained in `V(I_f)`
  have hCf : ¬ C ⊆ If.support := by
    intro h
    obtain ⟨W', hW', hCW'⟩ :=
      exists_maximal_irreducible_of_subset hC.1.1 (Set.subset_inter h hC.1.2)
    obtain ⟨w', -, hW'n⟩ := exists_natTrdeg_of_isIrreducible_isClosed π hW'.1.1
      (isClosed_of_maximal_irreducible hBc hW')
    have h1 := hB W' hW'
    rw [hW'n] at h1
    have h2 : topologicalKrullDim C ≤ topologicalKrullDim W' :=
      (Topology.IsEmbedding.inclusion hCW').isInducing.topologicalKrullDim_le
    rw [hCn, hW'n] at h2
    have h1' : natTrdegResidueField k Y π w' + 2 = nY := by exact_mod_cast h1
    have h2' : nC ≤ natTrdegResidueField k Y π w' := by exact_mod_cast h2
    omega
  -- `C` meets `V(I_f)`
  obtain ⟨y, hy⟩ := hamp C hC.1.1 hCc (by rw [hCn]; exact_mod_cast (by omega : 1 ≤ nC))
  obtain ⟨W, hW, -⟩ := exists_maximal_irreducible_of_subset (isIrreducible_singleton (x := y))
    (Set.singleton_subset_iff.2 hy)
  have hWc : IsClosed W := isClosed_of_maximal_irreducible (hCc.inter If.support.isClosed) hW
  obtain ⟨x, hxW, hWn⟩ := exists_natTrdeg_of_isIrreducible_isClosed π hW.1.1 hWc
  set nW := natTrdegResidueField k Y π x
  have hW1 : nW + 1 = nC := by
    have h := dim_component_cartier_aux π If hf C hC.1.1 hCc hCf W hW
    rw [hWn, hCn] at h
    exact_mod_cast h
  have hWB : W ⊆ (If.support : Set Y) ∩ Ig.support := fun z hz ↦
    ⟨(hW.1.2 hz).2, hC.1.2 (hW.1.2 hz).1⟩
  obtain ⟨W', hW', hWW'⟩ := exists_maximal_irreducible_of_subset hW.1.1 hWB
  obtain ⟨x', hxW', hW'n⟩ := exists_natTrdeg_of_isIrreducible_isClosed π hW'.1.1
    (isClosed_of_maximal_irreducible hBc hW')
  have hW'1 : natTrdegResidueField k Y π x' + 2 = nY := by
    have h := hB W' hW'
    rw [hW'n] at h
    exact_mod_cast h
  have hxx' : x = x' := by
    refine eq_of_subset_of_closure_dim_eq π ?_ ?_
    · rw [specializes_iff_mem_closure, hxW']
      exact hWW' (hxW ▸ subset_closure (Set.mem_singleton x))
    · rw [topologicalKrullDim_closure_eq_natTrdeg π, topologicalKrullDim_closure_eq_natTrdeg π]
      norm_cast
      omega
  have hxmem : x ∈ W := hxW ▸ subset_closure (Set.mem_singleton x)
  refine ⟨x, (hW.1.2 hxmem).1, (hW.1.2 hxmem).2, ?_, ?_⟩
  · rw [hxx', hxW']
    exact hW'
  · have h := dim_stalk_add_aux π x
    rw [topologicalKrullDim_closure_eq_natTrdeg π, hYn] at h
    have hnY : nY = 2 + nW := by omega
    rw [hnY] at h
    rw [eq_natCast_of_add_natCast_eq h]
    change ((2 + nW - nW : ℕ) : WithBot ℕ∞) = 2
    rw [Nat.add_sub_cancel]
    rfl

end KLOS

end
