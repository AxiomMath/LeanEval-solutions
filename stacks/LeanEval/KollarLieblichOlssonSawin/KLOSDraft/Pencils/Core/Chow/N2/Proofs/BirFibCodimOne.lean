module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.Defs

set_option maxSynthPendingDepth 3

/-!
# Birational fibres, step 3: few prime divisors miss a dense open
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2.BirFib

variable {k : Type u} [Field k]

/-- Only finitely many codimension-one points of an integral scheme of finite type over a field
lie outside a dense open `U`.  (The complement is a proper closed subset of the noetherian
irreducible space `X`, so it has finitely many irreducible components with generic points `z_i ≠
η`; a point `j` of the complement with `coheight j = 1` lies in some `closure {z_i}`, and the chain
`η < z_i ⩽ j` (reverse specialisation order) forces `j = z_i`.) -/
theorem finite_codimOne_not_mem_of_dense {X : Scheme.{u}} (gX : X ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType gX] [QuasiCompact gX] (U : X.Opens)
    (hU : Dense (U : Set X)) : {j : CodimOne X | j.1 ∉ U}.Finite := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace gX
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace X := inferInstance
  have hZc : IsClosed ((U : Set X)ᶜ) := U.isOpen.isClosed_compl
  obtain ⟨S, hSf, hSc, hSi, hZS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZc
  have hη : genericPoint X ∈ U := by
    obtain ⟨y, hy⟩ := hU.nonempty
    exact (genericPoint_specializes y).mem_open U.isOpen hy
  let g : Set X → X := fun t => if h : IsIrreducible t then h.genericPoint else genericPoint X
  have hg : ∀ t ∈ S, IsGenericPoint (g t) t := by
    intro t ht
    have h := hSi t ht
    simp only [g, dif_pos h]
    exact h.isGenericPoint_genericPoint_closure.trans (hSc t ht).closure_eq
  refine ((hSf.image g).preimage Subtype.val_injective.injOn).subset ?_
  intro j hj
  have hjZ : j.1 ∈ ⋃₀ S := hZS ▸ hj
  obtain ⟨t, ht, hjt⟩ := hjZ
  refine ⟨t, ht, ?_⟩
  have hz : closure {g t} = t := hg t ht
  have hzZ : g t ∈ (U : Set X)ᶜ := by
    rw [hZS]
    have h0 : g t ∈ closure {g t} := subset_closure rfl
    rw [hz] at h0
    exact ⟨t, ht, h0⟩
  have hne : g t ≠ genericPoint X := fun h => hzZ (h ▸ hη)
  have hjz : j.1 ≤ g t := by
    rw [Scheme.le_iff_specializes, specializes_iff_mem_closure, hz]; exact hjt
  have hle : g t ≤ genericPoint X := Scheme.le_iff_specializes.mpr (genericPoint_specializes _)
  have hzη : g t < genericPoint X := lt_of_le_not_ge hle fun h =>
    hne ((Scheme.le_iff_specializes.mp h).antisymm (Scheme.le_iff_specializes.mp hle)).eq
  by_contra hneq
  have hlt : j.1 < g t := lt_of_le_not_ge hjz fun h =>
    hneq ((Scheme.le_iff_specializes.mp h).antisymm (Scheme.le_iff_specializes.mp hjz)).eq.symm
  have h1 := Order.coheight_add_one_le hlt
  have h2 := Order.coheight_add_one_le hzη
  have h3 : coheight j.1 = 1 := j.2
  rw [h3] at h1
  have h4 : (1 : ℕ∞) ≤ coheight (g t) :=
    le_trans (by simpa using add_le_add_right (zero_le (coheight (genericPoint X))) 1) h2
  have : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add h4 le_rfl).trans h1
  norm_num at this

end KLOS.Chow.N2.BirFib
