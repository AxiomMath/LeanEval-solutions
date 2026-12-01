module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.FibreCartier
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Unique
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.TPencil

set_option maxSynthPendingDepth 3

/-!
# `qCartierPencil_of_generalPosition` (book 6.4.8), proof (cluster P-deg)

A pencil in general position for the non-`ℚ`-Cartier centres has `ℚ`-Cartier fibres: the fibre
divisor is Cartier off the base locus (`isCartierAt_fibreDiv`), so its non-`ℚ`-Cartier locus lies
in the base locus; no non-`ℚ`-Cartier centre has closure inside the base locus by general position.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pdeg

variable {X : Scheme.{u}}

theorem maximal_of_isGenericPointOfComponent {S : Set X} (hS : IsClosed S) {x : X}
    (hx : IsGenericPointOfComponent S x) :
    Maximal (fun T : Set X => IsIrreducible T ∧ T ⊆ S) (closure {x}) := by
  refine ⟨⟨isIrreducible_singleton.closure, closure_minimal (Set.singleton_subset_iff.2 hx.1) hS⟩,
    ?_⟩
  rintro T ⟨hT, hTS⟩ hle
  have hxT : x ∈ T := hle (subset_closure rfl)
  have hgen := hT.isGenericPoint_genericPoint_closure
  have hclT : closure T = closure {hT.genericPoint} := hgen.def.symm
  have ht : hT.genericPoint ∈ S := hS.closure_subset_iff.2 hTS (by rw [hclT]; exact subset_closure rfl)
  have htx : hT.genericPoint ⤳ x := specializes_iff_mem_closure.2 (by
    rw [← hclT]; exact subset_closure hxT)
  have hxt := hx.2 _ ht htx
  intro a ha
  have : a ∈ closure {hT.genericPoint} := by rw [← hclT]; exact subset_closure ha
  exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hxt))
    isClosed_closure this

variable [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem qCartierPencil_aux (hX : NPVar X k f) [IsProper f] (E : Finset X)
    (hE : ∀ D : Div X, D.IsFin → ∀ w : X,
      Maximal (fun S : Set X => IsIrreducible S ∧
        S ⊆ {x | ¬ ∃ m : ℕ, 0 < m ∧ IsCartierAt (m • D) x}) (closure {w}) → w ∈ E)
    (𝒟 : Set (Set (CodimOne X))) (h𝒟 : IsAlgTPencil f 𝒟) (B : Set X) (hB : IsTPencilWith 𝒟 B)
    (hGP : ∀ e ∈ E, InGeneralPosition 𝒟 B e) : IsQCartierPencil f 𝒟 := by
  haveI : IsNoetherian X := isNoetherian_of_isProjectiveHom hX.proj
  letI := functionFieldAlgebra f
  obtain ⟨F, hF, rfl⟩ := (isAlgTPencil_iff 𝒟).1 h𝒟
  obtain ⟨F', -, hF'p, hF'rc, -, hT⟩ := exists_isRelClosed hX F hF
  have hB' : IsTPencilWith (pTPencil f F') B := hT ▸ hB
  have hBeq : B = pBase f F' :=
    HP647.IsTPencilWith.base_unique (HP647.IsTPencilWith.infinite hX hB') hB'
      (isTPencilWith_pTPencil hX F' hF'p)
  subst hBeq
  refine ⟨F', hF'p, hF'rc, hT.symm, fun y hy => ?_⟩
  have hD : (fibreDiv F' y).IsFin :=
    (finite_pComponents hX F' hF'p hy).subset fun y' hy' =>
      by
        by_contra h
        apply hy'
        unfold fibreDiv
        rw [if_neg]
        exact fun hc => h ⟨hc.1, hc.2⟩
  refine isQCartier_of_nonQCartierLocus_subset hD (B := pBase f F') ?_ ?_
  · intro x hx
    by_contra hxB
    exact hx 1 one_pos (by rw [one_smul]; exact isCartierAt_fibreDiv hX F' hF'p hy hxB)
  · rintro x ⟨D2, hD2, hgen⟩ hcl
    have hclosed : IsClosed (nonQCartierLocus D2) := by
      have := (isOpen_qCartierLocus hD2).isClosed_compl
      convert this using 1
      ext z
      simp [nonQCartierLocus]
    have hmax := maximal_of_isGenericPointOfComponent hclosed hgen
    have hset : {x | ¬ ∃ m : ℕ, 0 < m ∧ IsCartierAt (m • D2) x} = nonQCartierLocus D2 := by
      ext z
      simp [nonQCartierLocus]
    have hxE : x ∈ E := hE D2 hD2 x (by rw [hset]; exact hmax)
    obtain ⟨w, hxw, hwx, hwne1, hwne2⟩ := (hGP x hxE).2 x ⟨subset_closure rfl, hcl (subset_closure rfl)⟩
    exact hwne1 ((hwx.antisymm hxw).eq)

end KLOS.Pdeg

end
