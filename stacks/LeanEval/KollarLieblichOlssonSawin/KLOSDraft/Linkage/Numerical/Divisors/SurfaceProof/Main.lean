module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.DivData
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Build
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Transfer

set_option maxSynthPendingDepth 3

/-!
# C-8.9.6 (1) ⇒ (2), `d ≥ 2`: wiring from the complete-intersection surface
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem exists_isci_of_degEqAt_ge_two_aux (hX : NPVar X k f) (e : ℕ) (hd : 1 ≤ e)
    (hdX : topologicalKrullDim X = ((e + 1 + 1 : ℕ) : WithBot ℕ∞)) (H : CodimOne X)
    (hH : IsAmpleDiv (primeDiv H))
    (D₁ D₂ : CodimOne X) (B : Set X) (hB : IsCodimTwo B) (hsing : ∀ x, ¬ IsRegPt x → x ∈ B)
    (h : DegEqAt f (e + 1) H D₁ D₂) :
    ∃ a : X, IsHIsci (e + 1) H a ∧ Disjoint (closure {a}) B ∧
      ¬ closure {a} ⊆ closure {D₁.1} ∧ ¬ closure {a} ⊆ closure {D₂.1} ∧
      IsReducedInter a D₁.1 ∧ IsReducedInter a D₂.1 ∧
      KIsoPts f (closure {a} ∩ closure {D₁.1}) (closure {a} ∩ closure {D₂.1}) := by
  obtain ⟨L, hLinv, m, hm, hL⟩ := exists_hasDivClass hX hH
  haveI := hLinv
  let D : Fin 2 → CodimOne X := ![D₁, D₂]
  obtain ⟨Δ⟩ := exists_ciSurface hX e hd hdX H hH D B hB hsing L m hm hL
  haveI : IsIntegral Δ.I.subscheme := Δ.npvar.isIntegral
  haveI : IsLocallyNoetherian Δ.I.subscheme := Δ.npvar.isLocallyNoetherian
  haveI : IsProper (Δ.I.subschemeι ≫ f) := Δ.npvar.isProper
  haveI : IsReduced Δ.I.subscheme := inferInstance
  obtain ⟨Q⟩ := Δ.exists_divData hX hH m hm hL hd hdX
  haveI := Q.invLS
  obtain ⟨N, hN, hdeg⟩ := Q.degree_eq
  have hdeg' : ∀ i j, cycleDegree k (Δ.I.subschemeι ≫ f) Q.LS (Δ.c i) = cycleDegree k (Δ.I.subschemeι ≫ f) Q.LS (Δ.c j) := by
    intro i j
    have hdd : degree k f (e + 1) L (D i) = degree k f (e + 1) L (D j) := by
      have h' := h L m hm hL
      fin_cases i <;> fin_cases j <;> simp [D] <;> first | exact h' | exact h'.symm
    rw [hdeg i, hdeg j, hdd]
  have hrange_hc : ∀ i, ¬ closure {Δ.c i} ⊆ (∅ : Set Δ.I.subscheme) := fun i hsub =>
    by simpa using hsub (subset_closure rfl)
  obtain ⟨G, -, hGs, hpr, hred, hiso, hSg, -⟩ := exists_G_of_eq_curve_degree
    Δ.npvar Δ.dim_eq Δ.c Δ.height_c Q.HS Q.ampleHS Q.LS 1 le_rfl Q.classLS hdeg'
    (Δ.I.subschemeι ⁻¹' B) Δ.finite_B ∅ isClosed_empty hrange_hc
  obtain ⟨D', hD'sim, hD'cap⟩ := Q.liftDiv G hGs
  have hinj : Function.Injective Δ.I.subschemeι := Δ.I.subschemeι.isClosedEmbedding.injective
  have hGh : height G.1 = 1 := by
    have hdS : topologicalKrullDim Δ.I.subscheme = ((1 + 1 : ℕ) : WithBot ℕ∞) := Δ.dim_eq
    have := height_eq_of_coheight_eq_one Δ.npvar 1 hdS G.1 G.2
    simpa using this
  have hcl : closure {Δ.I.subschemeι G.1} = Δ.I.subschemeι '' closure {G.1} := closure_singleton_map_closedImm Δ.I.subschemeι G.1
  have hcap : ∀ i, closure {Δ.I.subschemeι G.1} ∩ closure {(D i).1} =
      Δ.I.subschemeι '' (closure {Δ.c i} ∩ closure {G.1}) := by
    intro i
    rw [hcl, Set.image_inter hinj, Δ.image_c i]
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      obtain ⟨y, hy, rfl⟩ := hx1
      exact ⟨⟨⟨y, rfl⟩, hx2⟩, ⟨y, hy, rfl⟩⟩
    · rintro ⟨⟨-, hx2⟩, hx1⟩
      exact ⟨hx1, hx2⟩
  have hClosA : closure {Δ.I.subschemeι G.1} = closure {D'.1} ∩ ⋂ j, closure {(Δ.s j).1} := by
    rw [hcl, ← hD'cap, Δ.range_eq]
  have hnot : ∀ i, ¬ closure {Δ.I.subschemeι G.1} ⊆ closure {(D i).1} := by
    intro i hsub
    have h1 : Δ.I.subschemeι '' closure {G.1} ⊆ Δ.I.subschemeι '' closure {Δ.c i} := by
      rw [Δ.image_c i, ← hcl]
      exact fun x hx => ⟨hcl ▸ hx |> fun hx' => by
        obtain ⟨y, -, rfl⟩ := hx'
        exact ⟨y, rfl⟩, hsub hx⟩
    rw [Set.image_subset_image_iff hinj] at h1
    have := eq_of_closure_subset_of_height_eq_one h1 hGh (Δ.height_c i)
    exact hpr i (by rw [← this])
  have hD0 : D 0 = D₁ := rfl
  have hD1 : D 1 = D₂ := rfl
  have hredi : ∀ i, IsReducedInter (Δ.I.subschemeι G.1) (D i).1 := fun i =>
    isReducedInter_map Δ.I (Δ.inter_eq i) (isReducedInter_comm (hred i))
  refine ⟨Δ.I.subschemeι G.1, ⟨(height_map Δ.I.subschemeι G.1).trans hGh, Fin.cons D' Δ.s, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hD'sim
    · simpa using Δ.hs j
  · rw [hClosA]
    ext x
    simp [Set.mem_iInter, Fin.forall_fin_succ]
  · rw [hcl]
    refine Set.disjoint_left.mpr fun x hx hxB => ?_
    obtain ⟨y, hy, rfl⟩ := hx
    exact hSg y hxB hy
  · exact hD0 ▸ hnot 0
  · exact hD1 ▸ hnot 1
  · exact hD0 ▸ hredi 0
  · exact hD1 ▸ hredi 1
  · have key := kIsoPts_map Δ.I.subschemeι f (hiso 0 1)
    have h0 := hcap 0
    have h1 := hcap 1
    rw [hD0] at h0
    rw [hD1] at h1
    rw [h0, h1]
    exact key

end KLOS

end
