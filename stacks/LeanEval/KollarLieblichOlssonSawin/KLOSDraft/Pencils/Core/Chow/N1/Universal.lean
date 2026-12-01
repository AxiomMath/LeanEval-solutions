module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Rows
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Geometry

set_option maxSynthPendingDepth 3

/-!
# N1.4: the universal family over the chart `𝔸^{Fr π}` and its fibres
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N1

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem dim_image_embedding {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {g : α → β}
    (hg : Topology.IsEmbedding g) (T : Set α) :
    topologicalKrullDim (g '' T : Set β) = topologicalKrullDim T :=
  ((hg.homeomorphImage T).isHomeomorph.topologicalKrullDim_eq).symm

namespace SectionCalculus

variable (sc : SectionCalculus f)

/-- The coordinate ring of the chart `π`. -/
abbrev Coord (π : Finset (Fin sc.M)) : Type u := MvPolynomial (Fr π) k

/-- The universal family `W ⊆ X ×_k 𝔸^{Fr π}`: common vanishing locus of the universal rows. -/
def univW (π : Finset (Fin sc.M)) : Set (XA f (sc.Coord π)) :=
  sc.rowsBs (sc.Coord π) π MvPolynomial.X

/-- The fibre of `univW` over a prime `s`, as the image of the base locus of the specialised rows
on `X_{κ(s)}`. -/
theorem univW_inter_fibre (π : Finset (Fin sc.M)) (s : PrimeSpectrum (sc.Coord π)) :
    sc.univW π ∩ fibreOver f (specOver k (sc.Coord π)) (show ↥(Spec (CommRingCat.of
        (sc.Coord π))) from s) =
      xmap f (resHom (k := k) (sc.Coord π) s) ''
        sc.rowsBs (kappa (sc.Coord π) s) π (fun x => resHom (k := k) (sc.Coord π) s
          (MvPolynomial.X x)) := by
  obtain ⟨-, hrange, -⟩ := xmap_res_fibre f (sc.Coord π) s
  ext w
  constructor
  · rintro ⟨hwW, hwF⟩
    rw [← hrange] at hwF
    obtain ⟨w', rfl⟩ := hwF
    exact ⟨w', (sc.mem_rowsBs_map _ π MvPolynomial.X w').2 hwW, rfl⟩
  · rintro ⟨w', hw', rfl⟩
    refine ⟨(sc.mem_rowsBs_map _ π MvPolynomial.X w').1 hw', ?_⟩
    rw [← hrange]
    exact ⟨w', rfl⟩

/-- **(F1) `dim_fibre_le`**: the fibres of `univW` have dimension `≤ d`. -/
theorem dim_univW_fibre_le [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (π : Finset (Fin sc.M)) (hπ : π.Nonempty)
    (s : PrimeSpectrum (sc.Coord π)) :
    topologicalKrullDim (sc.univW π ∩ fibreOver f (specOver k (sc.Coord π)) (show ↥(Spec
        (CommRingCat.of (sc.Coord π))) from s) : Set _) ≤ d := by
  rw [sc.univW_inter_fibre π s, dim_image_embedding (xmap_res_fibre f (sc.Coord π) s).1]
  refine dim_closed_ne_univ_le hX d hdX _ _ (sc.isClosed_rowsBs _ _ _) ?_
  intro huniv
  obtain ⟨p, hp⟩ := hπ
  have hsub : sc.rowsBs (kappa (sc.Coord π) s) π (fun x => resHom (k := k) (sc.Coord π) s
      (MvPolynomial.X x)) ⊆ sc.Bs _ (row π (fun x => resHom (k := k) (sc.Coord π) s
      (MvPolynomial.X x)) ⟨p, hp⟩) := fun w hw => Set.mem_iInter.1 hw ⟨p, hp⟩
  refine sc.bs_ne_univ _ _ ?_ (Set.eq_univ_of_univ_subset (huniv ▸ hsub))
  intro h0
  have h2 := congrFun h0 p
  have h1 := row_pivot π (fun x => resHom (k := k) (sc.Coord π) s (MvPolynomial.X x))
    ⟨p, hp⟩ ⟨p, hp⟩
  simp only [if_true] at h1
  rw [Pi.zero_apply] at h2
  rw [h1] at h2
  exact one_ne_zero h2

end SectionCalculus

end KLOS.Chow.N1

end
