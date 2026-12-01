module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Misc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Affine
public import StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Node N5a: closed points in intersections of members of a net

For an ample base-point-free net `V` (a `3`-dimensional linear system) on a proper `k`-scheme, a
point lying in the intersection of two independent members' zero loci is closed.  The argument
chooses a complementary section `τ`, shows non-vanishing of a linear combination forces
non-vanishing of one of `σ, σ', τ`, and uses an affine neighbourhood of the point
(`Affine.isClosed_singleton_of_closure_subset`).

## Main results
* `KLOS.Bertini.Jouanolou.N5a.universallyClosed_toSpecΓ` : `X → Spec Γ(X, ⊤)` is universally
  closed for `X` proper.
* `KLOS.Bertini.Jouanolou.N5a.exists_basis_complement` : extend an independent pair to a basis.
* `KLOS.Bertini.Jouanolou.N5a.notMem_nonvanishing_of_combination` : non-vanishing of a combination.
* `KLOS.Bertini.Jouanolou.N5a.isClosed_singleton_of_mem_locus_inter` : points of
  `Z(σ) ∩ Z(σ')` are closed.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Jouanolou.N5a

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

theorem universallyClosed_toSpecΓ [IsProper f] : UniversallyClosed X.toSpecΓ := by
  have h := Scheme.toSpecΓ_naturality f
  haveI : UniversallyClosed (f ≫ (Spec (.of k)).toSpecΓ) := inferInstance
  rw [h] at this
  exact UniversallyClosed.of_comp_of_isSeparated X.toSpecΓ (Spec.map f.appTop)

variable {L : X.Modules} [IsInvertibleModule X L]

theorem exists_basis_complement (V : LinSys f L) [FiniteDimensional k V]
    (hrank : Module.finrank k V = 3) (σ σ' : V) (hind : LinearIndependent k ![σ, σ']) :
    ∃ τ : V, ∀ s : V, ∃ a b c : k, s = a • σ + b • σ' + c • τ := by
  obtain ⟨τ, hτ⟩ := exists_linearIndependent_cons_of_lt_finrank hind (by rw [hrank]; norm_num)
  refine ⟨τ, fun s => ?_⟩
  have hspan := hτ.span_eq_top_of_card_eq_finrank' (by simp [hrank])
  have hs : s ∈ Submodule.span k (Set.range (Fin.cons τ ![σ, σ'] : Fin 3 → V)) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hs
  refine ⟨c 1, c 2, c 0, ?_⟩
  rw [← hc, Fin.sum_univ_three]
  simp
  abel

theorem nonvanishing_combination (r r' r'' : Γ(X, ⊤)) (σ σ' τ : Γ(L, ⊤)) (y : X)
    (hy : y ∈ nonvanishingLocus L (r • σ + r' • σ' + r'' • τ)) :
    y ∈ nonvanishingLocus L σ ∨ y ∈ nonvanishingLocus L σ' ∨ y ∈ nonvanishingLocus L τ := by
  rcases nonvanishingLocus_add_subset L _ _ hy with h1 | h1
  · rcases nonvanishingLocus_add_subset L _ _ h1 with h2 | h2
    · exact Or.inl (nonvanishingLocus_smul_subset L _ _ h2)
    · exact Or.inr (Or.inl (nonvanishingLocus_smul_subset L _ _ h2))
  · exact Or.inr (Or.inr (nonvanishingLocus_smul_subset L _ _ h1))

theorem notMem_nonvanishing_of_combination (V : LinSys f L) (σ σ' τ : V) (a b c : k) (y : X)
    (hy : y ∈ nonvanishingLocus L (sec (a • σ + b • σ' + c • τ))) :
    y ∈ nonvanishingLocus L (sec σ) ∨ y ∈ nonvanishingLocus L (sec σ') ∨
      y ∈ nonvanishingLocus L (sec τ) :=
  nonvanishing_combination (Stacks.Bertini.baseRingHom k f a) (Stacks.Bertini.baseRingHom k f b)
    (Stacks.Bertini.baseRingHom k f c) (sec σ) (sec σ') (sec τ) y hy

theorem isClosed_singleton_of_mem_locus_inter [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (V : LinSys f L) [FiniteDimensional k V]
    (hV : IsBaseFree V) (hrank : Module.finrank k V = 3) (σ σ' : V)
    (hind : LinearIndependent k ![σ, σ']) {x : X} (hx : x ∈ locus σ ∩ locus σ') :
    IsClosed ({x} : Set X) := by
  obtain ⟨τ, hτ⟩ := exists_basis_complement V hrank σ σ' hind
  have hτ' : ∀ y, y ∈ locus σ ∩ locus σ' → y ∈ nonvanishingLocus L (sec τ) := by
    rintro y ⟨hy1, hy2⟩
    obtain ⟨s, hsV, hys⟩ := hV y
    obtain ⟨a, b, c, habc⟩ := hτ ⟨s, hsV⟩
    have hys' : y ∈ nonvanishingLocus L (sec (a • σ + b • σ' + c • τ)) := by
      rw [← habc]
      by_contra hn
      exact hys ((Misc.mem_zeroLocus_iff' _ _).mpr hn)
    rcases notMem_nonvanishing_of_combination V σ σ' τ a b c y hys' with h | h | h
    · exact absurd h ((Misc.mem_zeroLocus_iff' _ _).mp hy1)
    · exact absurd h ((Misc.mem_zeroLocus_iff' _ _).mp hy2)
    · exact h
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    ‹IsInvertibleModule X L›
  have hUaff := Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple L
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL) (universallyClosed_toSpecΓ (f := f)) (sec τ)
  refine Affine.isClosed_singleton_of_closure_subset (f := f) hUaff x ?_
  have hcl : closure ({x} : Set X) ⊆ locus σ ∩ locus σ' :=
    closure_minimal (by simpa using hx) ((Ratio.isClosed_zeroLocus _).inter (Ratio.isClosed_zeroLocus _))
  intro y hy
  exact hτ' y (hcl hy)

end KLOS.Bertini.Jouanolou.N5a
end
