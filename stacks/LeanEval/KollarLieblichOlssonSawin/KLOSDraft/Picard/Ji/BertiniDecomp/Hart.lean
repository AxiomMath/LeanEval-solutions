module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Conn.Hartshorne
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Top
public import StacksFrontier.AlgebraicGeometry.Divisors.ClosedSubschemeDimensionDrop

set_option maxSynthPendingDepth 3

/-!
# Set-level form of Hartshorne's connectedness theorem for the zero locus of an ample section
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji.Hart

/-- Over an algebraically closed field, on an irreducible proper `Y` of dimension `m ≥ 2` with an
ample `L`, if `Z(s)` has dimension `m - 1`, then removing a closed `T ⊆ Z(s)` of dimension
`< m - 2` leaves a connected set (`hartshorne_ample_section` with `c = m`). -/
theorem connected_of_hartshorne {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) [IsProper g] [IrreducibleSpace Y] {L : Y.Modules}
    [IsInvertibleModule Y L] (hL : Scheme.Modules.IsAmple Y L) (s : Γ(L, ⊤)) {m : ℕ}
    (hm : 2 ≤ m) (hdimY : topologicalKrullDim Y = (m : WithBot ℕ∞))
    (hZ : topologicalKrullDim (zeroLocus L s) = ((m - 1 : ℕ) : WithBot ℕ∞)) :
    ∀ T : Set Y, IsClosed T → T ⊆ zeroLocus L s →
      topologicalKrullDim T < ((m - 2 : ℕ) : WithBot ℕ∞) → IsConnected (zeroLocus L s \ T) := by
  intro T hTcl hTZ hTdim
  set Zs := zeroSchemeOfSection Y L s with hZs
  set ι := Zs.subschemeι with hι
  have hrange : Set.range ι.base = zeroLocus L s := by
    unfold zeroLocus
    exact Scheme.IdealSheafData.range_subschemeι Zs
  have hsubdim : topologicalKrullDim Zs.subscheme = ((m - 1 : ℕ) : WithBot ℕ∞) := by
    rw [Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion ι, hrange]
    exact hZ
  have hequi : ∀ C ∈ irreducibleComponents Y, topologicalKrullDim C = (m : WithBot ℕ∞) := by
    intro C hC
    have : C = Set.univ := by
      have hirr : IsIrreducible (Set.univ : Set Y) := IrreducibleSpace.isIrreducible_univ Y
      exact hC.eq_of_le hirr (Set.subset_univ C)
    rw [this, (Homeomorph.Set.univ Y).isHomeomorph.topologicalKrullDim_eq, hdimY]
  have hZ' : topologicalKrullDim Zs.subscheme + 1 = (m : WithBot ℕ∞) := by
    rw [hsubdim]
    exact_mod_cast (show m - 1 + 1 = m by omega)
  have hY : IsConnectedInDim Y m := by
    intro T' hT' hdim'
    have hne : (T'ᶜ).Nonempty := by
      rw [Set.nonempty_compl]
      rintro rfl
      rw [(Homeomorph.Set.univ Y).isHomeomorph.topologicalKrullDim_eq, hdimY] at hdim'
      exact lt_irrefl _ hdim'
    exact isConnected_iff_connectedSpace.1
      (Top.isIrreducible_of_isOpen hT'.isOpen_compl hne).isConnected
  have H := hartshorne_ample_section g hL s hm (c := m) (by omega) hequi hZ' hY
  set Tsub : Set Zs.subscheme := ι ⁻¹' T with hTsub
  have hTsubcl : IsClosed Tsub := hTcl.preimage ι.continuous
  have hdimTsub : topologicalKrullDim Tsub = topologicalKrullDim T := by
    have hemb : Topology.IsEmbedding (T.restrictPreimage ι.base) :=
      ι.isClosedEmbedding.isEmbedding.restrictPreimage T
    have hsurj : Function.Surjective (T.restrictPreimage ι.base) := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ : y ∈ Set.range ι.base := hrange ▸ hTZ hy
      exact ⟨⟨x, by simpa [hTsub, hx] using hy⟩, Subtype.ext hx⟩
    exact (isHomeomorph_iff_isEmbedding_surjective.2 ⟨hemb, hsurj⟩).topologicalKrullDim_eq
  have hmin : min (m - 1) (m - 2) = m - 2 := by omega
  have hc := isConnected_iff_connectedSpace.2
    (H Tsub hTsubcl (by rw [hdimTsub, hmin]; exact hTdim))
  have himg := hc.image ι.base ι.continuous.continuousOn
  convert himg using 1
  ext y
  constructor
  · rintro ⟨hyZ, hyT⟩
    obtain ⟨x, hx⟩ : y ∈ Set.range ι.base := hrange ▸ hyZ
    exact ⟨x, by simpa [hTsub, hx] using hyT, hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hrange ▸ ⟨x, rfl⟩, hx⟩

end KLOS.Ji.Hart

end
