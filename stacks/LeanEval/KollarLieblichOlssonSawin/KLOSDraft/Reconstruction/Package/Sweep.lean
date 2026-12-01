module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.GoodPairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiTuple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.SupportLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.BertiniApply

set_option maxSynthPendingDepth 3

/-!
# The open set of definable lines (KLOS 3.3.13)

`goodLines` = lines `⟨f, g⟩` spanned by a good pair.  Definable by `Koszul` + 3.3.10, open by
`GoodPairs` (a union of `GL₂(κ)`-translates of the open set of good pairs), nonempty and sweeping
out every geometrically reduced member by Bertini (EF-13, `KLOS.bertini_geometricallyReduced`
applied to `Z = X` and to `Z = Z(f)`, with the immersion of `VeryAmpleModel`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- The lines spanned by good pairs. -/
def SheafModel.goodLines (Mo : SheafModel S E) : Set (Submodule κ (L κ E)) :=
  {l | ∃ f g, Mo.IsGoodPair f g ∧ l = Submodule.span κ {f, g}}

theorem SheafModel.finrank_of_mem_goodLines (Mo : SheafModel S E) {l} (hl : l ∈ Mo.goodLines) :
    Module.finrank κ l = 2 := by
  obtain ⟨f, g, hfg, rfl⟩ := hl
  have h := hfg.1
  have := finrank_span_eq_card h
  rw [show ({f, g} : Set (L κ E)) = Set.range ![f, g] by
    ext x; simp [Fin.exists_fin_two, or_comm, eq_comm]]
  simpa using this

/-- A common zero of `f` and `g` is a zero of every member of the pencil (the zero locus of a
section is `{x | s_x ∈ 𝔪_x ⬝ M_x}`, which is closed under `Γ(X,⊤)`-linear combinations). -/
theorem SheafModel.baseSupport_subset_baseLocus (Mo : SheafModel S E) (f g : L κ E) :
    Mo.baseSupport f g ⊆ baseLocus κ (Submodule.span κ {f, g}) := by
  intro x hx h hh h0
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hh
  have hne : (a • f + b • g : L κ E) ≠ 0 := h0
  rw [← Mo.support_eq _ hne]
  have := support_add_smul_subset Mo.M (Mo.e f) (Mo.e g) (S.alg κ a) (S.alg κ b) hx
  rw [map_add, Mo.e_smul, Mo.e_smul]
  exact this

/-- 3.3.13 (1), definability. -/
theorem SheafModel.isDefinable_of_mem_goodLines [CharZero κ] (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) {l} (hl : l ∈ Mo.goodLines) :
    IsDefinable κ E l := by
  obtain ⟨f, g, hfg, rfl⟩ := hl
  rw [isDefinable_iff_baseLocus]
  intro h hh
  by_cases h0 : h = 0
  · rw [h0]; exact Submodule.zero_mem _
  · exact Mo.mem_span_of_baseSupport hnorm hdim hfg h
      (Or.inr ((Mo.baseSupport_subset_baseLocus f g).trans (hh.resolve_left h0)))

/-- N3.3.a (c): the set of good lines is open. -/
theorem SheafModel.isOpenLines_goodLines [CharZero κ] (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : SheafModel S E) :
    IsOpenLines (Mo.goodLines) := by
  classical
  have hG := Mo.isZariskiOpen_goodPairs hnorm hdim
  haveI : FiniteDimensional κ (L κ E × L κ E) := finiteDimensional_of_isZariskiOpen hG
  haveI : FiniteDimensional κ (L κ E) := by
    exact Module.Finite.of_surjective (LinearMap.fst κ (L κ E) (L κ E))
      (LinearMap.fst_surjective)
  have hA := lines_eq_iUnion (k := κ) {q : L κ E × L κ E | Mo.IsGoodPair q.1 q.2}
    (fun q hq => hq.1)
  have hA' : {p : L κ E × L κ E | LinearIndependent κ ![p.1, p.2] ∧
      Submodule.span κ {p.1, p.2} ∈ Mo.goodLines} =
      {p : L κ E × L κ E | LinearIndependent κ ![p.1, p.2] ∧
      ∃ q ∈ {q : L κ E × L κ E | Mo.IsGoodPair q.1 q.2},
        Submodule.span κ {p.1, p.2} = Submodule.span κ {q.1, q.2}} := by
    ext p
    simp only [Set.mem_setOf_eq, SheafModel.goodLines, Prod.exists]
  show IsZariskiOpen (k := κ) {p : L κ E × L κ E | LinearIndependent κ ![p.1, p.2] ∧
      Submodule.span κ {p.1, p.2} ∈ Mo.goodLines}
  rw [hA', hA]
  exact IsZariskiOpen.iUnion fun m => IsZariskiOpen.preimage_linear _ hG

/-- 3.3.13 (3) (Bertini for `Z = X`): general sections are geometrically reduced. -/
theorem VeryAmpleModel.exists_open_reduced [Infinite κ] (Mo : VeryAmpleModel S E) :
    ∃ U : Set (L κ E), IsZariskiOpen (k := κ) U ∧ U.Nonempty ∧
      ∀ f ∈ U, Mo.toSheafModel.IsReducedMember f :=
  Mo.exists_open_reduced'

/-- 3.3.13 (2) (Bertini for `Z = Z(f)`, then openness of good pairs): for a geometrically reduced
`f`, general `g` give a good pair. -/
theorem VeryAmpleModel.exists_open_good [CharZero κ] (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : VeryAmpleModel S E) {f : L κ E}
    (hf : Mo.toSheafModel.IsReducedMember f) :
    ∃ U : Set (L κ E), IsZariskiOpen (k := κ) U ∧ U.Nonempty ∧
      ∀ g ∈ U, Mo.toSheafModel.IsGoodPair f g :=
  Mo.exists_open_good' hnorm hdim hf

/-- 3.3.13 (2): every geometrically reduced member lies in the sweep of the good lines. -/
theorem VeryAmpleModel.inSweep_of_isReducedMember [CharZero κ] (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : VeryAmpleModel S E) {f : L κ E}
    (hf : Mo.toSheafModel.IsReducedMember f) :
    InSweep κ Mo.toSheafModel.goodLines f := by
  obtain ⟨U, -, ⟨g, hg⟩, hU⟩ := Mo.exists_open_good hnorm hdim hf
  exact ⟨hf.1, _, ⟨f, g, hU g hg, rfl⟩, Submodule.subset_span (by simp)⟩

/-- 3.3.13 (1): the set of good lines is nonempty. -/
theorem VeryAmpleModel.goodLines_nonempty [CharZero κ] (hnorm : IsNormalScheme X)
    (hdim : 2 ≤ topologicalKrullDim X) (Mo : VeryAmpleModel S E) :
    Mo.toSheafModel.goodLines.Nonempty := by
  obtain ⟨U, -, ⟨f, hf⟩, hU⟩ := Mo.exists_open_reduced
  obtain ⟨V, -, ⟨g, hg⟩, hV⟩ := Mo.exists_open_good hnorm hdim (hU f hf)
  exact ⟨_, f, g, hV g hg, rfl⟩

end KLOS

end
