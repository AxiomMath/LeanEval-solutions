module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.PairPerturb
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.CodimOne
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.RatioExists
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.Density
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.VanishAt
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.ImageDimOfRatio

set_option maxSynthPendingDepth 3

/-!
# A good three-dimensional subsystem (helper for `exists_irreducible_member`)

For a mobile system `V` with `ImageDimGE 2 V` and a nonzero polynomial `G` on `V` there is a
three-dimensional mobile subsystem `V₃ ≤ V` with `ImageDimGE 2 V₃` containing a member on which
`G` does not vanish (book 10.1.14, "general projection to `ℙ²`").

Proof: keep the denominator `t` of the witnessing triple `(t, s₁, s₂)` and move the numerator `s₁`
along a line to a vector `b` with `G(b) ≠ 0` avoiding the finitely many codimension-one points of
`Z(t)` (so that `span {t, b}` is already mobile); algebraic independence of the ratios is lost at
most once along a line (`algebraicIndependent_pair_perturb`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Red

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

/-- **R1** (general three-dimensional subsystem). -/
theorem exists_good_subspace [Infinite k] [IsIntegral X] [IsProper f]
    (V : LinSys f L) [FiniteDimensional k V] (hV : IsMobile V) (hdim : ImageDimGE 2 V)
    (G : MvPolynomial (Fin (Module.finrank k V)) k) (hG : G ≠ 0) :
    ∃ V₃ : LinSys f L, V₃ ≤ V ∧ Module.finrank k V₃ = 3 ∧ IsMobile V₃ ∧ ImageDimGE 2 V₃ ∧
      ∃ (s : Stacks.Bertini.globalSections k f L) (hs : s ∈ V),
        s ∈ V₃ ∧ MvPolynomial.eval (coords (⟨s, hs⟩ : V)) G ≠ 0 := by
  classical
  letI := KLOS.functionFieldAlgebra f
  unfold ImageDimGE at hdim
  obtain ⟨t, htV, htη, U, hU, s, hsV, g, hg, hind⟩ := hdim
  let e0 : V := ⟨t, htV⟩
  let e1 : V := ⟨s 0, hsV 0⟩
  let e2 : V := ⟨s 1, hsV 1⟩
  set x : X.functionField := X.presheaf.germ U (genericPoint X) hU (g 0) with hxdef
  set y : X.functionField := X.presheaf.germ U (genericPoint X) hU (g 1) with hydef
  have hη : genericPoint X ∉ zeroLocus L (sec e0) := htη
  have hx : Jouanolou.IsRatio (L := L) (sec e0) (sec e1) x := ⟨U, hU, g 0, hg 0, rfl⟩
  have hy : Jouanolou.IsRatio (L := L) (sec e0) (sec e2) y := ⟨U, hU, g 1, hg 1, rfl⟩
  have hxy : AlgebraicIndependent k ![x, y] := by
    convert hind using 1
    funext i; fin_cases i <;> rfl
  haveI := Jouanolou.noetherianSpace_of_isProper (f := f)
  have hfin := finite_codimOne_zeroLocus (L := L) (sec e0) hη
  let Sb : Finset (KLOS.CodimOne X) := hfin.toFinset
  let W : KLOS.CodimOne X → Submodule k V := fun y => (vanishAt f (L := L) y.1).comap V.subtype
  have hW : ∀ y, W y ≠ ⊤ := by
    intro y hy
    obtain ⟨s', hs', hys'⟩ := hV y
    have : (⟨s', hs'⟩ : V) ∈ W y := by rw [hy]; trivial
    exact hys' ((mem_vanishAt_iff f y.1 s').1 this)
  let Q : V → Prop := fun b => ∃ x' : X.functionField,
    Jouanolou.IsRatio (L := L) (sec e0) (sec b) x' ∧ AlgebraicIndependent k ![x', y]
  have hQ : ∀ v : V, ∀ a b : k, a ≠ b → ¬ (¬ Q (e1 + a • v) ∧ ¬ Q (e1 + b • v)) := by
    intro v a b hab ⟨ha, hb⟩
    obtain ⟨w, hw⟩ := exists_isRatio hη (sec v)
    have hrat : ∀ c : k, Jouanolou.IsRatio (L := L) (sec e0) (sec (e1 + c • v))
        (x + algebraMap k X.functionField c * w) := fun c =>
      Jouanolou.IsRatio.add hx (Jouanolou.IsRatio.smul V c hw)
    exact algebraicIndependent_pair_perturb hxy hab
      (fun h => ha ⟨_, hrat a, h⟩) (fun h => hb ⟨_, hrat b, h⟩)
  obtain ⟨b, ⟨x', hbx, hbind⟩, hGb, hWb⟩ := exists_good_generic G hG Sb W hW Q e1 hQ
  let e : Fin 3 → V := ![e0, b, e2]
  have hli : LinearIndependent k e :=
    Jouanolou.linearIndependent_of_ratios V e (by simpa [e] using hη) x' y
      (by simpa [e] using hbx) (by simpa [e] using hy) hbind
  let v : Fin 3 → Stacks.Bertini.globalSections k f L := fun i => ((e i : V) : _)
  have hvli : LinearIndependent k v := hli.map' V.subtype (Submodule.ker_subtype V)
  let V₃ : LinSys f L := Submodule.span k (Set.range v)
  have hle : V₃ ≤ V := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact (e i).2)
  have h0 : (t : Stacks.Bertini.globalSections k f L) ∈ V₃ := Submodule.subset_span ⟨0, rfl⟩
  have h1 : ((b : V) : Stacks.Bertini.globalSections k f L) ∈ V₃ := Submodule.subset_span ⟨1, rfl⟩
  have h2 : ((e2 : V) : Stacks.Bertini.globalSections k f L) ∈ V₃ :=
    Submodule.subset_span ⟨2, rfl⟩
  refine ⟨V₃, hle, ?_, ?_, ?_, ⟨b.1, b.2, h1, ?_⟩⟩
  · rw [finrank_span_eq_card hvli]; simp
  · intro y'
    by_cases hy' : y'.1 ∈ zeroLocus L (sec e0)
    · have hmem : y' ∈ Sb := hfin.mem_toFinset.2 hy'
      have hnot : b ∉ W y' := hWb y' hmem
      refine ⟨_, h1, fun hz => hnot ?_⟩
      exact (mem_vanishAt_iff f y'.1 b.1).2 hz
    · exact ⟨_, h0, hy'⟩
  · exact imageDimGE_two_of_isRatio V₃ h0 h1 h2 hη hbx hy hbind
  · exact hGb

end KLOS.Bertini.Red

end
