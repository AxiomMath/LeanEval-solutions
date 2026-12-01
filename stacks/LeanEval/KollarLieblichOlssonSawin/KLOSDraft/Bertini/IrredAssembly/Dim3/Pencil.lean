module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Dim3.Field
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Dim3.Krull
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Dim3.Contract

set_option maxSynthPendingDepth 3

/-!
# Irreducible members of a pencil through a general point, on a variety of any dimension (dim3)

The surface argument of `Jouanolou.pencil_irreducible` generalised: `k(τ)` is algebraically closed
in `K(X)` for general `(a,b)` (`Dim3.Field`), so all but finitely many members of the pencil are
irreducible off the base locus (`pencil_spread`); a component of such a member contained in the
base locus would be a codimension-one point of `Z(e₁ - a e₀) ∩ Z(e₂ - b e₀)` (`Dim3.Krull`), which
does not exist for general `(a,b)` (`Dim3.Contract`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Dim3

open KLOS.Bertini.Jouanolou

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- Irreducibility of `Z(σ'')` from irreducibility off `Z(σ)` and absence of common
codimension-one points. -/
theorem isIrreducible_locus_of_off_general [IsIntegral X] [IsProper f]
    (V : LinSys f L) (σ σ'' : V) (hσ'' : genericPoint X ∉ zeroLocus L (sec σ''))
    (hcontra : ¬ ∃ z : KLOS.CodimOne X, z.1 ∈ locus σ ∧ z.1 ∈ locus σ'')
    (h : IsIrreducible (locus σ'' \ locus σ)) : IsIrreducible (locus σ'') := by
  haveI := noetherianSpace_of_isProper (f := f)
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hclosed : IsClosed (locus σ'') := isClosed_zeroLocus _
  have hopen : IsOpen ((locus σ)ᶜ) := (isClosed_zeroLocus _).isOpen_compl
  refine isIrreducible_of_inter_isOpen hclosed hopen
    (by simpa [Set.diff_eq, Set.inter_comm] using h) ?_
  intro C hCsub hCcl hCirr hCmax
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hCσ : C ⊆ locus σ := by
    intro x hx
    by_contra hxσ
    exact (Set.eq_empty_iff_forall_notMem.mp hne) x ⟨hx, hxσ⟩
  obtain ⟨z, hz⟩ := exists_codimOne_mem_of_isMaximalIrreducible (sec σ'') hσ'' C hCsub hCirr hCmax
  exact hcontra ⟨z, hCσ hz, hCsub hz⟩

/-- Membership in the zero loci is closed under the linear combination `σ'' + c σ`. -/
theorem mem_locus_of_mem_locus_add (V : LinSys f L) (σ σ'' : V) (c : k) (z : X)
    (h1 : z ∈ locus σ) (h2 : z ∈ locus σ'') : z ∈ locus (σ'' + c • σ) := by
  have h1' := (Red.mem_vanishAt_iff f z (σ : Stacks.Bertini.globalSections k f L)).2 h1
  have h2' := (Red.mem_vanishAt_iff f z (σ'' : Stacks.Bertini.globalSections k f L)).2 h2
  exact (Red.mem_vanishAt_iff f z _).1
    ((Red.vanishAt f (L := L) z).add_mem h2' ((Red.vanishAt f (L := L) z).smul_mem c h1'))

/-- **The pencil through a general point (any dimension).** -/
theorem pencil_irreducible_general [CharZero k] [IsAlgClosed k] [IsIntegral X] [IsProper f]
    (V : LinSys f L) [FiniteDimensional k V] (hmob : IsMobile V)
    (e : Module.Basis (Fin 3) k V) (hη : genericPoint X ∉ zeroLocus L (sec (e 0))) :
    letI := KLOS.functionFieldAlgebra f
    ∀ x y : X.functionField, IsRatio (L := L) (sec (e 0)) (sec (e 1)) x →
      IsRatio (L := L) (sec (e 0)) (sec (e 2)) y → AlgebraicIndependent k ![x, y] →
      ∃ d : MvPolynomial (Fin 2) k, d ≠ 0 ∧ ∀ a b : k, MvPolynomial.eval ![a, b] d ≠ 0 →
        ∃ S : Set k, S.Finite ∧ ∀ c : k, c ∉ S →
          IsIrreducible (locus ((e 2 - b • e 0) - c • (e 1 - a • e 0))) := by
  letI := KLOS.functionFieldAlgebra f
  haveI := noetherianSpace_of_isProper (f := f)
  intro x y hx hy hxy
  obtain ⟨d1, hd1, hd1good⟩ :=
    exists_pencil_algebraicClosure_eq_bot_of_fg (Chart.exists_finset_adjoin_eq_top (f := f)) x y hxy
  obtain ⟨G, hG, hGgood⟩ := exists_poly_no_contracted_divisor V hmob (fun i => e i)
    (by simpa [Set.range_comp] using e.span_eq) hη x y hx hy hxy
  refine ⟨d1 * G, mul_ne_zero hd1 hG, fun a b hab => ?_⟩
  rw [map_mul] at hab
  have hab1 := left_ne_zero_of_mul hab
  have hab2 := right_ne_zero_of_mul hab
  have htr := transcendental_pencil hxy a b
  set τ : X.functionField := (y - algebraMap k _ b) / (x - algebraMap k _ a) with hτ
  obtain ⟨inst1, inst2, hX⟩ := exists_ratFunc_algebra τ htr
  have hxa : x - algebraMap k X.functionField a ≠ 0 := by
    intro h
    rw [hτ, h, div_zero] at htr
    exact htr isAlgebraic_zero
  have hτeq : τ * (x - algebraMap k X.functionField a) = y - algebraMap k X.functionField b :=
    div_mul_cancel₀ _ hxa
  have hclosed : algebraicClosure (RatFunc k) X.functionField = ⊥ :=
    hd1good a b hab1 (by rw [hX]; exact hτeq)
  have hσr := isRatio_sub_smul V hη hx a
  have hσ'r := isRatio_sub_smul V hη hy b
  have hη1 := genericPoint_notMem_zeroLocus_of_isRatio hη hσr hxa
  have hratio := IsRatio.div hσr hσ'r hxa
  have key := pencil_spread (f := f) V (e 1 - a • e 0) (e 2 - b • e 0) hη1
  obtain ⟨S, hS, hc⟩ := key (by rw [hX]; exact hratio) hclosed
  refine ⟨S, hS, fun c hcS => ?_⟩
  have hτc : τ - algebraMap k X.functionField c ≠ 0 := by
    intro h
    apply htr
    rw [sub_eq_zero.mp h]
    exact isAlgebraic_algebraMap c
  have hσ''r := isRatio_sub_smul V hη1 hratio c
  have hη2 := genericPoint_notMem_zeroLocus_of_isRatio hη1 hσ''r hτc
  refine isIrreducible_locus_of_off_general V _ _ hη2 ?_ (hc c hcS)
  rintro ⟨z, hz1, hz2⟩
  apply hGgood a b hab2 z
  refine ⟨hz1, ?_⟩
  have := mem_locus_of_mem_locus_add V (e 1 - a • e 0) _ c z.1 hz1 hz2
  rwa [sub_add_cancel] at this

end KLOS.Bertini.Dim3

end
