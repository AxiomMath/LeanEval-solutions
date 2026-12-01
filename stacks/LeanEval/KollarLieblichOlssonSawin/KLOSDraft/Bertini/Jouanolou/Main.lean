module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.AllLines
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Fields

set_option maxSynthPendingDepth 3

/-!
# Irreducibility of a general member of a net on a surface (Jouanolou)

Assembly of the Jouanolou theorem (Jouanolou, *Théorèmes de Bertini et applications*, 6.10.3;
book 10.1.13) from the nodes N5a, N5b, N-top and the geometry developed in `GeometryProofs/`:
if `X` is an integral proper surface over an algebraically closed field `k` of characteristic `0`,
`L` is ample and `V` is a base-point-free `3`-dimensional linear system with `ImageDimGE 2 V`
(the image of `X` is a surface), then `Z(σ)` is irreducible for `σ` in a general position of `V`.
The proof goes through pencils: for a basis `(e₀, e₁, e₂)` the members through a point `(a, b)`
of the pencil are irreducible for all but finitely many parameters.

## Main results
* `KLOS.Bertini.Jouanolou.isIrreducible_locus_of_off` : irreducibility of `Z(σ'')` follows from
  irreducibility of `Z(σ'') ∖ Z(σ)`.
* `KLOS.Bertini.Jouanolou.pencil_irreducible` : irreducibility of all but finitely many members
  of a pencil.
* `KLOS.Bertini.Jouanolou.linearIndependent_of_ratios` : ratios of a net against algebraically
  independent `x, y` force linear independence.
* `KLOS.Bertini.Jouanolou.isGeneral_irreducible_locus` : a general member of `V` has irreducible
  zero locus.

## References
* [J.-P. Jouanolou, *Théorèmes de Bertini et applications*, 6.10.3]
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Jouanolou

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

theorem sec_sub (V : LinSys f L) (a b : V) : sec (a - b) = sec a - sec b := rfl
theorem sec_add (V : LinSys f L) (a b : V) : sec (a + b) = sec a + sec b := rfl
theorem sec_smul (V : LinSys f L) (c : k) (a : V) : sec (c • a) = (c • (a : Stacks.Bertini.globalSections k f L) : Stacks.Bertini.globalSections k f L) := rfl

/-- Irreducibility of `Z(σ'')` from irreducibility of `Z(σ'') ∖ Z(σ)` (nodes N5a, N5b, N-top). -/
theorem isIrreducible_locus_of_off [CharZero k] [IsAlgClosed k] [IsIntegral X] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (V : LinSys f L) [FiniteDimensional k V]
    (hV : IsBaseFree V) (hrank : Module.finrank k V = 3) (hdim : topologicalKrullDim X = 2)
    (σ σ'' : V) (hind : LinearIndependent k ![σ, σ''])
    (hσ'' : genericPoint X ∉ zeroLocus L (sec σ''))
    (h : IsIrreducible (locus σ'' \ locus σ)) : IsIrreducible (locus σ'') := by
  haveI := noetherianSpace_of_isProper (f := f)
  have hclosed : IsClosed (locus σ'') := isClosed_zeroLocus _
  have hopen : IsOpen ((locus σ)ᶜ) := (isClosed_zeroLocus _).isOpen_compl
  refine isIrreducible_of_inter_isOpen hclosed hopen (by simpa [Set.diff_eq, Set.inter_comm] using h) ?_
  intro C hCsub hCcl hCirr hCmax
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hCσ : C ⊆ locus σ := by
    intro x hx
    by_contra hxσ
    exact (Set.eq_empty_iff_forall_notMem.mp hne) x ⟨hx, hxσ⟩
  obtain ⟨x, hxC, hxn⟩ := exists_not_isClosed_of_isMaximalIrreducible_locus (f := f) hdim
    (sec σ'') hσ'' C hCsub hCirr hCmax
  exact hxn (isClosed_singleton_of_mem_locus_inter hL V hV hrank σ σ'' hind ⟨hCσ hxC, hCsub hxC⟩)

theorem linearIndependent_pencil (V : LinSys f L) (e : Module.Basis (Fin 3) k V) (a b c : k) :
    LinearIndependent k ![e 1 - a • e 0, (e 2 - b • e 0) - c • (e 1 - a • e 0)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have key : (-(s * a) - t * b + t * c * a) • e 0 + (s - t * c) • e 1 + t • e 2 = 0 := by
    rw [← hst]; module
  have h := Fintype.linearIndependent_iff.mp e.linearIndependent
    ![-(s * a) - t * b + t * c * a, s - t * c, t] (by simpa [Fin.sum_univ_three] using key)
  have h2 := h 2
  have h1 := h 1
  simp at h1 h2
  refine ⟨?_, h2⟩
  rw [h2] at h1
  simpa using h1

theorem isRatio_sub_smul [IsIntegral X] (V : LinSys f L) {u v : V} {p : X.functionField}
    (hu : genericPoint X ∉ zeroLocus L (sec u)) (hv : IsRatio (L := L) (sec u) (sec v) p)
    (c : k) : letI := KLOS.functionFieldAlgebra f
      IsRatio (L := L) (sec u) (sec (v - c • u)) (p - algebraMap k X.functionField c) := by
  letI := KLOS.functionFieldAlgebra f
  have h := hv.sub (IsRatio.smul V c (IsRatio.self hu))
  rw [mul_one] at h
  exact h

/-- The pencil through the point `(a,b)`: irreducibility of the members for all but finitely many
slopes, assuming `k(T)` algebraically closed in `K(X)` (nodes N2, N3, N4). -/
theorem pencil_irreducible [CharZero k] [IsAlgClosed k] [IsIntegral X] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (V : LinSys f L) [FiniteDimensional k V]
    (hV : IsBaseFree V) (hrank : Module.finrank k V = 3) (hdim : topologicalKrullDim X = 2)
    (e : Module.Basis (Fin 3) k V) (hη : genericPoint X ∉ zeroLocus L (sec (e 0))) :
    letI := KLOS.functionFieldAlgebra f
    ∀ x y : X.functionField, IsRatio (L := L) (sec (e 0)) (sec (e 1)) x →
      IsRatio (L := L) (sec (e 0)) (sec (e 2)) y → AlgebraicIndependent k ![x, y] →
      ∃ d : MvPolynomial (Fin 2) k, d ≠ 0 ∧ ∀ a b : k, MvPolynomial.eval ![a, b] d ≠ 0 →
        ∃ S : Set k, S.Finite ∧ ∀ c : k, c ∉ S →
          IsIrreducible (locus ((e 2 - b • e 0) - c • (e 1 - a • e 0))) := by
  letI := KLOS.functionFieldAlgebra f
  intro x y hx hy hxy
  haveI := finiteDimensional_adjoin (f := f) hdim x y hxy
  obtain ⟨d, hd, hdgood⟩ := exists_pencil_algebraicClosure_eq_bot x y hxy
  refine ⟨d, hd, fun a b hab => ?_⟩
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
    hdgood a b hab (by rw [hX]; exact hτeq)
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
  exact isIrreducible_locus_of_off hL V hV hrank hdim _ _ (linearIndependent_pencil V e a b c)
    hη2 (hc c hcS)

theorem eq_zero_of_affine_relation {F : Type u} [Field F] [Algebra k F] {x y : F}
    (hxy : AlgebraicIndependent k ![x, y]) {α β γ : k}
    (h : algebraMap k F α + algebraMap k F β * x + algebraMap k F γ * y = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have hp : MvPolynomial.aeval (R := k) (S₁ := F) ![x, y]
      (MvPolynomial.C α + MvPolynomial.C β * MvPolynomial.X 0 + MvPolynomial.C γ * MvPolynomial.X 1
        : MvPolynomial (Fin 2) k) = MvPolynomial.aeval (R := k) (S₁ := F) ![x, y] 0 := by
    simpa [MvPolynomial.aeval_X, MvPolynomial.aeval_C] using h
  have h0 := hxy hp
  have c0 := congrArg ((fun p : MvPolynomial _ _ => p.coeff 0)) h0
  have c1 := congrArg ((fun p : MvPolynomial _ _ => p.coeff (Finsupp.single 0 1))) h0
  have c2 := congrArg ((fun p : MvPolynomial _ _ => p.coeff (Finsupp.single 1 1))) h0
  have n01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h => by
    have := congrArg (· 0) h; simp at this
  have n02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
    have := congrArg (· 1) h; simp at this
  have n12 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := fun h => by
    have := congrArg (· 1) h; simp at this
  have n21 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := n12.symm
  simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', n01, n02, n12, n21,
    n01.symm, n02.symm] at c0 c1 c2
  exact ⟨c0, c1, c2⟩

/-- Ratios of sections of a net against algebraically independent `x, y` force linear
independence of `t, s₀, s₁`. -/
theorem linearIndependent_of_ratios [IsIntegral X] (V : LinSys f L) (e : Fin 3 → V)
    (hη : genericPoint X ∉ zeroLocus L (sec (e 0))) :
    letI := KLOS.functionFieldAlgebra f
    ∀ x y : X.functionField, IsRatio (L := L) (sec (e 0)) (sec (e 1)) x →
      IsRatio (L := L) (sec (e 0)) (sec (e 2)) y → AlgebraicIndependent k ![x, y] →
      LinearIndependent k e := by
  letI := KLOS.functionFieldAlgebra f
  intro x y hx hy hxy
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have h0 : IsRatio (L := L) (sec (e 0)) (sec (g 0 • e 0)) (algebraMap k _ (g 0) * 1) :=
    IsRatio.smul V (g 0) (IsRatio.self hη)
  have h1 : IsRatio (L := L) (sec (e 0)) (sec (g 1 • e 1)) (algebraMap k _ (g 1) * x) :=
    IsRatio.smul V (g 1) hx
  have h2 : IsRatio (L := L) (sec (e 0)) (sec (g 2 • e 2)) (algebraMap k _ (g 2) * y) :=
    IsRatio.smul V (g 2) hy
  have h := (h0.add h1).add h2
  rw [show sec (g 0 • e 0) + sec (g 1 • e 1) + sec (g 2 • e 2) = sec (g 0 • e 0 + g 1 • e 1 + g 2 • e 2)
    from rfl, hg] at h
  have hz : IsRatio (L := L) (sec (e 0)) (sec (0 : V)) 0 := IsRatio.zero _
  have heq := IsRatio.unique hη h hz
  rw [mul_one] at heq
  obtain ⟨a0, a1, a2⟩ := eq_zero_of_affine_relation hxy (by simpa using heq)
  intro i
  fin_cases i <;> assumption

/-- **Jouanolou 6.10.3 / book 10.1.13**, assembled from the nodes, for `k` of characteristic `0`
and given `ImageDimGE 2 V` (which holds for an ample base point free net on a surface). -/
theorem isGeneral_irreducible_locus [CharZero k] [IsAlgClosed k] [IsIntegral X] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (V : LinSys f L) [FiniteDimensional k V]
    (hV : IsBaseFree V) (hrank : Module.finrank k V = 3) (hdim : topologicalKrullDim X = 2)
    (himg : ImageDimGE 2 V) :
    IsGeneral (k := k) (V := V) (fun s => IsIrreducible (locus s)) := by
  classical
  letI := KLOS.functionFieldAlgebra f
  unfold ImageDimGE at himg
  obtain ⟨t, htV, htη, U, hU, s, hsV, g, hg, hind⟩ := himg
  let e : Fin 3 → V := ![⟨t, htV⟩, ⟨s 0, hsV 0⟩, ⟨s 1, hsV 1⟩]
  have hη : genericPoint X ∉ zeroLocus L (sec (e 0)) := htη
  set x : X.functionField := X.presheaf.germ U (genericPoint X) hU (g 0) with hxdef
  set y : X.functionField := X.presheaf.germ U (genericPoint X) hU (g 1) with hydef
  have hx : IsRatio (L := L) (sec (e 0)) (sec (e 1)) x := ⟨U, hU, g 0, hg 0, rfl⟩
  have hy : IsRatio (L := L) (sec (e 0)) (sec (e 2)) y := ⟨U, hU, g 1, hg 1, rfl⟩
  have hxy : AlgebraicIndependent k ![x, y] := by
    convert hind using 1
    funext i; fin_cases i <;> rfl
  have hli := linearIndependent_of_ratios V e hη x y hx hy hxy
  let b : Module.Basis (Fin 3) k V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hrank])
  have hb : ∀ i, b i = e i := fun i => by simp [b]
  obtain ⟨d, hd, hdgood⟩ := pencil_irreducible hL V hV hrank hdim b (by simpa [hb] using hη)
    x y (by simpa [hb] using hx) (by simpa [hb] using hy) hxy
  haveI : Infinite k := CharZero.infinite k
  have hBc := badSet_isConstructibleSet V b
  have hpen : ∀ a b' : k, MvPolynomial.eval ![a, b'] d ≠ 0 →
      {c : k | (![c * a - b', -c] : Fin 2 → k) ∈
        {v : Fin 2 → k | ¬ IsIrreducible (locus (v 0 • b 0 + v 1 • b 1 + b 2))}}.Finite := by
    intro a b' hab
    obtain ⟨S, hS, hc⟩ := hdgood a b' hab
    refine hS.subset ?_
    intro c hc'
    by_contra hcS
    have heq : (![c * a - b', -c] : Fin 2 → k) 0 • b 0 + (![c * a - b', -c] : Fin 2 → k) 1 • b 1
        + b 2 = (b 2 - b' • b 0) - c • (b 1 - a • b 0) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      module
    exact hc' (by simpa only [heq, not_not] using hc c hcS)
  obtain ⟨H₀, hH₀, hH₀B⟩ := exists_poly_of_constructible_pencils hBc d hd hpen
  obtain ⟨H, hH, hHw⟩ := exists_poly_of_chart H₀ hH₀
  refine isGeneral_of_basis b H hH _ (fun σ hσ => ?_)
  obtain ⟨hw2, hH₀w⟩ := hHw _ hσ
  have hirr := hH₀B _ hH₀w
  simp only [not_not, Set.mem_setOf_eq] at hirr
  have hsum : σ = (b.repr σ 2) • ((![b.repr σ 0 / b.repr σ 2, b.repr σ 1 / b.repr σ 2] :
      Fin 2 → k) 0 • b 0 + (![b.repr σ 0 / b.repr σ 2, b.repr σ 1 / b.repr σ 2] :
      Fin 2 → k) 1 • b 1 + b 2) := by
    conv_lhs => rw [← b.sum_repr σ]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul]
    rw [mul_div_cancel₀ _ hw2, mul_div_cancel₀ _ hw2]
  rw [hsum, show ∀ u : V, locus ((b.repr σ 2) • u) = locus u from fun u => locus_smul V u hw2]
  exact hirr

end KLOS.Bertini.Jouanolou

end
