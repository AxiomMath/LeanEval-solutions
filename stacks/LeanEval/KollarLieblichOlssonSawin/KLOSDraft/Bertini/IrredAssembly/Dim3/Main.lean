module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Dim3.Pencil

set_option maxSynthPendingDepth 3

/-!
# Book 10.1.14 for a three-dimensional mobile system (dim3 assembly)

Assembled from the pencil theorem `Dim3.pencil_irreducible_general` exactly as
`Jouanolou.isGeneral_irreducible_locus` is assembled from the surface pencil theorem.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Dim3

open KLOS.Bertini.Jouanolou

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

theorem bertini_irreducible_dim3_aux [CharZero k] [IsAlgClosed k] [IsIntegral X] [IsProper f]
    (V : LinSys f L) [FiniteDimensional k V]
    (hrank : Module.finrank k V = 3) (hV : IsMobile V) (himg : ImageDimGE 2 V) :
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
  obtain ⟨d, hd, hdgood⟩ := Dim3.pencil_irreducible_general V hV b (by simpa [hb] using hη)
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

end KLOS.Bertini.Dim3

end
