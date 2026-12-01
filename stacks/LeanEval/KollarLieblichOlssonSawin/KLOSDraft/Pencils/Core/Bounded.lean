module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.TPencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.Cutout
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.Minimal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.Field
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.BoundedMain

set_option maxSynthPendingDepth 3

/-!
# Pencils and bounded degree (replacement of book 6.1.4/6.1.17/6.3.4, Gap G2)

* `exists_pTPencil_of_bounded` (N-6.1.17'): infinitely many prime divisors of `L`-degree `≤ N`
  meeting pairwise inside a codimension-two closed set `B` are (infinitely many of them) members
  `{y}` of the t-pencil of one pencil field.
* `exists_bounded_of_pTPencil` (the easy direction of N-6.3.4').

## Plan for `exists_pTPencil_of_bounded` (the book's proof of 6.1.17 with the Chow variety
replaced by a Grassmannian of sections)

Put `n = d + 1`.
1. *Boundedness.* After replacing `S` by an infinite subset: all `y ∈ S` have the same degree
   (degrees are integers in `(0, N]`, `degree_pos`), and for `e ≫ 0` (depending only on `N`),
   `closure{y}` is the base locus of the space `Λ_y = H^0(X, I_{closure y} ⊗ L^e)` of sections of
   `L^{⊗e}` vanishing on it, and `dim Λ_y = r` is constant (an irreducible subvariety of degree
   `δ` is the set-theoretic intersection of the hypersurfaces of degree `δ` containing it: the
   cone construction for a general projection; Galois descent from `k̄`, `k` infinite).
2. *Parametrization (replaces Chow^1_d(X)).* `Z = Gr(r, H^0(X, L^e))` (finite type over `k`) with
   `W = {(x, [Λ]) | s(x) = 0 ∀ s ∈ Λ} ⊆ X × Z` closed. Each `y` gives a `k`-point `z_y = [Λ_y]`
   with `W_{z_y} = closure y`; every fibre `W_z` is a proper closed subset of `X` (it is the base
   locus of non-zero sections), hence of dimension `≤ n - 1`; and `W_z ⊇ closure y ⇒ Λ_z ⊆ Λ_y ⇒
   z = z_y` (equal dimension `r`).
3. *Minimal family.* Let `V ⊆ X × Z` be an irreducible closed subset, minimal for inclusion among
   those containing `closure y × {z_y}` for infinitely many `y` (noetherian induction), `J` the set
   of such `y`, `p : V → Z_2`, `χ : V → X` the projections. Then `{z_y}_{y∈J}` is dense in
   `Z_2 = p(V)`, `dim Z_2 =: δ ≥ 1`; by the Chevalley lower bound and `W_z ⊇ V_z` every non-empty
   fibre `V_z` is of pure dimension `n - 1`, and `V_{z_y} = closure y`; `χ` is dominant since a
   proper irreducible closed subset of `X` contains at most one prime divisor.
4. *`δ = 1` and `χ` birational.* Book Step 2: if a general `x ∈ D_i` had a second point
   `(x, z) ∈ χ⁻¹(x)`, a component `T_a` of `χ⁻¹(D_i)` (Cartier on the regular locus of `X`,
   so `dim T_a ≥ dim V - 1`) with `χ(T_a)` dense in `D_i` is not in `D_i × {z_i}`, has fibres of
   dimension `≤ n - 2` over `z ≠ z_i` (since `V_z ⊄ D_i`), hence dominates `Z_2`, hence
   `χ(T_a) ⊆ closure ⋃_{j ≠ i} (D_j ∩ D_i) ⊆ B ∩ D_i ⊊ D_i`. Contradiction. So `χ` is generically
   injective, hence birational (char 0): `dim V = n`, `δ = 1`.
5. *The pencil field.* `F = (χ^*)^{-1}`-image of `k(Z_2)` in `K(V) ≅ K(X)`; `trdeg_k F = 1`.
   For `y ∈ J` outside finitely many, `closure y` is the fibre of the place of `F` at `z_y`
   (using `V_{z_y} = closure y`), so `{y} ∈ pTPencil F` (via `pFibre_eq_iUnion`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- **N-6.1.17' (bounded degree instead of algebraic equivalence; Gap G2).** -/
theorem exists_pTPencil_of_bounded (hX : NPVar X k f) [IsProper f] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    {B : Set X} (hB : IsCodimTwo B) {S : Set (CodimOne X)} (hS : S.Infinite) (N : ℤ)
    (hdeg : ∀ y ∈ S, degree k f d L y ≤ N)
    (hpair : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → closure {y.1} ∩ closure {y'.1} ⊆ B) :
    ∃ F : PencilField f, F.IsPencil f ∧ {y ∈ S | {y} ∈ pTPencil f F}.Infinite := by
  obtain ⟨J, hJS, hJ, ⟨fam⟩⟩ := Chow.exists_family hX d hdX L hL hS N hdeg
  obtain ⟨J', hJ'J, hJ', ⟨pd⟩⟩ := Chow.exists_pencilData hX d hdX hB hJ
    (fun y hy y' hy' h => hpair y (hJS hy) y' (hJS hy') h) fam
  obtain ⟨F, hF, hinf⟩ := Chow.exists_pencil_of_pencilData hX hJ' pd
  exact ⟨F, hF, Set.Infinite.mono (fun y hy => ⟨hJS (hJ'J hy.1), hy.2⟩) hinf⟩

/-- **N-6.3.4' (⇒).** For the t-pencil of an algebraic pencil, infinitely many members are
irreducible of bounded degree. Proof: pass to the relatively closed `F'` (`exists_isRelClosed`);
pick `t ∈ F' ∖ k`; for `a ∈ k` the divisor `div(t - a)` has the same polar part `P` for all `a`
and a non-zero zero part `Z_a` (else `(t-a)⁻¹` is a global section, hence in `k`, by normality and
properness); `sum_ord_mul_degree_eq_zero` and `degree_pos` give `deg y ≤ deg P =: N` for every `y`
in the support of `Z_a`; those `y` are vertical over pairwise distinct places, and for all `a`
outside a finite set (`finite_reducible`) the member is a singleton `{y}`. -/
theorem exists_bounded_of_pTPencil (hX : NPVar X k f) [IsProper f] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (F : PencilField f) (hF : F.IsPencil f) :
    ∃ N : ℤ, {y : CodimOne X | {y} ∈ pTPencil f F ∧ degree k f d L y ≤ N}.Infinite :=
  Pcore.exists_bounded_aux hX d hdX L hL F hF

end KLOS

end
