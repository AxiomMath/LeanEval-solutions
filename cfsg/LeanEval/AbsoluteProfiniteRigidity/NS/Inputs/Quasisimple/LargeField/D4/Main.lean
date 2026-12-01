module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.D4.Triple
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Decomp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic

/-!
# Node family `lf-D4`: `AutCover (adjointGroup Tag.D4 K)` (triality) and the catalogue bridge
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.D4

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.A NikolovSegal.Quasisimple.LargeField.E
  NikolovSegal.Quasisimple.LargeField.AutForm

theorem d4_torus_cartan : ∃ B : Fin Tag.D4.rank → Fin Tag.D4.rank → ℤ,
    ∀ k j, ∑ i, B k i * Tag.D4.cartan i j = if j = k then ((2 : ℕ) : ℤ) else 0 :=
  ⟨![![2, 1, 2, 1], ![1, 2, 2, 1], ![2, 2, 4, 2], ![1, 1, 2, 2]], by decide +kernel⟩

theorem d4_torus_sg (K : Type) [Field K] (sg : Bool) (k : Fin Tag.D4.rank) (lam : Kˣ) :
    ∃ h : adjointGroup Tag.D4 K, ∀ (j : Fin Tag.D4.rank) (t : K),
      h * rootElt Tag.D4 K sg j t * h⁻¹ =
        rootElt Tag.D4 K sg j ((if j = k then ((lam : K) ^ 2) else 1) * t) := by
  obtain ⟨B, hB⟩ := d4_torus_cartan
  cases sg
  · obtain ⟨h, hh⟩ := ex_torus_aux Tag.D4 2 B hB K k lam
    refine ⟨h, fun j t => ?_⟩
    have := (hh j t).1
    simpa [rootElt, Units.val_pow_eq_pow_val] using this
  · obtain ⟨h, hh⟩ := ex_torus_aux Tag.D4 2 B hB K k lam⁻¹
    refine ⟨h, fun j t => ?_⟩
    have := (hh j t).2
    simpa [rootElt, Units.val_pow_eq_pow_val, inv_pow] using this

theorem d4_act (K : Type) [Field K] (γ : MulAut (adjointGroup Tag.D4 K))
    (hγ : γ ∈ chevStdDiagram Tag.D4 K) :
    ∃ (π : Equiv.Perm (Fin Tag.D4.rank)) (a : Fin Tag.D4.rank → Kˣ) (σ : K ≃+* K),
      (∀ i j, Tag.D4.cartan (π i) (π j) = Tag.D4.cartan i j) ∧
      ∀ sg, Act sg γ π (acoef sg a) σ := by
  obtain ⟨π, a, σ, hπ, h⟩ := hγ
  refine ⟨π, a, σ, hπ, fun sg j t => ?_⟩
  cases sg
  · exact (h j t).1
  · exact (h j t).2

theorem d4_block_sg (K : Type) [Field K] [Finite K] (hK : 2 * (2 + 1) < Nat.card K) (sg : Bool)
    (k : Fin Tag.D4.rank) :
    StdCover (Set.range (rootElt Tag.D4 K sg k)) (chevStdDiagram Tag.D4 K) ((2 + 2) * 3) := by
  intro γ hγ
  have hdat := fun i => d4_act K (γ i) (hγ i)
  choose π a σ hπ hAct using hdat
  have hpair := fun l : Fin (2 + 2) => triple_gen 2 sg k (d4_torus_sg K sg k)
    (γ (finProdFinEquiv (l, 0))) (γ (finProdFinEquiv (l, 1))) (γ (finProdFinEquiv (l, 2)))
    (π _) (π _) (π _) (acoef sg (a _)) (acoef sg (a _)) (acoef sg (a _)) (σ _) (σ _) (σ _)
    (fun j => acoef_ne_zero sg _ j) (fun j => acoef_ne_zero sg _ j) (fun j => acoef_ne_zero sg _ j)
    (hAct _ sg) (hAct _ sg) (hAct _ sg)
    (d4_perm_cases _ _ _ (hπ _) (hπ _) (hπ _) k)
  choose μ hμ φ hcc using hpair
  obtain ⟨lam, hne, hsur⟩ := sur_a (M := 2 + 2) (c := 2) (by omega) hK φ μ hμ
    (fun _ => 2) (fun _ => ⟨by norm_num, le_rfl⟩)
  choose ca cb cc hxx using fun l => hcc l (Units.mk0 (lam l) (hne l))
  refine ⟨fun i => ![ca (finProdFinEquiv.symm i).1, cb (finProdFinEquiv.symm i).1,
    cc (finProdFinEquiv.symm i).1] (finProdFinEquiv.symm i).2, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨t, ht⟩ := hsur y
  choose xa xb xc hxe using fun l => hxx l (t l)
  refine ⟨fun i => ![xa (finProdFinEquiv.symm i).1, xb (finProdFinEquiv.symm i).1,
    xc (finProdFinEquiv.symm i).1] (finProdFinEquiv.symm i).2, fun _ => Set.mem_univ _, ?_⟩
  rw [prodFin_blocks]
  have : ∀ l : Fin (2 + 2), (prodFin fun j : Fin 3 => twComm (MulAut.conj
      (![ca (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1,
        cb (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1,
        cc (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1]
        (finProdFinEquiv.symm (finProdFinEquiv (l, j))).2) * γ (finProdFinEquiv (l, j)))
      (![xa (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1,
        xb (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1,
        xc (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1]
        (finProdFinEquiv.symm (finProdFinEquiv (l, j))).2)) =
      rootElt Tag.D4 K sg k ((μ l * (Units.mk0 (lam l) (hne l) : K) ^ 2) * φ l (t l) - t l) := by
    intro l
    simp only [Equiv.symm_apply_apply, prodFin, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one]
    simpa [mul_assoc] using hxe l
  simp only [this]
  rw [prodFin_rootElt]
  congr 1

end NikolovSegal.Quasisimple.LargeField.D4
