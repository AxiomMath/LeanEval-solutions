module

public import CFSG.LieType.Steinberg.Minuscule.RankOne

/-!
# `δ*`: commuting `SL₂`-blocks in a minuscule group (node `qs-dstar-asm`)

For non-adjacent nodes `i, j` of the Dynkin diagram, `blockOp i M` and `blockOp j N` commute.
-/

public section

namespace NikolovSegal.Quasisimple.DStarFam

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley

variable {τ : Tag} {D : MinData τ} (hV : D.Valid) (k : Type*) [Field k]

theorem wt_sRefl_of_cartan_eq_zero {i j : Fin τ.rank} (h : τ.cartan j i = 0) (a : Fin D.d) :
    D.wt (hV.sRefl i a) j = D.wt a j := by
  rw [hV.wt_sRefl]
  simp [MinData.reflectWeight, MinData.toWeight_single, h]

theorem sRefl_comm {i j : Fin τ.rank} (h1 : τ.cartan j i = 0) (h2 : τ.cartan i j = 0)
    (a : Fin D.d) : hV.sRefl i (hV.sRefl j a) = hV.sRefl j (hV.sRefl i a) := by
  apply hV.wt_injective
  simp only [hV.wt_sRefl]
  ext l
  simp [MinData.reflectWeight, MinData.toWeight_single, h1, h2]
  ring

theorem blockOp_comm {i j : Fin τ.rank} (h1 : τ.cartan j i = 0) (h2 : τ.cartan i j = 0)
    (M N : Matrix (Fin 2) (Fin 2) k) :
    hV.blockOp k i M * hV.blockOp k j N = hV.blockOp k j N * hV.blockOp k i M :=
  ext_single fun a => by
    have e1 := wt_sRefl_of_cartan_eq_zero hV h1 a
    have e2 := wt_sRefl_of_cartan_eq_zero hV h2 a
    have e3 := sRefl_comm hV h1 h2 a
    rw [Module.End.mul_apply, Module.End.mul_apply]
    rcases hV.wt_mem a i with hi | hi | hi <;> rcases hV.wt_mem a j with hj | hj | hj <;>
    · simp only [hV.blockOp_single_of_eq_one k, hV.blockOp_single_of_eq_neg_one k,
        hV.blockOp_single_of_eq_zero k, map_add, map_smul, hi, hj, e1, e2, e3,
        show (-1 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ 1 by norm_num, show (1 : ℤ) ≠ -1 by norm_num,
        show (0 : ℤ) ≠ -1 by norm_num, show (1 : ℤ) ≠ 0 by norm_num, show (-1 : ℤ) ≠ 0 by norm_num,
        forall_const]
      try module

theorem slHom_mem_minGroup (i : Fin τ.rank) (M : Matrix.SpecialLinearGroup (Fin 2) k) :
    hV.slHom k i M ∈ hV.minGroup k := by
  by_cases h0 : (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 0
  · obtain ⟨t, c, hc⟩ := MinData.Valid.sl_eq_of_lower_eq_zero k M h0
    have : hV.slHom k i M = ((hV.hm k i t * hV.xm k (Pi.single i 1) c : hV.minGroup k) :
        (Module.End k (Fin D.d →₀ k))ˣ) := by
      apply Units.ext
      rw [hV.slHom_val, hc, hV.blockOp_mul, hV.blockOp_diag, hV.blockOp_upper]
      show _ = hV.endo k _
      rw [MinData.Valid.endo_mul, MinData.Valid.endo_hm, MinData.Valid.endo_xm]
    rw [this]
    exact Subtype.mem _
  · obtain ⟨u, t, v, hc⟩ := MinData.Valid.sl_eq_of_lower_ne_zero k M h0
    have : hV.slHom k i M = ((hV.xm k (Pi.single i 1) u * hV.nm k i * hV.hm k i t *
        hV.xm k (Pi.single i 1) v : hV.minGroup k) : (Module.End k (Fin D.d →₀ k))ˣ) := by
      apply Units.ext
      rw [hV.slHom_val, hc, hV.blockOp_mul, hV.blockOp_mul, hV.blockOp_mul, hV.blockOp_diag,
        hV.blockOp_upper, hV.blockOp_upper, hV.blockOp_weyl]
      show _ = hV.endo k _
      rw [MinData.Valid.endo_mul, MinData.Valid.endo_mul, MinData.Valid.endo_mul,
        MinData.Valid.endo_hm, MinData.Valid.endo_xm, MinData.Valid.endo_xm, MinData.Valid.endo_nm]
    rw [this]
    exact Subtype.mem _

instance finite_minGroup [Finite k] : Finite (hV.minGroup k) := by
  haveI : Finite (Fin D.d →₀ k) := Finite.of_equiv (Fin D.d → k) Finsupp.equivFunOnFinite.symm
  haveI : Finite (Module.End k (Fin D.d →₀ k)) :=
    Finite.of_injective (fun (f : Module.End k (Fin D.d →₀ k)) (a : Fin D.d) =>
      f (Finsupp.single a 1)) (fun f g h => by
        apply Finsupp.lhom_ext
        intro a c
        have := congrFun h a
        simp only at this
        rw [show Finsupp.single a c = c • Finsupp.single a 1 by simp, map_smul, map_smul, this])
  infer_instance

/-- The `SL₂` attached to the simple node `i`, inside `minGroup`. -/
@[expose] noncomputable def slMin (i : Fin τ.rank) :
    Matrix.SpecialLinearGroup (Fin 2) k →* hV.minGroup k :=
  (hV.slHom k i).codRestrict (hV.minGroup k) (slHom_mem_minGroup hV k i)

theorem slMin_commute {i j : Fin τ.rank} (h1 : τ.cartan j i = 0) (h2 : τ.cartan i j = 0)
    (M N : Matrix.SpecialLinearGroup (Fin 2) k) :
    Commute (slMin hV k i M) (slMin hV k j N) := by
  apply Subtype.ext
  apply Units.ext
  show hV.blockOp k i M * hV.blockOp k j N = hV.blockOp k j N * hV.blockOp k i M
  exact blockOp_comm hV k h1 h2 _ _

theorem endo_slMin (i : Fin τ.rank) (M : Matrix.SpecialLinearGroup (Fin 2) k) :
    hV.endo k (slMin hV k i M) = hV.blockOp k i M := rfl

/-- `slMin i (-1) = hm i (-1)`. -/
theorem slMin_neg_one (i : Fin τ.rank) (M : Matrix.SpecialLinearGroup (Fin 2) k)
    (hM : (M : Matrix (Fin 2) (Fin 2) k) = !![((-1 : kˣ) : k), 0; 0, (((-1 : kˣ)⁻¹ : kˣ) : k)]) :
    slMin hV k i M = hV.hm k i (-1) := by
  apply hV.endo_injective k
  rw [endo_slMin, hM, hV.blockOp_diag, MinData.Valid.endo_hm]

end NikolovSegal.Quasisimple.DStarFam
