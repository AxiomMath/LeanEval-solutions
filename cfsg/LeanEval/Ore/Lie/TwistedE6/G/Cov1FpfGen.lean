module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1LinkRho
public import LeanEval.Ore.Lie.TwistedE6.G.Cov1LinkPsi
public import LeanEval.Ore.Lie.TwistedE6.G.Cov1WitData
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfFinal
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeCov1

/-!
# ²E₆(3), node 1: generic pieces of `cov1_fpf`

* the order-13 companion `srcComp 0 2` (and its inverse) as words `cov1W3` (resp. `wneg cov1W3`);
* from tables for a word `cov1W2 ++ cov1W3` (resp. `... ++ wneg cov1W3`) to fixed-point-freeness of
  `Node1Pi hθ (cov1F f c₁, c₃)` (resp. `c₃⁻¹`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg CFSG.LeanEval.Ore.TwistedE6Core CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Universal CFSG.LieType.CurtisTits CFSG.LieType.Chevalley
open scoped MatrixGroups

variable {k : Type} [Field k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 3)

open Classical in
/-- the `SL₃(𝔽₃)` elementary matrix of a ψ-letter -/
@[expose] def elem3Z (l : ℕ × F9) : SL(3, ZMod 3) :=
  if l.1 = 0 then tv 0 1 (by decide) l.2.a
  else if l.1 = 6 then tv 1 0 (by decide) l.2.a
  else if l.1 = 2 then tv 1 2 (by decide) l.2.a
  else if l.1 = 10 then tv 2 1 (by decide) l.2.a else 1

theorem map_tv {K L : Type*} [Field K] [Field L] (g : K →+* L) (i j : Fin 3) (h : i ≠ j) (c : K) :
    Matrix.SpecialLinearGroup.map g (tv i j h c) = tv i j h (g c) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  ext x y
  simp only [coe_tv, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  split_ifs <;> simp

theorem E_phi_ofZ (a : ZMod 3) : E.phi ⟨a, 0⟩ = ((a.val : ℕ) : k) := by
  have : (⟨a, 0⟩ : F9) = ((a.val : ℕ) : F9) := by fin_cases a <;> decide
  rw [this, map_natCast]

theorem castHom_val [CharP k 3] (a : ZMod 3) : ZMod.castHom (dvd_refl 3) k a = ((a.val : ℕ) : k) := by
  have := map_natCast (ZMod.castHom (dvd_refl 3) k) a.val
  rwa [ZMod.natCast_zmod_val] at this

theorem map_elem3Z [CharP k 3] (l : ℕ × F9) (hb : l.2.b = 0) :
    Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_refl 3) k) (elem3Z l) = elem3 E l := by
  have h : E.phi l.2 = ZMod.castHom (dvd_refl 3) k l.2.a := by
    rw [castHom_val, show l.2 = ⟨l.2.a, 0⟩ from F9.ext rfl hb, E_phi_ofZ]
  unfold elem3Z elem3
  split_ifs <;> simp [map_tv, h]

theorem srcComp_map [CharP k 3] :
    Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_refl 3) k) (srcComp (0 : ZMod 3) 2) =
      srcComp (0 : k) 2 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  have h2 : (ZMod.cast (2 : ZMod 3) : k) = 2 := by
    have := map_ofNat (ZMod.castHom (dvd_refl 3) k) 2
    simpa [ZMod.castHom_apply] using this
  ext x y
  fin_cases x <;> fin_cases y <;> simp [srcComp, RingHom.mapMatrix_apply, h2]

theorem cov1W3_prod : (cov1W3.map elem3Z).prod = srcComp (0 : ZMod 3) 2 := by decide +kernel

theorem cov1W3_idx : ∀ l ∈ cov1W3, l.1 = 0 ∨ l.1 = 6 ∨ l.1 = 2 ∨ l.1 = 10 := by decide +kernel
theorem cov1W3_b : ∀ l ∈ cov1W3, l.2.b = 0 := by decide +kernel


theorem cov1W3_good : ∀ l ∈ cov1W3, Good l := by decide +kernel

variable [Finite k] [CharP k 3] (hθ : ∀ c, θ (θ c) = c)

theorem psi_c3 : psiLevi θ hθ (srcComp (0 : k) 2) = gw E hFr cov1W3 := by
  have key : srcComp (0 : k) 2 = (cov1W3.map (elem3 E)).prod := by
    rw [← srcComp_map, ← cov1W3_prod, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro l hl
    exact map_elem3Z E l (cov1W3_b l hl)
  rw [key]
  exact psiLevi_prod E hFr hθ cov1W3 cov1W3_idx

theorem psi_c3_inv : psiLevi θ hθ ((srcComp (0 : k) 2)⁻¹) = gw E hFr (wneg cov1W3) := by
  rw [map_inv, psi_c3 E hFr hθ, gw_inv E hFr cov1W3_good]

include E hFr in
theorem fpfC_gen (f : ZMod 3 →+* Apar θ j3) (c1 : SL(2, ZMod 3)) (w2 : List (ℕ × F9))
    (hw2 : ∀ l ∈ w2, (l.1 = 1 ∨ l.1 = 8) ∧ l.2.b = 0) (h2 : c1 = (w2.map elem2Z).prod)
    (hcG : ∀ l ∈ w2 ++ cov1W3, Good l ∧ lvl l.1 = 0) (t1 t2 t3 : List WEntry)
    (hA1 : TabA (-1) 1 t1) (hB1 : TabB (-1) 1 t1) (hok1 : ∀ e ∈ t1, e.okS (w2 ++ cov1W3))
    (hA2 : TabA (-1) 2 t2) (hB2 : TabB (-1) 2 t2) (hok2 : ∀ e ∈ t2, e.okS (w2 ++ cov1W3))
    (hA3 : TabA (-1) 3 t3) (hB3 : TabB (-1) 3 t3) (hok3 : ∀ e ∈ t3, e.okS (w2 ++ cov1W3)) :
    ∀ z ∈ NegRadN k θ (nf 1) 1,
      Node1Pi hθ (cov1F f c1, srcComp (0 : k) 2) * z = z * Node1Pi hθ (cov1F f c1, srcComp (0 : k) 2) →
        z = 1 := by
  rw [node1Pi_link E hFr hθ f c1 _ w2 cov1W3 hw2 h2 (psi_c3 E hFr hθ)]
  exact fpf_neg_of_tabs E hFr hθ _ hcG t1 t2 t3 hA1 hB1 hok1 hA2 hB2 hok2 hA3 hB3 hok3

include E hFr in
theorem fpfD_gen (f : ZMod 3 →+* Apar θ j3) (c1 : SL(2, ZMod 3)) (w2 : List (ℕ × F9))
    (hw2 : ∀ l ∈ w2, (l.1 = 1 ∨ l.1 = 8) ∧ l.2.b = 0) (h2 : c1 = (w2.map elem2Z).prod)
    (hcG : ∀ l ∈ w2 ++ wneg cov1W3, Good l ∧ lvl l.1 = 0) (t1 t2 t3 : List WEntry)
    (hA1 : TabA 1 1 t1) (hB1 : TabB 1 1 t1) (hok1 : ∀ e ∈ t1, e.okS (w2 ++ wneg cov1W3))
    (hA2 : TabA 1 2 t2) (hB2 : TabB 1 2 t2) (hok2 : ∀ e ∈ t2, e.okS (w2 ++ wneg cov1W3))
    (hA3 : TabA 1 3 t3) (hB3 : TabB 1 3 t3) (hok3 : ∀ e ∈ t3, e.okS (w2 ++ wneg cov1W3)) :
    ∀ z ∈ RadN k θ (nf 1) 1,
      Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) * z =
        z * Node1Pi hθ (cov1F f c1, (srcComp (0 : k) 2)⁻¹) → z = 1 := by
  rw [node1Pi_link E hFr hθ f c1 _ w2 (wneg cov1W3) hw2 h2 (psi_c3_inv E hFr hθ)]
  exact fpf_pos_of_tabs E hFr hθ _ hcG t1 t2 t3 hA1 hB1 hok1 hA2 hB2 hok2 hA3 hB3 hok3

end CFSG.LeanEval.Ore.ThreeFpf
