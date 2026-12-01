module

public import LeanEval.Ore.Lie.TwistedE6.G.DirtMat
public import LeanEval.Ore.Lie.TwistedE6.G.Inst

/-!
# ²E₆ item I2: the coordinate `Ecoord j` as a matrix entry in the 27-dimensional module

`vA j`, `vB j` are weight basis vectors with `E_{α_r} e_a = e_b` (`r = nodeR j`) and
`E_{α_s} e_a = 0` for the other node `s` of the orbit.  `Ecoord j U = U[b,a]`.
`coordT_E`: if `U = q · xx j c` with `q ∈ Rad j` then `Ecoord j U = par j c`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Universal MinData.Valid

theorem exists_base : ∀ j : Fin (Tag.rank .F4), ∃ a : Fin e6Data.d,
    e6Data.wt a (nodeR j) = -1 ∧ ∀ i ∈ orbNodes j, i ≠ nodeR j → e6Data.wt a i ≠ -1 := by
  decide +kernel

@[expose] def vA (j : Fin (Tag.rank .F4)) : Fin e6Data.d := Classical.choose (exists_base j)

@[expose] def vB (j : Fin (Tag.rank .F4)) : Fin e6Data.d :=
  e6Data_valid.sRefl (nodeR j) (vA j)

theorem vA_wt (j : Fin (Tag.rank .F4)) : e6Data.wt (vA j) (nodeR j) = -1 :=
  (Classical.choose_spec (exists_base j)).1

theorem vA_wt' (j : Fin (Tag.rank .F4)) :
    ∀ i ∈ orbNodes j, i ≠ nodeR j → e6Data.wt (vA j) i ≠ -1 :=
  (Classical.choose_spec (exists_base j)).2

theorem vB_wt (j : Fin (Tag.rank .F4)) :
    e6Data.wt (vB j) = e6Data.wt (vA j) + MinData.toWeight (Pi.single (nodeR j) 1) := by
  rw [vB, e6Data_valid.wt_sRefl, MinData.reflectWeight_eq_add_of_eq_neg_one (vA_wt j)]

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem Eo_single (j : Fin (Tag.rank .F4)) {v : Fin e6Data.d} (hv : e6Data.wt v (nodeR j) = -1) :
    Eo k j (Finsupp.single v 1) = Finsupp.single (e6Data_valid.sRefl (nodeR j) v) 1 := by
  rw [Eo, e6Data_valid.rootOp_single, e6Data_valid.toEnd_simpleE_single, if_pos hv]

theorem Eo'_single (j : Fin (Tag.rank .F4)) {v : Fin e6Data.d}
    (hv : ∀ i ∈ orbNodes j, i ≠ nodeR j → e6Data.wt v i ≠ -1) :
    Eo' k j (Finsupp.single v 1) = 0 := by
  have key : ∀ j : Fin (Tag.rank .F4), j.val < 2 → nodeS j ≠ nodeR j := by decide +kernel
  match j, hv with
  | ⟨0, h⟩, hv =>
    rw [Eo', e6Data_valid.rootOp_single, e6Data_valid.toEnd_simpleE_single,
      if_neg (hv _ (nodeS_mem ⟨0, h⟩) (key _ (by simp)))]
  | ⟨1, h⟩, hv =>
    rw [Eo', e6Data_valid.rootOp_single, e6Data_valid.toEnd_simpleE_single,
      if_neg (hv _ (nodeS_mem ⟨1, h⟩) (key _ (by simp)))]
  | ⟨2, h⟩, _ => rfl
  | ⟨3, h⟩, _ => rfl

theorem Eo_aK (j : Fin (Tag.rank .F4)) :
    Eo k j (Finsupp.single (vA j) 1) = Finsupp.single (vB j) 1 := Eo_single j (vA_wt j)

theorem Eo'_aK (j : Fin (Tag.rank .F4)) : Eo' k j (Finsupp.single (vA j) 1) = 0 :=
  Eo'_single j (vA_wt' j)

/-- the `E` coordinate of a group element at the relative simple root `j` -/
@[expose] def Ecoord (j : Fin (Tag.rank .F4)) (g : fixedGroup k θ) : k :=
  entry (vA j) (vB j) (mat g)

theorem gr_bK (j : Fin (Tag.rank .F4)) (i : Fin (Tag.rank .E6)) :
    Gr i (vB j) = Gr i (vA j) + (Tag.cartan .E6).det * wpsi i (Pi.single (nodeR j) 1) :=
  e6Data.isGrading_fgrade (wpsi i) _ _ _ (vB_wt j)

/-- general coordinate extraction at any basis vector `v` with `wt v r = -1`
(and `E_{α_s} v = 0` for the other orbit node `s`). -/
theorem coordT_gen {bad} (j : Fin (Tag.rank .F4)) {v : Fin e6Data.d}
    (hv : e6Data.wt v (nodeR j) = -1)
    (hv' : ∀ i ∈ orbNodes j, i ≠ nodeR j → e6Data.wt v i ≠ -1)
    {U : fixedGroup k θ} {c : Apar θ j}
    (h : GaussCore.Coord (e6tCore hθ bad) j U c) :
    entry v (e6Data_valid.sRefl (nodeR j) v) (mat U) = par j c := by
  obtain ⟨q, hq, rfl⟩ := h
  have hq' : q ∈ Rad (θ := θ) j := hq
  have hpsi := rad_le_psi j hq'
  have hQ : Sh (Gr (nodeR j)) 0 (mat q) := sh_of_psiSet j hpsi (nodeR_mem j)
  have hUni : IsUni (e6Data.sdeg 1) (mat q) := isUni_of_psiSet j hpsi
  set b := e6Data_valid.sRefl (nodeR j) v with hb
  have hwt : e6Data.wt b = e6Data.wt v + MinData.toWeight (Pi.single (nodeR j) 1) := by
    rw [hb, e6Data_valid.wt_sRefl, MinData.reflectWeight_eq_add_of_eq_neg_one hv]
  have e0 : mat q (Finsupp.single v 1) b = 0 := by
    refine hQ.vanish ?_
    have := e6Data.isGrading_fgrade (wpsi (nodeR j)) _ _ _ hwt
    change Gr (nodeR j) b < _
    unfold Gr
    rw [this, wpsi_single_self]
    have := det_pos
    omega
  have e1 : mat q (Finsupp.single b 1) b = 1 := by
    have h1 := hUni _ (Finsupp.single b 1) (single_mem_filt (le_refl _))
    have h2 := apply_eq_zero_of_mem_filt h1 (b := b) (by omega)
    simp only [Finsupp.sub_apply] at h2
    simpa [sub_eq_zero] using h2
  have hx : (e6tCore hθ bad).x j c = xx hθ j c := rfl
  rw [hx, mat_mul, mat_xx hθ, entry_apply]
  have hX1 : (1 + par' j c • Eo' k j) (Finsupp.single v 1) = Finsupp.single v 1 := by
    rw [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, Eo'_single j hv',
      smul_zero, add_zero]
  rw [Module.End.mul_apply, Module.End.mul_apply, hX1, LinearMap.add_apply, Module.End.one_apply,
    LinearMap.smul_apply, Eo_single j hv, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    e0, e1]
  simp

theorem coordT_E {bad} (j : Fin (Tag.rank .F4)) {U : fixedGroup k θ} {c : Apar θ j}
    (h : GaussCore.Coord (e6tCore hθ bad) j U c) : Ecoord j U = par j c :=
  coordT_gen hθ j (vA_wt j) (vA_wt' j) h

end CFSG.LeanEval.Ore.TwistedE6Core
