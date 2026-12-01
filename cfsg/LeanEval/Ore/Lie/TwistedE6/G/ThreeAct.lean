module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeTorus

/-!
# ²E₆(3), node 1: torus action on the root groups of nodes 0 and 1, and representative updates
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.LieType.CurtisTits CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- the underlying element of `k` of a parameter at node `⟨3,_⟩` -/
@[expose] def a3 (c : Apar θ ⟨3, by decide⟩) : k := (show fixedFieldE6 θ from c).val

theorem toWeight_single (a b : Fin (Tag.rank .E6)) :
    MinData.toWeight (Pi.single a 1 : Fin (Tag.rank .E6) → ℤ) b = Tag.cartan .E6 b a := by
  simp [MinData.toWeight, Pi.single_apply]

theorem chi_single_nd1 (u : Fin (Tag.rank .E6) → kˣ) :
    chi_3t (Pi.single (nd 1) 1) u = u (nd 1) ^ (2 : ℤ) * (u (nd 3))⁻¹ := by
  unfold chi_3t
  have h : ∀ b, MinData.toWeight (Pi.single (nd 1) 1 : Fin (Tag.rank .E6) → ℤ) b =
      ![0, 2, 0, -1, 0, 0] b := by
    intro b; rw [toWeight_single]; fin_cases b <;> decide
  simp only [h]
  change ∏ x : Fin 6, u x ^ ![0, 2, 0, -1, 0, 0] x = _
  rw [Fin.prod_univ_six]
  simp [nd]
  rfl

theorem xx0_val (c : Apar θ ⟨3, by decide⟩) :
    ((xx hθ ⟨3, by decide⟩ c : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (Pi.single (nd 1) 1) (a3 c) := by
  change (slFixedHom θ (a := nd 1) (by decide) (uSL (show fixedFieldE6 θ from c)) :
    e6Data_valid.minGroup k) = _
  rw [slFixedHom_val, A.map_uSL, slE_upper]
  rfl

include hθ in
/-- a torus element with representative `u` scales the `X_{α₂}`-parameter by the character value -/
theorem conj_xx0 {t : fixedGroup k θ} {u : Fin (Tag.rank .E6) → kˣ} (h : IsRep θ t u)
    (ht : t ∈ ⨆ i, hHat k θ i) (c : Apar θ ⟨3, by decide⟩) :
    ∃ c' : Apar θ ⟨3, by decide⟩, t * xx hθ ⟨3, by decide⟩ c * t⁻¹ = xx hθ ⟨3, by decide⟩ c' ∧
      a3 c' = ((chi_3t (Pi.single (nd 1) 1) u : kˣ) : k) * a3 c := by
  have hmem := torus_conj_root hθ ht (γ := Pi.single (fnode ⟨3, by decide⟩) 1)
    (A.single_isRoot _) (A.xx_mem_root hθ ⟨3, by decide⟩ c)
  obtain ⟨c', hc'⟩ := B.root_single_eq hθ ⟨3, by decide⟩ hmem
  refine ⟨c', hc', ?_⟩
  have h1 : ((t * xx hθ ⟨3, by decide⟩ c * t⁻¹ : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (Pi.single (nd 1) 1) (((chi_3t (Pi.single (nd 1) 1) u : kˣ) : k) * a3 c) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, h.2, xx0_val]
    exact torusHom_conj_xm_3t (isRoot_single _ _) u _
  rw [hc', xx0_val] at h1
  exact e6Data_valid.xm_injective k (isRoot_single _ _) h1

theorem map_fixed_unit (s : (fixedFieldE6 θ)ˣ) :
    Units.map (θ : k →* k) (Units.map (fixedFieldE6 θ).subtype.toMonoidHom s) =
      Units.map (fixedFieldE6 θ).subtype.toMonoidHom s :=
  Units.ext (s.val.2)

theorem rep_mul_left {t x : fixedGroup k θ} {ρ : Fin (Tag.rank .E6) → kˣ} (h : IsRep θ t ρ)
    {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a) {s : kˣ} (hs : Units.map (θ : k →* k) s = s)
    (hx : (x : e6Data_valid.minGroup k) = e6Data_valid.hm k a s) :
    IsRep θ (x * t) (Pi.mulSingle a s * ρ) :=
  ⟨isSymU_mul (isSymU_mulSingle_fixed θ ha hs) h.1, by
    rw [Subgroup.coe_mul, hx, h.2, map_mul, torusHom_mulSingle]⟩

theorem rep_mul_right {t x : fixedGroup k θ} {ρ : Fin (Tag.rank .E6) → kˣ} (h : IsRep θ t ρ)
    {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a) {s : kˣ} (hs : Units.map (θ : k →* k) s = s)
    (hx : (x : e6Data_valid.minGroup k) = e6Data_valid.hm k a s) :
    IsRep θ (t * x) (ρ * Pi.mulSingle a s) :=
  ⟨isSymU_mul h.1 (isSymU_mulSingle_fixed θ ha hs), by
    rw [Subgroup.coe_mul, hx, h.2, map_mul, torusHom_mulSingle]⟩

theorem tt_val_nd1 (s : (Apar θ ⟨3, by decide⟩)ˣ) :
    (tt hθ ⟨3, by decide⟩ s : e6Data_valid.minGroup k) =
      e6Data_valid.hm k (nd 1) (Units.map (fixedFieldE6 θ).subtype.toMonoidHom s) :=
  tt3_val hθ s

theorem tt_val_nd3 (s : (Apar θ ⟨2, by decide⟩)ˣ) :
    (tt hθ ⟨2, by decide⟩ s : e6Data_valid.minGroup k) =
      e6Data_valid.hm k (nd 3) (Units.map (fixedFieldE6 θ).subtype.toMonoidHom s) :=
  tt2_val hθ s

/-- character exponent: `chiHom (nd 3)` of a node-0 torus element -/
theorem chiHom_nd3_single_nd1 (s : kˣ) :
    chiHom (nd 3) (Pi.mulSingle (nd 1) s) = s := by
  rw [chiHom_mulSingle]
  have : Tag.cartan .E6 (nd 1) (nd 3) = -1 := by decide
  rw [this]; simp

theorem chiHom_nd3_single_nd3 (s : kˣ) :
    chiHom (nd 3) (Pi.mulSingle (nd 3) s) = s ^ (-2 : ℤ) := by
  rw [chiHom_mulSingle]
  have : Tag.cartan .E6 (nd 3) (nd 3) = 2 := by decide
  rw [this]

theorem chiHom_fixed {ρ : Fin (Tag.rank .E6) → kˣ} (hρ : IsSymU θ ρ) :
    Units.map (θ : k →* k) (chiHom (nd 3) ρ) = chiHom (nd 3) ρ := by
  have h := chiHom_rho θ hρ (nd 3)
  exact h.symm

/-- conjugation by the node-1 Weyl element -/
theorem rep_nHat {t : fixedGroup k θ} {ρ : Fin (Tag.rank .E6) → kˣ} (h : IsRep θ t ρ) :
    IsRep θ (nHat θ (nf 1) * t * (nHat θ (nf 1))⁻¹) (ρ * Pi.mulSingle (nd 3) (chiHom (nd 3) ρ)) :=
  ⟨isSymU_mul h.1 (isSymU_mulSingle_fixed θ rfl (chiHom_fixed h.1)), by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, h.2, nHat_val, nHatE_one,
      nm_conj_torusHom]⟩

end CFSG.LeanEval.Ore.TwistedE6Core
