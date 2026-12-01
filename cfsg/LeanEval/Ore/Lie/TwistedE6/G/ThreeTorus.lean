module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeGauss2

/-!
# ²E₆(3), node 1: torus representatives

Every `t ∈ ⨆ hHat` is `torusHom u` for a σ-symmetric `u : Fin 6 → kˣ`; the "bit" is `u (nd 3)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.LieType.CurtisTits CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- `u` is a symmetric torus parameter representing `t` -/
@[expose] def IsRep (θ : k →+* k) (t : fixedGroup k θ) (u : Fin (Tag.rank .E6) → kˣ) : Prop :=
  IsSymU θ u ∧ (t : e6Data_valid.minGroup k) = torusHom k u

theorem isSymU_one : IsSymU θ (1 : Fin (Tag.rank .E6) → kˣ) := fun a => by simp

theorem isSymU_mul {u v : Fin (Tag.rank .E6) → kˣ} (hu : IsSymU θ u) (hv : IsSymU θ v) :
    IsSymU θ (u * v) := fun a => by
  simp only [Pi.mul_apply, hu a, hv a, map_mul]

include hθ in
theorem exists_rep {t : fixedGroup k θ} (ht : t ∈ ⨆ i, hHat k θ i) : ∃ u, IsRep θ t u := by
  refine Subgroup.iSup_induction (hHat k θ) (C := fun t => ∃ u, IsRep θ t u) ht
    (fun i x hx => ?_) ⟨1, isSymU_one, by simp⟩ (fun x y ⟨u, hu, hxu⟩ ⟨v, hv, hyv⟩ => ?_)
  · have hx' := hx
    rw [hHat, Subgroup.mem_subgroupOf] at hx'
    obtain ⟨u, hu, hTu⟩ := exists_torusHom_of_mem_hHatE θ hθ hx'
    exact ⟨u, hu, hTu.symm⟩
  · exact ⟨u * v, isSymU_mul hu hv, by rw [Subgroup.coe_mul, hxu, hyv, map_mul]⟩

theorem mem0 (s : kˣ) (hs : Units.map (θ : k →* k) s = s) :
    torusHom k (Pi.mulSingle (nd 1) s) ∈ hHatE k θ (nf 0) :=
  ⟨⟨s, (mem_fixedUnits θ).2 (congrArg Units.val hs)⟩, by
    rw [torusHom_mulSingle]; rfl⟩

theorem mem2 (s : kˣ) :
    torusHom k (Pi.mulSingle (nd 2) s * Pi.mulSingle (nd 4) (Units.map (θ : k →* k) s)) ∈
      hHatE k θ (nf 2) :=
  ⟨s, by rw [map_mul, torusHom_mulSingle, torusHom_mulSingle]; rfl⟩

theorem mem3 (s : kˣ) :
    torusHom k (Pi.mulSingle (nd 0) s * Pi.mulSingle (nd 5) (Units.map (θ : k →* k) s)) ∈
      hHatE k θ (nf 3) :=
  ⟨s, by rw [map_mul, torusHom_mulSingle, torusHom_mulSingle]; rfl⟩

include hθ in
/-- **Good bit ⇒ semisimple part.** If the node-1 coordinate of a symmetric representative is `1`,
then `t ∈ G1N (nf 1)`. -/
theorem mem_G1N_of_rep {t : fixedGroup k θ} {u : Fin (Tag.rank .E6) → kˣ} (h : IsRep θ t u)
    (h3 : u (nd 3) = 1) : t ∈ G1N k θ (nf 1) := by
  obtain ⟨hu, hT⟩ := h
  have e1 : Units.map (θ : k →* k) (u (nd 1)) = u (nd 1) := (hu (nd 1)).symm
  have e4 : u (nd 4) = Units.map (θ : k →* k) (u (nd 2)) := hu (nd 2)
  have e5 : u (nd 5) = Units.map (θ : k →* k) (u (nd 0)) := hu (nd 0)
  have hdec : u = Pi.mulSingle (nd 1) (u (nd 1)) *
      (Pi.mulSingle (nd 2) (u (nd 2)) * Pi.mulSingle (nd 4) (Units.map (θ : k →* k) (u (nd 2)))) *
      (Pi.mulSingle (nd 0) (u (nd 0)) * Pi.mulSingle (nd 5) (Units.map (θ : k →* k) (u (nd 0)))) := by
    funext a
    fin_cases a
    · simp (config := {decide := true}) [Pi.mulSingle_apply, Pi.mul_apply, nd]
    · simp (config := {decide := true}) [Pi.mulSingle_apply, Pi.mul_apply, nd]
    · simp (config := {decide := true}) [Pi.mulSingle_apply, Pi.mul_apply, nd]
    · simp (config := {decide := true}) [Pi.mulSingle_apply, Pi.mul_apply, nd] at h3 ⊢; exact h3
    · simp (config := {decide := true}) [Pi.mulSingle_apply, Pi.mul_apply, nd]; exact e4
    · simp (config := {decide := true}) [Pi.mulSingle_apply, Pi.mul_apply, nd]; exact e5
  have h1 := mem0 (θ := θ) (u (nd 1)) e1
  have h2 := mem2 (θ := θ) (u (nd 2))
  have h3' := mem3 (θ := θ) (u (nd 0))
  set x1 : fixedGroup k θ := ⟨_, hHatE_le_fixedGroup θ hθ (nf 0) h1⟩ with hx1
  set x2 : fixedGroup k θ := ⟨_, hHatE_le_fixedGroup θ hθ (nf 2) h2⟩ with hx2
  set x3 : fixedGroup k θ := ⟨_, hHatE_le_fixedGroup θ hθ (nf 3) h3'⟩ with hx3
  have ht : t = x1 * x2 * x3 := by
    apply Subtype.ext
    rw [hT, Subgroup.coe_mul, Subgroup.coe_mul]
    change _ = torusHom k _ * torusHom k _ * torusHom k _
    rw [← map_mul, ← map_mul]
    exact congrArg (torusHom k) hdec
  rw [ht]
  refine mul_mem (mul_mem ?_ ?_) ?_
  · exact hHat_le_G1N1 hθ (by decide) (Subgroup.mem_subgroupOf.2 h1)
  · exact hHat_le_G1N1 hθ (by decide) (Subgroup.mem_subgroupOf.2 h2)
  · exact hHat_le_G1N1 hθ (by decide) (Subgroup.mem_subgroupOf.2 h3')

theorem fixedUnit_pm_one (hk : Nat.card (fixedFieldE6 θ) = 3) (v : kˣ)
    (hv : Units.map (θ : k →* k) v = v) : v = 1 ∨ v = -1 := by
  have := units_pm_one' hk (fx (θ := θ) v hv 1)
  have hmap := map_fx (θ := θ) v hv 1
  rw [zpow_one] at hmap
  rcases this with h | h
  · left; rw [h] at hmap; simpa using hmap.symm
  · right; rw [h] at hmap; simpa using hmap.symm

/-- the character value of `u` on the root `γ` -/
@[expose] def chi_3t (γ : Fin (Tag.rank .E6) → ℤ) (u : Fin (Tag.rank .E6) → kˣ) : kˣ :=
  ∏ a, u a ^ (MinData.toWeight γ a)

theorem chi_mul (γ : Fin (Tag.rank .E6) → ℤ) (u v : Fin (Tag.rank .E6) → kˣ) :
    chi_3t γ (u * v) = chi_3t γ u * chi_3t γ v := by
  simp only [chi_3t, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

theorem chi_one (γ : Fin (Tag.rank .E6) → ℤ) : chi_3t γ (1 : Fin (Tag.rank .E6) → kˣ) = 1 := by
  simp [chi_3t]

theorem chi_mulSingle (γ : Fin (Tag.rank .E6) → ℤ) (a : Fin (Tag.rank .E6)) (s : kˣ) :
    chi_3t γ (Pi.mulSingle a s) = s ^ (MinData.toWeight γ a) := by
  rw [chi_3t, Finset.prod_eq_single a (fun b _ hb => by rw [Pi.mulSingle_eq_of_ne hb, one_zpow])
    (by simp), Pi.mulSingle_eq_same]

/-- torus elements act on root elements by the character value -/
theorem torusHom_conj_xm_3t {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ)
    (u : Fin (Tag.rank .E6) → kˣ) (c : k) :
    torusHom k u * e6Data_valid.xm k γ c * (torusHom k u)⁻¹ =
      e6Data_valid.xm k γ (((chi_3t γ u : kˣ) : k) * c) := by
  have key : ∀ v : Fin (Tag.rank .E6) → kˣ, ∀ c : k, torusHom k v * e6Data_valid.xm k γ c *
      (torusHom k v)⁻¹ = e6Data_valid.xm k γ (((chi_3t γ v : kˣ) : k) * c) := by
    intro v
    have hv : v = ∏ a, Pi.mulSingle a (v a) := (Finset.univ_prod_mulSingle v).symm
    rw [hv]
    refine Finset.prod_induction _ (fun w => ∀ c : k, torusHom k w * e6Data_valid.xm k γ c *
      (torusHom k w)⁻¹ = e6Data_valid.xm k γ (((chi_3t γ w : kˣ) : k) * c)) ?_ ?_ ?_
    · intro w w' hw hw' c
      calc torusHom k (w * w') * e6Data_valid.xm k γ c * (torusHom k (w * w'))⁻¹
          = torusHom k w * (torusHom k w' * e6Data_valid.xm k γ c * (torusHom k w')⁻¹) *
              (torusHom k w)⁻¹ := by rw [map_mul]; group
        _ = e6Data_valid.xm k γ (((chi_3t γ (w * w') : kˣ) : k) * c) := by
          rw [hw', hw, chi_mul, Units.val_mul, mul_assoc]
    · intro c; simp [chi_one]
    · intro a _ c
      rw [torusHom_mulSingle, chi_mulSingle]
      exact e6Data_valid.hm_conj_xm k hγ a (v a) c
  exact key u c

end CFSG.LeanEval.Ore.TwistedE6Core
