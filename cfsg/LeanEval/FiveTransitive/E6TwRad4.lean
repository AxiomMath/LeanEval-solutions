module

public import LeanEval.FiveTransitive.E6TwRad3

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace E6Tw

section Mem

variable {K : Type} [Field K] (σ : K →+* K)

/-- the fixed subfield. -/
abbrev F0 : Subfield K := RingHom.eqLocusField σ (RingHom.id K)

theorem hF0 (c : F0 σ) : σ c = c := RingHom.mem_eqLocusField.1 c.2

theorem mem_F0 {s : K} (h : σ s = s) : s ∈ F0 σ := RingHom.mem_eqLocusField.2 (by simpa using h)

/-- the fixed-point root group. -/
noncomputable abbrev G : Subgroup (ModGL TwistTag.E6.tag K) := graphFixedRootGroup TwistTag.E6 K σ

theorem X_mem_pos (i : Fin 20) (c : K) : X i c ∈ posUnipotent TwistTag.E6.tag K :=
  pinnedX_mem_rootSpan (S := {α | IsRoot TwistTag.E6.tag α ∧ 0 < height α})
    ⟨isRoot_rad i, rad_height_pos i⟩ c

theorem Xθ_mem_pos (c : K) : pinnedX TwistTag.E6.tag K theta c ∈ posUnipotent TwistTag.E6.tag K :=
  pinnedX_mem_rootSpan (S := {α | IsRoot TwistTag.E6.tag α ∧ 0 < height α})
    ⟨isRoot_theta, theta_height_pos⟩ c

theorem mem_G {g : ModGL TwistTag.E6.tag K} (hp : g ∈ posUnipotent TwistTag.E6.tag K)
    (ha : g ∈ adjointGroup TwistTag.E6.tag K) (hf : tw σ g = g) : g ∈ G σ :=
  le_sup_left (a := graphFixedPosUnipotent TwistTag.E6 K σ)
    (Subgroup.mem_inf.2 ⟨hp, (mem_twistedFixedGroup_iff_twistHom _ _ _).2 ⟨ha, hf⟩⟩)

open Classical in
/-- a scalar `u ≠ 0` with `ε σ(u) = u` (`ε = ±1`): `1` if `ε = 1`, else `c - σ c` for some `c`
moved by `σ`. -/
noncomputable def uFor (hne : σ ≠ RingHom.id K) (ε : K) : K :=
  if ε = 1 then 1
  else (Classical.choose (not_forall.1 (fun h => hne (RingHom.ext h))) -
    σ (Classical.choose (not_forall.1 (fun h => hne (RingHom.ext h)))))

theorem uFor_spec (hσ2 : ∀ c, σ (σ c) = c) (hne : σ ≠ RingHom.id K) {ε : K}
    (hε : ε = 1 ∨ ε = -1) : uFor σ hne ε ≠ 0 ∧ ε * σ (uFor σ hne ε) = uFor σ hne ε := by
  classical
  have hc := Classical.choose_spec (not_forall.1 (fun h => hne (RingHom.ext h)))
  set c := Classical.choose (not_forall.1 (fun h => hne (RingHom.ext h)))
  unfold uFor
  by_cases h1 : ε = 1
  · rw [if_pos h1, h1]; simp
  · have h2 : ε = -1 := hε.resolve_left h1
    rw [if_neg h1]
    refine ⟨sub_ne_zero.2 (Ne.symm hc), ?_⟩
    rw [h2, map_sub, hσ2]
    ring

end Mem

end E6Tw

end CFSG.Applications.LeanEval.FiveTransitive
