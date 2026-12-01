module

public import LeanEval.Ore.Lie.TwistedE6.G.BaseAd2

/-!
# ²E₆ base case (I3-base, adjoint route), layer Ad3: two-level raising / lowering
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Isogeny
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell
  CFSG.LeanEval.Ore.Chev CFSG.LieType.Chevalley.EvenOddRadical

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem fnode_fnodeB (n : Fin (Tag.rank .F4)) : fnode (fnode n) = n := by
  ext; simp only [fnode]; have := n.2; change n.val < 4 at this; omega

/-- a root whose support is the single simple root `i` is `±α_i` -/
theorem not_mem_parabolicPos {i : Fin (Tag.rank .E6)} {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ)
    (hpos : 0 < ht γ) (hne : proj γ ≠ Pi.single (orbitMap i) 1) :
    γ ∉ parabolicPosRoots .E6 {i} := by
  rintro ⟨⟨-, hsup⟩, -⟩
  rcases eq_single_of_support hγ (i := i) (fun k hk => hsup k (by simpa using hk)) with h | h
  · exact hne (by rw [h, proj_single])
  · rw [h] at hpos
    simp [ht] at hpos

theorem rad_image_mem (i : Fin (Tag.rank .E6)) {U : fixedGroup k θ}
    (h : U ∈ Rad (θ := θ) (fnode (orbitMap i))) : e6IsogenyFixed θ U ∈ Chev.Rad .E6 k i := by
  have hU : U ∈ ⨆ β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧
      (0 < ht β ∧ β ≠ Pi.single (orbitMap i) 1)}, twistedRootGroup k θ β := by
    unfold Rad at h
    rw [fnode_fnodeB] at h
    exact h
  exact image_mem_rootSpan (θ := θ) (fun β => 0 < ht β ∧ β ≠ Pi.single (orbitMap i) 1)
    (parabolicRadicalRoots .E6 {i})
    (fun γ hγ hQ => ⟨⟨hγ, by have := hQ.1; rw [ht_proj] at this; exact this⟩,
      not_mem_parabolicPos hγ (by have := hQ.1; rw [ht_proj] at this; exact this) hQ.2⟩) hU

theorem negrad_image_mem (i : Fin (Tag.rank .E6)) {V : fixedGroup k θ}
    (h : V ∈ NegRad (θ := θ) (fnode (orbitMap i))) :
    e6IsogenyFixed θ V ∈ oppRadical .E6 k {i} := by
  have hV : V ∈ ⨆ β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧
      (ht β < 0 ∧ β ≠ -Pi.single (orbitMap i) 1)}, twistedRootGroup k θ β := by
    unfold NegRad at h
    rw [fnode_fnodeB] at h
    exact h
  refine image_mem_rootSpan (θ := θ) (fun β => ht β < 0 ∧ β ≠ -Pi.single (orbitMap i) 1)
    (oppRadicalRoots .E6 {i}) (fun γ hγ hQ => ?_) hV
  have hneg : ht γ < 0 := by have := hQ.1; rw [ht_proj] at this; exact this
  have hγ' : IsRoot .E6 (-γ) := IsRoot.neg hγ
  have hpos : 0 < ht (-γ) := by simp only [ht, Pi.neg_apply, Finset.sum_neg_distrib]; simp [ht] at hneg; omega
  have hne : proj (-γ) ≠ Pi.single (orbitMap i) 1 := by
    intro e
    apply hQ.2
    have h2 : proj (-γ) = -proj γ := map_neg proj γ
    rw [h2] at e
    have := congrArg Neg.neg e
    simpa using this
  exact ⟨⟨hγ', hpos⟩, not_mem_parabolicPos hγ' hpos hne⟩

theorem tw_raises_two {U : fixedGroup k θ} (hU : U ∈ Pos (θ := θ)) (h : ∀ j, U ∈ Rad (θ := θ) j) :
    RaisesHt 2 (tM U - 1) :=
  raisesHt_two_of_coord_zero (pos_image_mem hU) (fun i =>
    ⟨_, rad_image_mem i (h _), by rw [xUnit_zero, mul_one]⟩)

theorem tw_lowers_two {V : fixedGroup k θ} (hV : V ∈ Neg (θ := θ)) (h : ∀ j, V ∈ NegRad (θ := θ) j) :
    LowersHt 2 (tM V - 1) := by
  have e : tM V - 1 = natMat TwistTag.E6.tag k
      (((e6IsogenyFixed θ V : ModGL TwistTag.E6.tag k) : Module.End k (RootModule TwistTag.E6.tag k)) - 1) := by
    simp [tM]
  intro a c hne
  have h1 := tw_lowers_one hV a c hne
  rw [← (posEquiv TwistTag.E6.tag).apply_symm_apply a, ← (posEquiv TwistTag.E6.tag).apply_symm_apply c, e,
    natMat_apply_posEquiv] at hne
  unfold wtF at h1 ⊢
  try simp only [Equiv.symm_apply_apply] at h1 ⊢
  have := two_le_of_deg (a := (posEquiv TwistTag.E6.tag).symm c) (c := (posEquiv TwistTag.E6.tag).symm a) (by exact_mod_cast h1)
    (fun i => by
      have hO := negrad_image_mem i (h _)
      have h' := (oppRadical_le_labelRaisingSubgroup (K := k) {i}) hO
      have := h'.1 _ _ hne
      simp only [gradeBy, AddMonoidHom.neg_apply] at this
      linarith)
  exact_mod_cast this

end CFSG.LeanEval.Ore.TwistedE6Core
