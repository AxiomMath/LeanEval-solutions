module

public import LeanEval.Ore.Lie.F4.RegularTorus

/-!
# Trivial centraliser of a regular torus element in `U` and `V`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag} {K : Type*} [Field K]

private local instance instRingEnd' (τ : Tag) (R : Type*) [CommRing R] :
    Ring (Module.End R (RootModule τ R)) :=
  Module.End.instRing

/-- Position function increasing as the weight decreases. -/
@[expose] def posU (τ : Tag) (B : ℤ) (a : Label τ) : ℕ := (B - a.weight).toNat
/-- Position function increasing as the weight increases. -/
@[expose] def posV (τ : Tag) (B : ℤ) (a : Label τ) : ℕ := (a.weight + B).toNat

/-- Height bound for all labels. -/
@[expose] def HeightBound (τ : Tag) (B : ℤ) : Prop :=
  0 ≤ B ∧ ∀ α : Fin τ.rank → ℤ, IsRoot τ α → |height α| ≤ B

theorem HeightBound.abs_weight {B : ℤ} (hB : HeightBound τ B) (a : Label τ) : |a.weight| ≤ B := by
  rcases a with i | α
  · simpa [Label.weight] using hB.1
  · exact hB.2 α.1 α.2

private theorem height_add_nsmul' (u v : Fin τ.rank → ℤ) (k : ℕ) :
    height (u + k • v) = height u + k * height v := by
  unfold height
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem pinnedX_sub_one_raises {B : ℤ} {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) (c : K) :
    ∀ a b : Label τ, ((pinnedX τ K α c : Module.End K (RootModule τ K)) - 1)
        (Finsupp.single b 1) a ≠ 0 →
      ∃ k : ℕ, 1 ≤ k ∧ a.weight = b.weight + k * height α := by
  intro a b hab
  rw [LinearMap.sub_apply, Module.End.one_apply, Finsupp.sub_apply, sub_ne_zero] at hab
  obtain ⟨k, hk, hw⟩ := pinnedX_weight_shift hα c a b hab
  refine ⟨k, hk, ?_⟩
  rw [Label.weight_eq_height_latticeWeight, Label.weight_eq_height_latticeWeight, hw,
    height_add_nsmul']

theorem raisesPos_posU {B : ℤ} (hB : HeightBound τ B) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α)
    (hpos : 0 < height α) (c : K) :
    RaisesPos (posU τ B) 1 ((pinnedX τ K α c : Module.End K (RootModule τ K)) - 1) := by
  intro a b hab
  obtain ⟨k, hk, hw⟩ := pinnedX_sub_one_raises (B := B) hα c a b hab
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h1 := abs_le.1 (hB.abs_weight a)
  have h2 := abs_le.1 (hB.abs_weight b)
  unfold posU
  have : a.weight ≥ b.weight + 1 := by nlinarith
  omega

theorem raisesPos_posV {B : ℤ} (hB : HeightBound τ B) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α)
    (hneg : height α < 0) (c : K) :
    RaisesPos (posV τ B) 1 ((pinnedX τ K α c : Module.End K (RootModule τ K)) - 1) := by
  intro a b hab
  obtain ⟨k, hk, hw⟩ := pinnedX_sub_one_raises (B := B) hα c a b hab
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h1 := abs_le.1 (hB.abs_weight a)
  have h2 := abs_le.1 (hB.abs_weight b)
  unfold posV
  have : a.weight + 1 ≤ b.weight := by nlinarith
  omega

theorem posUnipotent_le_posU {B : ℤ} (hB : HeightBound τ B) :
    posUnipotent τ K ≤ posFiltration (posU τ B) 1 := by
  refine iSup₂_le fun α hα => (Subgroup.closure_le _).2 ?_
  rintro _ ⟨c, rfl⟩
  refine ⟨raisesPos_posU hB hα.1 hα.2 c, ?_⟩
  rw [pinnedX_neg]
  exact raisesPos_posU hB hα.1 hα.2 (-c)

theorem negUnipotent_le_posV {B : ℤ} (hB : HeightBound τ B) :
    negUnipotent τ K ≤ posFiltration (posV τ B) 1 := by
  refine iSup₂_le fun α hα => (Subgroup.closure_le _).2 ?_
  rintro _ ⟨c, rfl⟩
  refine ⟨raisesPos_posV hB hα.1 hα.2 c, ?_⟩
  rw [pinnedX_neg]
  exact raisesPos_posV hB hα.1 hα.2 (-c)

/-- A torus product commuting with a unipotent element that raises a position function must be
the identity, provided the characters differ along every raise. -/
theorem eq_one_of_commute (l : List (Fin τ.rank × Kˣ)) (pos : Label τ → ℕ)
    (hne : ∀ a b : Label τ, pos a + 1 ≤ pos b →
      torusChar τ K l a.latticeWeight ≠ torusChar τ K l b.latticeWeight)
    {u : (Module.End K (RootModule τ K))ˣ} (hu : u ∈ posFiltration pos 1)
    (hc : (torusProd τ K l : Module.End K (RootModule τ K)) * u =
      (u : Module.End K (RootModule τ K)) * torusProd τ K l) : u = 1 := by
  have hN : RaisesPos pos 1 ((u : Module.End K (RootModule τ K)) - 1) := hu.1
  have hz : (u : Module.End K (RootModule τ K)) - 1 = 0 := by
    ext b a
    by_contra hne0
    have hab := hN a b (by simpa using hne0)
    have h1 := congrArg (fun f : Module.End K (RootModule τ K) => f (Finsupp.single b 1) a) hc
    simp only [Module.End.mul_apply] at h1
    rw [torusProd_apply, torusProd_single, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    have hne' : a ≠ b := by
      rintro rfl; omega
    have hu' : (u : Module.End K (RootModule τ K)) (Finsupp.single b 1) a ≠ 0 := by
      intro h0
      apply hne0
      simp [h0, Finsupp.single_apply, hne']
    have : (torusChar τ K l a.latticeWeight - torusChar τ K l b.latticeWeight) *
        (u : Module.End K (RootModule τ K)) (Finsupp.single b 1) a = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact hne a b hab (sub_eq_zero.1 h)
    · exact hu' h
  exact Units.ext (sub_eq_zero.1 hz)

end CFSG.LeanEval.Ore.Chev
