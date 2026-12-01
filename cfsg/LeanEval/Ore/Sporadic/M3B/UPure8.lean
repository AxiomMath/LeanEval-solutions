module

public import LeanEval.Ore.Sporadic.M3B.UPure7

/-!
# u-pure 2-groups, part 8: `|C_D(⟨d, e⟩)| ≤ 16`

See `UPure7` for the setting (`KY`).
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.UPure

open Module

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

/-- The Klein four group `{1, d, e, de}` of two commuting involutions. -/
def kleinSub (d e : (Module.End K V)ˣ) (hd : d * d = 1) (he : e * e = 1) (hde : Commute d e) :
    Subgroup (Module.End K V)ˣ where
  carrier := {1, d, e, d * e}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h1 : e * d = d * e := hde.eq.symm
    have h2 : d * (d * e) = e := by rw [← mul_assoc, hd, one_mul]
    have h3 : d * e * d = e := by rw [mul_assoc, h1, ← mul_assoc, hd, one_mul]
    have h4 : e * (d * e) = d := by rw [← mul_assoc, h1, mul_assoc, he, mul_one]
    have h5 : d * e * e = d := by rw [mul_assoc, he, mul_one]
    have h6 : d * e * (d * e) = 1 := by rw [mul_assoc, h4, hd]
    rintro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [hd, he, h1, h2, h3, h4, h5, h6]
  inv_mem' := by
    have hdi : d⁻¹ = d := inv_eq_of_mul_eq_one_right hd
    have hei : e⁻¹ = e := inv_eq_of_mul_eq_one_right he
    rintro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl
    · simp
    · simp [hdi]
    · simp [hei]
    · right; right; right
      rw [mul_inv_rev, hdi, hei, hde.eq]

theorem card_kleinSub_le (d e : (Module.End K V)ˣ) (hd : d * d = 1) (he : e * e = 1)
    (hde : Commute d e) : Nat.card (kleinSub d e hd he hde) ≤ 4 := by
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
  show ({1, d, e, d * e} : Set _).ncard ≤ 4
  calc ({1, d, e, d * e} : Set (Module.End K V)ˣ).ncard ≤ ({d, e, d * e} : Set _).ncard + 1 :=
        Set.ncard_insert_le _ _
    _ ≤ (({e, d * e} : Set _).ncard + 1) + 1 := by gcongr; exact Set.ncard_insert_le _ _
    _ ≤ ((({d * e} : Set _).ncard + 1) + 1) + 1 := by gcongr; exact Set.ncard_insert_le _ _
    _ = 4 := by rw [Set.ncard_singleton]

theorem sq_of_pm {x : V →ₗ[K] V} {P : Submodule K V} (h : PM x P) : ∀ v ∈ P, x (x v) = v := by
  rcases h with h | h
  · intro v hv; rw [h v hv, h v hv]
  · intro v hv; rw [h v hv, map_neg, h v hv, neg_neg]

namespace KY

variable {DD Y : Subgroup (Module.End K V)ˣ} {d e : (Module.End K V)ˣ} (k : KY B DD Y d e)
include k

theorem val_sq (y : (Module.End K V)ˣ) (v : V) :
    ((y * y : (Module.End K V)ˣ) : V →ₗ[K] V) v = (y : V →ₗ[K] V) ((y : V →ₗ[K] V) v) := by
  rw [Units.val_mul, Module.End.mul_apply]

theorem rank {s} (hs : s ∈ Y) (h1 : s * s = 1) (hne : s ≠ 1) : s = d ∨ s = e ∨ s = d * e :=
  k.ud.rank_two (k.hY k.hdY) (k.hY k.heY) (k.hY hs) k.hd2 k.he2 (orderOf_eq_two h1 hne) k.hde
    k.hne (k.hcd s hs).symm (k.hce s hs).symm

/-- An element `±1` on all three pieces is in `{1, d, e, de}`. -/
theorem of_allPM {y} (hy : y ∈ Y) (p1 : PM (y : V →ₗ[K] V) (fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V)))
    (p2 : PM (y : V →ₗ[K] V) (negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V)))
    (p3 : PM (y : V →ₗ[K] V) (negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V))) :
    y = 1 ∨ y = d ∨ y = e ∨ y = d * e := by
  have hs : y * y = 1 := k.faithD (Y.mul_mem hy hy)
    (fun v hv => by rw [val_sq k, sq_of_pm p2 v hv]) (fun v hv => by rw [val_sq k, sq_of_pm p3 v hv])
  by_cases h1 : y = 1
  · exact Or.inl h1
  · exact Or.inr (k.rank hy hs h1)

/-- The square of an element that is `±1` on two pieces and squares to `-1` on the third. -/
theorem sq_data {y} (hy : y ∈ Y) {Pa Pb Pc : Submodule K V} (pa : PM (y : V →ₗ[K] V) Pa)
    (pb : PM (y : V →ₗ[K] V) Pb) (qc : ∀ v ∈ Pc, (y : V →ₗ[K] V) ((y : V →ₗ[K] V) v) = -v) :
    (∀ v ∈ Pa, ((y * y : (Module.End K V)ˣ) : V →ₗ[K] V) v = v) ∧
      (∀ v ∈ Pb, ((y * y : (Module.End K V)ˣ) : V →ₗ[K] V) v = v) ∧
      (∀ v ∈ Pc, ((y * y : (Module.End K V)ˣ) : V →ₗ[K] V) v = -v) :=
  ⟨fun v hv => by rw [val_sq k, sq_of_pm pa v hv], fun v hv => by rw [val_sq k, sq_of_pm pb v hv],
    fun v hv => by rw [val_sq k, qc v hv]⟩

local notation "P1" => (fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V)
local notation "P2" => (negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V) : Submodule K V)
local notation "P3" => (negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V)

theorem dP1 : ∀ v ∈ P1, (d : V →ₗ[K] V) v = v := fun _ hv => mem_fixS.mp hv.1
theorem dP2 : ∀ v ∈ P2, (d : V →ₗ[K] V) v = -v := fun _ hv => mem_negS.mp hv.1
theorem dP3 : ∀ v ∈ P3, (d : V →ₗ[K] V) v = -v := fun _ hv => mem_negS.mp hv.1
theorem eP1 : ∀ v ∈ P1, (e : V →ₗ[K] V) v = -v := fun _ hv => mem_negS.mp hv.2
theorem eP2 : ∀ v ∈ P2, (e : V →ₗ[K] V) v = v := fun _ hv => mem_fixS.mp hv.2
theorem eP3 : ∀ v ∈ P3, (e : V →ₗ[K] V) v = -v := fun _ hv => mem_negS.mp hv.2
theorem deP1 : ∀ v ∈ P1, ((d * e : (Module.End K V)ˣ) : V →ₗ[K] V) v = -v := fun v hv => by
  rw [Units.val_mul, Module.End.mul_apply, mem_negS.mp hv.2, map_neg, mem_fixS.mp hv.1]
theorem deP2 : ∀ v ∈ P2, ((d * e : (Module.End K V)ˣ) : V →ₗ[K] V) v = -v := fun v hv => by
  rw [Units.val_mul, Module.End.mul_apply, mem_fixS.mp hv.2, mem_negS.mp hv.1]
theorem deP3 : ∀ v ∈ P3, ((d * e : (Module.End K V)ˣ) : V →ₗ[K] V) v = v := fun v hv => by
  rw [Units.val_mul, Module.End.mul_apply, mem_negS.mp hv.2, map_neg, mem_negS.mp hv.1, neg_neg]

/-- An element of `Y` that is `±1` on `P₂, P₃` and `-1` on a nonzero piece is an involution
in `{d, e, de}`. -/
theorem rank' {s} (hs : s ∈ Y) (p2 : PM (s : V →ₗ[K] V) P2) (p3 : PM (s : V →ₗ[K] V) P3)
    {P : Submodule K V} {w : V} (hw : w ∈ P) (hw0 : w ≠ 0)
    (hneg : ∀ v ∈ P, (s : V →ₗ[K] V) v = -v) : s = d ∨ s = e ∨ s = d * e := by
  refine k.rank hs (k.faithD (Y.mul_mem hs hs) (fun v hv => by rw [val_sq k, sq_of_pm p2 v hv])
    (fun v hv => by rw [val_sq k, sq_of_pm p3 v hv])) ?_
  rintro rfl
  exact false_of_pm hw hw0 (fun v _ => rfl) hneg


/-- **Cover.** Every element of `Y` is `±1` on some piece. -/
theorem cover {y} (hy : y ∈ Y) :
    PM (y : V →ₗ[K] V) P1 ∨ PM (y : V →ₗ[K] V) P2 ∨ PM (y : V →ₗ[K] V) P3 := by
  by_contra h
  push Not at h
  obtain ⟨n1, n2, n3⟩ := h
  have q1 := (k.type1 hy).resolve_left n1
  have q2 := (k.type2 hy).resolve_left n2
  have q3 := (k.type3 hy).resolve_left n3
  have hs := Y.mul_mem hy hy
  have s1 : ∀ v ∈ P1, ((y * y : (Module.End K V)ˣ) : V →ₗ[K] V) v = -v :=
    fun v hv => by rw [val_sq k, q1 v hv]
  have s2 : ∀ v ∈ P2, ((y * y : (Module.End K V)ˣ) : V →ₗ[K] V) v = -v :=
    fun v hv => by rw [val_sq k, q2 v hv]
  have s3 : ∀ v ∈ P3, ((y * y : (Module.End K V)ˣ) : V →ₗ[K] V) v = -v :=
    fun v hv => by rw [val_sq k, q3 v hv]
  obtain ⟨w1, hw1, hw10⟩ := k.nz1
  obtain ⟨w2, hw2, hw20⟩ := k.nz2
  obtain ⟨w3, hw3, hw30⟩ := k.nz3
  rcases k.rank' hs (Or.inr s2) (Or.inr s3) hw1 hw10 s1 with h | h | h <;> rw [h] at s1 s2 s3
  · exact false_of_pm hw1 hw10 k.dP1 s1
  · exact false_of_pm hw2 hw20 k.eP2 s2
  · exact false_of_pm hw3 hw30 k.deP3 s3

theorem pair12 {y} (hy : y ∈ Y) (p1 : PM (y : V →ₗ[K] V) P1) (p2 : PM (y : V →ₗ[K] V) P2) :
    y = 1 ∨ y = d ∨ y = e ∨ y = d * e := by
  rcases k.type3 hy with p3 | q3
  · exact k.of_allPM hy p1 p2 p3
  exfalso
  obtain ⟨s1, s2, s3⟩ := k.sq_data hy p1 p2 q3
  obtain ⟨w1, hw1, hw10⟩ := k.nz1
  obtain ⟨w2, hw2, hw20⟩ := k.nz2
  obtain ⟨w3, hw3, hw30⟩ := k.nz3
  rcases k.rank' (Y.mul_mem hy hy) (Or.inl s2) (Or.inr s3) hw3 hw30 s3 with h | h | h <;>
    rw [h] at s1 s2 s3
  · exact false_of_pm hw2 hw20 s2 k.dP2
  · exact false_of_pm hw1 hw10 s1 k.eP1
  · exact false_of_pm hw1 hw10 s1 k.deP1

theorem pair13 {y} (hy : y ∈ Y) (p1 : PM (y : V →ₗ[K] V) P1) (p3 : PM (y : V →ₗ[K] V) P3) :
    y = 1 ∨ y = d ∨ y = e ∨ y = d * e := by
  rcases k.type2 hy with p2 | q2
  · exact k.of_allPM hy p1 p2 p3
  exfalso
  obtain ⟨s1, s3, s2⟩ := k.sq_data hy p1 p3 q2
  obtain ⟨w1, hw1, hw10⟩ := k.nz1
  obtain ⟨w2, hw2, hw20⟩ := k.nz2
  obtain ⟨w3, hw3, hw30⟩ := k.nz3
  rcases k.rank' (Y.mul_mem hy hy) (Or.inr s2) (Or.inl s3) hw2 hw20 s2 with h | h | h <;>
    rw [h] at s1 s2 s3
  · exact false_of_pm hw3 hw30 s3 k.dP3
  · exact false_of_pm hw1 hw10 s1 k.eP1
  · exact false_of_pm hw1 hw10 s1 k.deP1

theorem pair23 {y} (hy : y ∈ Y) (p2 : PM (y : V →ₗ[K] V) P2) (p3 : PM (y : V →ₗ[K] V) P3) :
    y = 1 ∨ y = d ∨ y = e ∨ y = d * e := by
  rcases k.type1 hy with p1 | q1
  · exact k.of_allPM hy p1 p2 p3
  exfalso
  obtain ⟨s2, s3, s1⟩ := k.sq_data hy p2 p3 q1
  obtain ⟨w1, hw1, hw10⟩ := k.nz1
  obtain ⟨w2, hw2, hw20⟩ := k.nz2
  obtain ⟨w3, hw3, hw30⟩ := k.nz3
  rcases k.rank' (Y.mul_mem hy hy) (Or.inl s2) (Or.inl s3) hw1 hw10 s1 with h | h | h <;>
    rw [h] at s1 s2 s3
  · exact false_of_pm hw2 hw20 s2 k.dP2
  · exact false_of_pm hw3 hw30 s3 k.eP3
  · exact false_of_pm hw2 hw20 s2 k.deP2

end KY

end CFSG.LeanEval.Ore.M3B.UPure
