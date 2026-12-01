module

public import Mathlib.GroupTheory.Finiteness

@[expose] public section
set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

/-- A finite set containing `1` and closed under right multiplication by the generators
contains the subgroup they generate. -/
theorem closure_subset_of_mul_mem {G : Type} [Group G] (gens S : Set G) (hS : S.Finite)
    (h1 : (1 : G) ∈ S) (hmul : ∀ s ∈ S, ∀ g ∈ gens, s * g ∈ S) :
    (Subgroup.closure gens : Set G) ⊆ S := by
  let T : Subgroup G :=
    { carrier := {h | ∀ s ∈ S, s * h ∈ S}
      mul_mem' := fun {a b} ha hb s hs => by rw [← mul_assoc]; exact hb _ (ha s hs)
      one_mem' := fun s hs => by rwa [mul_one]
      inv_mem' := fun {h} hh s hs => by
        haveI := hS.to_subtype
        have hsurj : Function.Surjective (fun p : S => (⟨p.1 * h, hh p.1 p.2⟩ : S)) :=
          Finite.surjective_of_injective (fun p q hpq =>
            Subtype.ext (mul_right_cancel (congrArg Subtype.val hpq)))
        obtain ⟨⟨p, hp⟩, hpq⟩ := hsurj ⟨s, hs⟩
        have hps : p * h = s := congrArg Subtype.val hpq
        rw [← hps, mul_inv_cancel_right]
        exact hp }
  have hle : Subgroup.closure gens ≤ T := (Subgroup.closure_le T).2 (fun g hg s hs => hmul s hs g hg)
  intro h hh
  simpa using hle hh 1 h1

theorem finite_closure_of_mul_mem {G : Type} [Group G] (gens S : Set G) (hS : S.Finite)
    (h1 : (1 : G) ∈ S) (hmul : ∀ s ∈ S, ∀ g ∈ gens, s * g ∈ S) :
    Finite (Subgroup.closure gens) :=
  (hS.subset (closure_subset_of_mul_mem gens S hS h1 hmul)).to_subtype

theorem finite_closure_S3 {G : Type} [Group G] (a b : G) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hab : (a * b) ^ 3 = 1) :
    Finite (Subgroup.closure ({a, b} : Set G)) := by
  have e0 : a * a = 1 := by
    rw [← ha]; simp only [pow_two, pow_three, mul_assoc]
  have R0 : ∀ t : G, a * (a * t) = t := fun t => by
    simp only [← mul_assoc]; rw [e0, one_mul]
  have e1 : b * b = 1 := by
    rw [← hb]; simp only [pow_two, pow_three, mul_assoc]
  have R1 : ∀ t : G, b * (b * t) = t := fun t => by
    simp only [← mul_assoc]; rw [e1, one_mul]
  have e2 : a * b * a * b * a * b = 1 := by
    rw [← hab]; simp only [pow_two, pow_three, mul_assoc]
  have R2 : ∀ t : G, a * (b * (a * (b * (a * (b * t))))) = t := fun t => by
    simp only [← mul_assoc]; rw [e2, one_mul]
  have R3 : ∀ t : G, a * (a * t) = t := fun t =>
    R0 t
  have R4 : ∀ t : G, b * (b * t) = t := fun t =>
    R1 t
  have R5 : ∀ t : G, a * (b * (a * (b * (a * (b * t))))) = t := fun t =>
    R2 t
  have R6 : ∀ t : G, b * (a * (b * (a * (b * t)))) = a * t := fun t =>
    ((R3 (b * (a * (b * (a * (b * t)))))).symm).trans
      (congrArg (fun s => a * s) (R5 t))
  have R7 : ∀ t : G, a * (b * (a * (b * t))) = b * (a * t) := fun t =>
    ((R4 (a * (b * (a * (b * t))))).symm).trans
      (congrArg (fun s => b * s) (R6 t))
  have R8 : ∀ t : G, b * (a * (b * t)) = a * (b * (a * t)) := fun t =>
    ((R3 (b * (a * (b * t)))).symm).trans
      (congrArg (fun s => a * s) (R7 t))
  have R3' := R3 1
  simp only [mul_one] at R3'
  have R4' := R4 1
  simp only [mul_one] at R4'
  have R8' := R8 1
  simp only [mul_one] at R8'
  refine finite_closure_of_mul_mem _
    ({1, a, b, a * b, b * a, a * (b * a)} : Set G) (Set.toFinite _) (by simp) ?_
  intro s hs g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs hg
  rcases hg with rfl | rfl <;>
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R3, R3', R4, R4', R8, R8', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem finite_closure_A4 {G : Type} [Group G] (a b : G) (ha : a ^ 3 = 1) (hb : b ^ 2 = 1)
    (hab : (b * a⁻¹) ^ 3 = 1) :
    Finite (Subgroup.closure ({a, b} : Set G)) := by
  have ainv : a⁻¹ = a * a := inv_eq_of_mul_eq_one_right (by rw [← ha, pow_three])
  have e0 : a * a * a = 1 := by
    rw [← ha]; simp only [pow_two, pow_three, mul_assoc]
  have R0 : ∀ t : G, a * (a * (a * t)) = t := fun t => by
    simp only [← mul_assoc]; rw [e0, one_mul]
  have e1 : b * b = 1 := by
    rw [← hb]; simp only [pow_two, pow_three, mul_assoc]
  have R1 : ∀ t : G, b * (b * t) = t := fun t => by
    simp only [← mul_assoc]; rw [e1, one_mul]
  have e2 : b * a * a * b * a * a * b * a * a = 1 := by
    rw [← hab, ainv]; simp only [pow_two, pow_three, mul_assoc]
  have R2 : ∀ t : G, b * (a * (a * (b * (a * (a * (b * (a * (a * t)))))))) = t := fun t => by
    simp only [← mul_assoc]; rw [e2, one_mul]
  have R3 : ∀ t : G, a * (a * (a * t)) = t := fun t =>
    R0 t
  have R4 : ∀ t : G, b * (b * t) = t := fun t =>
    R1 t
  have R5 : ∀ t : G, b * (a * (a * (b * (a * (a * (b * (a * (a * t)))))))) = t := fun t =>
    R2 t
  have R6 : ∀ t : G, a * (a * (b * (a * (a * (b * (a * (a * t))))))) = b * t := fun t =>
    ((R4 (a * (a * (b * (a * (a * (b * (a * (a * t))))))))).symm).trans
      (congrArg (fun s => b * s) (R5 t))
  have R8 : ∀ t : G, b * (a * (a * (b * (a * (a * t))))) = a * (b * t) := fun t =>
    ((R3 (b * (a * (a * (b * (a * (a * t))))))).symm).trans
      (congrArg (fun s => a * s) (R6 t))
  have R9 : ∀ t : G, a * (a * (b * (a * (a * t)))) = b * (a * (b * t)) := fun t =>
    ((R4 (a * (a * (b * (a * (a * t)))))).symm).trans
      (congrArg (fun s => b * s) (R8 t))
  have R11 : ∀ t : G, a * (b * (a * (b * t))) = b * (a * (a * t)) := fun t =>
    (congrArg (fun s => a * s) ((R9 t).symm)).trans
      (R3 (b * (a * (a * t))))
  have R13 : ∀ t : G, b * (a * (b * (a * t))) = a * (a * (b * t)) := fun t =>
    ((R9 (a * t)).symm).trans
      (congrArg (fun s => a * (a * (b * s))) (R3 t))
  have R14 : ∀ t : G, b * (a * (a * (b * t))) = a * (b * (a * t)) := fun t =>
    (congrArg (fun s => b * s) ((R13 t).symm)).trans
      (R4 (a * (b * (a * t))))
  have R3' := R3 1
  simp only [mul_one] at R3'
  have R4' := R4 1
  simp only [mul_one] at R4'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R11' := R11 1
  simp only [mul_one] at R11'
  have R13' := R13 1
  simp only [mul_one] at R13'
  have R14' := R14 1
  simp only [mul_one] at R14'
  refine finite_closure_of_mul_mem _
    ({1, a, b, a * a, a * b, b * a, a * (a * b), a * (b * a), b * (a * a), b * (a * b), a * (a * (b * a)), a * (b * (a * a))} : Set G) (Set.toFinite _) (by simp) ?_
  intro s hs g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs hg
  rcases hg with rfl | rfl <;>
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R3, R3', R4, R4', R9, R9', R11, R11', R13, R13', R14, R14', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]


/-- Rewrite rules for the `A₅` coset enumeration, derived from the presentation. -/
structure A5Rules {G : Type} [Group G] (x y z : G) : Prop where
  R7 : ∀ t : G, x * (x * (x * t)) = t
  R8 : ∀ t : G, y * (y * t) = t
  R9 : ∀ t : G, z * (z * t) = t
  R21 : ∀ t : G, x * (x * (y * (x * (x * t)))) = y * (x * (y * t))
  R24 : ∀ t : G, x * (y * (x * (y * t))) = y * (x * (x * t))
  R29 : ∀ t : G, z * (y * (z * t)) = y * (z * (y * t))
  R30 : ∀ t : G, z * (y * (x * (y * t))) = x * (y * (x * (z * t)))
  R31 : ∀ t : G, x * (x * (z * (x * (x * t)))) = z * (x * (z * t))
  R33 : ∀ t : G, x * (z * (x * (z * t))) = z * (x * (x * t))
  R35 : ∀ t : G, y * (x * (y * (x * t))) = x * (x * (y * t))
  R36 : ∀ t : G, y * (x * (x * (y * t))) = x * (y * (x * t))
  R39 : ∀ t : G, z * (x * (y * (x * t))) = y * (x * (y * (z * t)))
  R40 : ∀ t : G, x * (y * (z * (x * (x * t)))) = y * (z * (x * (y * t)))
  R44 : ∀ t : G, y * (z * (x * (z * t))) = x * (z * (x * (y * t)))
  R48 : ∀ t : G, y * (x * (z * (x * (y * t)))) = z * (x * (z * t))
  R49 : ∀ t : G, x * (x * (y * (z * (x * t)))) = z * (x * (y * (z * t)))
  R50 : ∀ t : G, z * (x * (y * (z * (y * t)))) = y * (z * (x * (x * t)))
  R52 : ∀ t : G, x * (z * (x * (y * (z * t)))) = y * (z * (x * t))
  R53 : ∀ t : G, y * (z * (y * (x * (x * t)))) = x * (y * (z * (y * t)))
  R54 : ∀ t : G, y * (x * (y * (z * (y * t)))) = z * (y * (x * (x * t)))
  R57 : ∀ t : G, z * (x * (x * (z * t))) = x * (z * (x * t))
  R58 : ∀ t : G, z * (x * (z * (x * t))) = x * (x * (z * t))
  R63 : ∀ t : G, x * (y * (x * (z * (y * t)))) = z * (y * (x * t))
  R64 : ∀ t : G, x * (x * (z * (y * (x * t)))) = y * (x * (z * (y * t)))
  R67 : ∀ t : G, x * (y * (z * (y * (x * t)))) = y * (z * (y * t))
  R68 : ∀ t : G, x * (x * (y * (z * (y * t)))) = y * (z * (y * (x * t)))
  R69 : ∀ t : G, y * (z * (y * (x * (z * t)))) = x * (x * (z * (y * t)))
  R70 : ∀ t : G, x * (z * (y * (x * (x * t)))) = z * (y * (x * (z * t)))
  R71 : ∀ t : G, y * (x * (x * (z * (y * t)))) = z * (y * (x * (z * t)))
  R72 : ∀ t : G, z * (y * (x * (x * (z * t)))) = y * (x * (z * (y * t)))
  R73 : ∀ t : G, z * (y * (x * (z * (y * t)))) = y * (x * (x * (z * t)))
  R74 : ∀ t : G, z * (y * (x * (z * (x * t)))) = x * (z * (y * t))
  R75 : ∀ t : G, z * (x * (z * (y * t))) = y * (x * (z * (x * t)))
  R76 : ∀ t : G, x * (y * (x * (z * (x * t)))) = z * (x * (x * (y * t)))
  R77 : ∀ t : G, y * (x * (x * (z * (x * (y * t))))) = x * (z * (x * (x * (y * (x * t)))))
  R78 : ∀ t : G, y * (x * (y * (z * (x * (y * t))))) = z * (x * (x * (y * (x * t))))
  R82 : ∀ t : G, z * (x * (y * (z * (x * t)))) = x * (y * (z * (x * (y * t))))
  R83 : ∀ t : G, y * (x * (z * (y * (x * t)))) = x * (z * (y * (x * (z * t))))
  R84 : ∀ t : G, y * (x * (z * (x * (x * (y * t))))) = x * (y * (x * (x * (z * (x * t)))))
  R85 : ∀ t : G, y * (z * (x * (x * (y * t)))) = z * (x * (y * (z * t)))
  R86 : ∀ t : G, y * (z * (x * (y * (z * t)))) = z * (x * (x * (y * t)))
  R88 : ∀ t : G, z * (x * (x * (y * (x * (z * t))))) = x * (y * (x * (x * (z * (x * t)))))
  R89 : ∀ t : G, z * (x * (x * (y * (z * t)))) = y * (z * (x * (y * t)))

theorem A5Rules.of_relations {G : Type} [Group G] (x y z : G) (hx : x ^ 3 = 1) (hy : y ^ 2 = 1)
    (hz : z ^ 2 = 1) (hyx : (y * x⁻¹) ^ 3 = 1) (hzx : (z * x⁻¹) ^ 3 = 1) (hyz : (y * z) ^ 3 = 1)
    (hr : (x * y * x * z) ^ 2 = 1) : A5Rules x y z := by
  have xinv : x⁻¹ = x * x := inv_eq_of_mul_eq_one_right (by rw [← hx, pow_three])
  have e0 : x * x * x = 1 := by
    rw [← hx]; simp only [pow_two, pow_three, mul_assoc]
  have R0 : ∀ t : G, x * (x * (x * t)) = t := fun t => by
    simp only [← mul_assoc]; rw [e0, one_mul]
  have e1 : y * y = 1 := by
    rw [← hy]; simp only [pow_two, pow_three, mul_assoc]
  have R1 : ∀ t : G, y * (y * t) = t := fun t => by
    simp only [← mul_assoc]; rw [e1, one_mul]
  have e2 : z * z = 1 := by
    rw [← hz]; simp only [pow_two, pow_three, mul_assoc]
  have R2 : ∀ t : G, z * (z * t) = t := fun t => by
    simp only [← mul_assoc]; rw [e2, one_mul]
  have e3 : y * x * x * y * x * x * y * x * x = 1 := by
    rw [← hyx, xinv]; simp only [pow_two, pow_three, mul_assoc]
  have R3 : ∀ t : G, y * (x * (x * (y * (x * (x * (y * (x * (x * t)))))))) = t := fun t => by
    simp only [← mul_assoc]; rw [e3, one_mul]
  have e4 : z * x * x * z * x * x * z * x * x = 1 := by
    rw [← hzx, xinv]; simp only [pow_two, pow_three, mul_assoc]
  have R4 : ∀ t : G, z * (x * (x * (z * (x * (x * (z * (x * (x * t)))))))) = t := fun t => by
    simp only [← mul_assoc]; rw [e4, one_mul]
  have e5 : y * z * y * z * y * z = 1 := by
    rw [← hyz]; simp only [pow_two, pow_three, mul_assoc]
  have R5 : ∀ t : G, y * (z * (y * (z * (y * (z * t))))) = t := fun t => by
    simp only [← mul_assoc]; rw [e5, one_mul]
  have e6 : x * y * x * z * x * y * x * z = 1 := by
    rw [← hr]; simp only [pow_two, pow_three, mul_assoc]
  have R6 : ∀ t : G, x * (y * (x * (z * (x * (y * (x * (z * t))))))) = t := fun t => by
    simp only [← mul_assoc]; rw [e6, one_mul]
  have R7 : ∀ t : G, x * (x * (x * t)) = t := fun t =>
    R0 t
  have R8 : ∀ t : G, y * (y * t) = t := fun t =>
    R1 t
  have R9 : ∀ t : G, z * (z * t) = t := fun t =>
    R2 t
  have R10 : ∀ t : G, y * (x * (x * (y * (x * (x * (y * (x * (x * t)))))))) = t := fun t =>
    R3 t
  have R11 : ∀ t : G, z * (x * (x * (z * (x * (x * (z * (x * (x * t)))))))) = t := fun t =>
    R4 t
  have R12 : ∀ t : G, y * (z * (y * (z * (y * (z * t))))) = t := fun t =>
    R5 t
  have R13 : ∀ t : G, x * (y * (x * (z * (x * (y * (x * (z * t))))))) = t := fun t =>
    R6 t
  have R14 : ∀ t : G, y * (x * (z * (x * (y * (x * (z * t)))))) = x * (x * t) := fun t =>
    ((R7 (y * (x * (z * (x * (y * (x * (z * t)))))))).symm).trans
      (congrArg (fun s => x * (x * s)) (R13 t))
  have R15 : ∀ t : G, x * (x * (y * (x * (x * (y * (x * (x * t))))))) = y * t := fun t =>
    ((R8 (x * (x * (y * (x * (x * (y * (x * (x * t))))))))).symm).trans
      (congrArg (fun s => y * s) (R10 t))
  have R17 : ∀ t : G, y * (x * (x * (y * (x * (x * t))))) = x * (y * t) := fun t =>
    ((R7 (y * (x * (x * (y * (x * (x * t))))))).symm).trans
      (congrArg (fun s => x * s) (R15 t))
  have R18 : ∀ t : G, z * (y * (z * (y * (z * t)))) = y * t := fun t =>
    ((R8 (z * (y * (z * (y * (z * t)))))).symm).trans
      (congrArg (fun s => y * s) (R12 t))
  have R19 : ∀ t : G, x * (z * (x * (y * (x * (z * t))))) = y * (x * (x * t)) := fun t =>
    ((R8 (x * (z * (x * (y * (x * (z * t))))))).symm).trans
      (congrArg (fun s => y * s) (R14 t))
  have R20 : ∀ t : G, z * (x * (y * (x * (z * t)))) = x * (x * (y * (x * (x * t)))) := fun t =>
    ((R7 (z * (x * (y * (x * (z * t)))))).symm).trans
      (congrArg (fun s => x * (x * s)) (R19 t))
  have R21 : ∀ t : G, x * (x * (y * (x * (x * t)))) = y * (x * (y * t)) := fun t =>
    ((R8 (x * (x * (y * (x * (x * t)))))).symm).trans
      (congrArg (fun s => y * s) (R17 t))
  have R22 : ∀ t : G, z * (x * (y * (x * (z * t)))) = y * (x * (y * t)) := fun t =>
    (R20 t).trans
      (R21 t)
  have R24 : ∀ t : G, x * (y * (x * (y * t))) = y * (x * (x * t)) := fun t =>
    (congrArg (fun s => x * s) ((R21 t).symm)).trans
      (R7 (y * (x * (x * t))))
  have R25 : ∀ t : G, x * (x * (z * (x * (x * (z * (x * (x * t))))))) = z * t := fun t =>
    ((R9 (x * (x * (z * (x * (x * (z * (x * (x * t))))))))).symm).trans
      (congrArg (fun s => z * s) (R11 t))
  have R27 : ∀ t : G, z * (x * (x * (z * (x * (x * t))))) = x * (z * t) := fun t =>
    ((R7 (z * (x * (x * (z * (x * (x * t))))))).symm).trans
      (congrArg (fun s => x * s) (R25 t))
  have R28 : ∀ t : G, y * (z * (y * (z * t))) = z * (y * t) := fun t =>
    ((R9 (y * (z * (y * (z * t))))).symm).trans
      (congrArg (fun s => z * s) (R18 t))
  have R29 : ∀ t : G, z * (y * (z * t)) = y * (z * (y * t)) := fun t =>
    ((R8 (z * (y * (z * t)))).symm).trans
      (congrArg (fun s => y * s) (R28 t))
  have R30 : ∀ t : G, z * (y * (x * (y * t))) = x * (y * (x * (z * t))) := fun t =>
    (congrArg (fun s => z * s) ((R22 t).symm)).trans
      (R9 (x * (y * (x * (z * t)))))
  have R31 : ∀ t : G, x * (x * (z * (x * (x * t)))) = z * (x * (z * t)) := fun t =>
    ((R9 (x * (x * (z * (x * (x * t)))))).symm).trans
      (congrArg (fun s => z * s) (R27 t))
  have R33 : ∀ t : G, x * (z * (x * (z * t))) = z * (x * (x * t)) := fun t =>
    (congrArg (fun s => x * s) ((R31 t).symm)).trans
      (R7 (z * (x * (x * t))))
  have R35 : ∀ t : G, y * (x * (y * (x * t))) = x * (x * (y * t)) := fun t =>
    ((R21 (x * t)).symm).trans
      (congrArg (fun s => x * (x * (y * s))) (R7 t))
  have R36 : ∀ t : G, y * (x * (x * (y * t))) = x * (y * (x * t)) := fun t =>
    (congrArg (fun s => y * s) ((R35 t).symm)).trans
      (R8 (x * (y * (x * t))))
  have R37 : ∀ t : G, y * (x * (y * (z * (x * (x * t))))) = x * (x * (y * (z * (x * (z * t))))) := fun t =>
    ((R21 (z * (x * (x * t)))).symm).trans
      (congrArg (fun s => x * (x * (y * s))) (R31 t))
  have R38 : ∀ t : G, x * (x * (y * (x * (z * (x * (x * t)))))) = y * (x * (y * (z * (x * (z * t))))) := fun t =>
    (congrArg (fun s => x * (x * (y * (x * s)))) ((R33 t).symm)).trans
      (R21 (z * (x * (z * t))))
  have R39 : ∀ t : G, z * (x * (y * (x * t))) = y * (x * (y * (z * t))) := fun t =>
    (congrArg (fun s => z * (x * (y * (x * s)))) ((R9 t).symm)).trans
      (R22 (z * t))
  have R40 : ∀ t : G, x * (y * (z * (x * (x * t)))) = y * (z * (x * (y * t))) := fun t =>
    ((((congrArg (fun s => x * (y * s)) ((R33 t).symm)).trans
      ((R30 (x * (z * t))).symm)).trans
      (congrArg (fun s => z * (y * s)) ((R30 t).symm))).trans
      (R29 (y * (x * (y * t))))).trans
      (congrArg (fun s => y * (z * s)) (R8 (x * (y * t))))
  have R41 : ∀ t : G, x * (x * (y * (z * (x * (z * t))))) = z * (x * (y * t)) := fun t =>
    (((R37 t).symm).trans
      (congrArg (fun s => y * s) (R40 t))).trans
      (R8 (z * (x * (y * t))))
  have R42 : ∀ t : G, x * (x * (y * (z * (x * (y * t))))) = y * (z * (x * (x * t))) := fun t =>
    (congrArg (fun s => x * (x * s)) ((R40 t).symm)).trans
      (R7 (y * (z * (x * (x * t)))))
  have R44 : ∀ t : G, y * (z * (x * (z * t))) = x * (z * (x * (y * t))) := fun t =>
    ((R7 (y * (z * (x * (z * t))))).symm).trans
      (congrArg (fun s => x * s) (R41 t))
  have R45 : ∀ t : G, x * (x * (y * (x * (z * (x * (x * t)))))) = y * (x * (x * (z * (x * (y * t))))) := fun t =>
    (R38 t).trans
      (congrArg (fun s => y * (x * s)) (R44 t))
  have R46 : ∀ t : G, y * (x * (y * (z * (x * (y * t))))) = x * (y * (x * (z * (x * (x * t))))) := fun t =>
    (((R21 (z * (x * (y * t)))).symm).trans
      (congrArg (fun s => x * (x * s)) ((R45 t).symm))).trans
      (R7 (x * (y * (x * (z * (x * (x * t)))))))
  have R48 : ∀ t : G, y * (x * (z * (x * (y * t)))) = z * (x * (z * t)) := fun t =>
    (congrArg (fun s => y * s) ((R44 t).symm)).trans
      (R8 (z * (x * (z * t))))
  have R49 : ∀ t : G, x * (x * (y * (z * (x * t)))) = z * (x * (y * (z * t))) := fun t =>
    (((((R35 (z * (x * t))).symm).trans
      (congrArg (fun s => y * s) ((R30 (x * t)).symm))).trans
      ((R29 (x * (y * (x * t)))).symm)).trans
      (congrArg (fun s => z * (y * s)) (R39 t))).trans
      (congrArg (fun s => z * s) (R8 (x * (y * (z * t)))))
  have R50 : ∀ t : G, z * (x * (y * (z * (y * t)))) = y * (z * (x * (x * t))) := fun t =>
    ((R49 (y * t)).symm).trans
      (R42 t)
  have R52 : ∀ t : G, x * (z * (x * (y * (z * t)))) = y * (z * (x * t)) := fun t =>
    (congrArg (fun s => x * s) ((R49 t).symm)).trans
      (R7 (y * (z * (x * t))))
  have R53 : ∀ t : G, y * (z * (y * (x * (x * t)))) = x * (y * (z * (y * t))) := fun t =>
    (((R29 (x * (x * t))).symm).trans
      (congrArg (fun s => z * s) ((R50 t).symm))).trans
      (R9 (x * (y * (z * (y * t)))))
  have R54 : ∀ t : G, y * (x * (y * (z * (y * t)))) = z * (y * (x * (x * t))) := fun t =>
    (congrArg (fun s => y * s) ((R53 t).symm)).trans
      (R8 (z * (y * (x * (x * t)))))
  have R55 : ∀ t : G, x * (z * (x * (x * (z * t)))) = x * (x * (z * (x * t))) := fun t =>
    (((((congrArg (fun s => x * s) ((R33 (z * t)).symm)).trans
      (congrArg (fun s => x * (x * s)) ((R48 (z * t)).symm))).trans
      (congrArg (fun s => x * (x * (y * (x * s)))) ((R49 t).symm))).trans
      (R21 (x * (y * (z * (x * t)))))).trans
      (R35 (y * (z * (x * t))))).trans
      (congrArg (fun s => x * (x * s)) (R8 (z * (x * t))))
  have R57 : ∀ t : G, z * (x * (x * (z * t))) = x * (z * (x * t)) := fun t =>
    (((R7 (z * (x * (x * (z * t))))).symm).trans
      (congrArg (fun s => x * (x * s)) (R55 t))).trans
      (R7 (x * (z * (x * t))))
  have R58 : ∀ t : G, z * (x * (z * (x * t))) = x * (x * (z * t)) := fun t =>
    (congrArg (fun s => z * s) ((R57 t).symm)).trans
      (R9 (x * (x * (z * t))))
  have R59 : ∀ t : G, y * (x * (x * (z * (y * (x * (x * t)))))) = x * (x * (y * (x * (z * (y * t))))) := fun t =>
    (((R24 (z * (y * (x * (x * t))))).symm).trans
      (congrArg (fun s => x * (y * (x * s))) (R53 t))).trans
      (congrArg (fun s => x * s) (R36 (z * (y * t))))
  have R60 : ∀ t : G, x * (y * (x * (x * (z * (y * t))))) = x * (x * (z * (y * (x * (x * t))))) := fun t =>
    (((R36 (x * (z * (y * t)))).symm).trans
      (congrArg (fun s => y * s) ((R59 t).symm))).trans
      (R8 (x * (x * (z * (y * (x * (x * t)))))))
  have R61 : ∀ t : G, y * (x * (x * (z * (y * t)))) = x * (z * (y * (x * (x * t)))) := fun t =>
    (((R7 (y * (x * (x * (z * (y * t)))))).symm).trans
      (congrArg (fun s => x * (x * s)) (R60 t))).trans
      (R7 (x * (z * (y * (x * (x * t))))))
  have R62 : ∀ t : G, x * (x * (y * (x * (z * (y * t))))) = x * (z * (y * (x * t))) := fun t =>
    (((R59 t).symm).trans
      (R61 (x * (x * t)))).trans
      (congrArg (fun s => x * (z * (y * s))) (R7 (x * t)))
  have R63 : ∀ t : G, x * (y * (x * (z * (y * t)))) = z * (y * (x * t)) := fun t =>
    (((R7 (x * (y * (x * (z * (y * t)))))).symm).trans
      (congrArg (fun s => x * (x * s)) (R62 t))).trans
      (R7 (z * (y * (x * t))))
  have R64 : ∀ t : G, x * (x * (z * (y * (x * t)))) = y * (x * (z * (y * t))) := fun t =>
    (congrArg (fun s => x * s) ((R62 t).symm)).trans
      (R7 (y * (x * (z * (y * t)))))
  have R66 : ∀ t : G, x * (x * (y * (z * (y * (x * t))))) = x * (y * (z * (y * t))) := fun t =>
    (((((R35 (z * (y * (x * t)))).symm).trans
      ((R21 (x * (z * (y * (x * t))))).symm)).trans
      (congrArg (fun s => x * (x * (y * (x * s)))) (R64 t))).trans
      (congrArg (fun s => x * s) (R24 (x * (z * (y * t)))))).trans
      (congrArg (fun s => x * (y * s)) (R7 (z * (y * t))))
  have R67 : ∀ t : G, x * (y * (z * (y * (x * t)))) = y * (z * (y * t)) := fun t =>
    (((R7 (x * (y * (z * (y * (x * t)))))).symm).trans
      (congrArg (fun s => x * (x * s)) (R66 t))).trans
      (R7 (y * (z * (y * t))))
  have R68 : ∀ t : G, x * (x * (y * (z * (y * t)))) = y * (z * (y * (x * t))) := fun t =>
    (congrArg (fun s => x * s) ((R66 t).symm)).trans
      (R7 (y * (z * (y * (x * t)))))
  have R69 : ∀ t : G, y * (z * (y * (x * (z * t)))) = x * (x * (z * (y * t))) := fun t =>
    (((R29 (x * (z * t))).symm).trans
      (congrArg (fun s => z * s) (R44 t))).trans
      (R58 (y * t))
  have R70 : ∀ t : G, x * (z * (y * (x * (x * t)))) = z * (y * (x * (z * t))) := fun t =>
    (((R61 t).symm).trans
      (congrArg (fun s => y * s) ((R69 t).symm))).trans
      (R8 (z * (y * (x * (z * t)))))
  have R71 : ∀ t : G, y * (x * (x * (z * (y * t)))) = z * (y * (x * (z * t))) := fun t =>
    (R61 t).trans
      (R70 t)
  have R72 : ∀ t : G, z * (y * (x * (x * (z * t)))) = y * (x * (z * (y * t))) := fun t =>
    ((((R63 (x * (z * t))).symm).trans
      (congrArg (fun s => x * (y * (x * s))) ((R71 t).symm))).trans
      (R24 (x * (x * (z * (y * t)))))).trans
      (congrArg (fun s => y * s) (R7 (x * (z * (y * t)))))
  have R73 : ∀ t : G, z * (y * (x * (z * (y * t)))) = y * (x * (x * (z * t))) := fun t =>
    (congrArg (fun s => z * s) ((R72 t).symm)).trans
      (R9 (y * (x * (x * (z * t)))))
  have R74 : ∀ t : G, z * (y * (x * (z * (x * t)))) = x * (z * (y * t)) := fun t =>
    ((((congrArg (fun s => z * (y * s)) ((R57 t).symm)).trans
      (R29 (x * (x * (z * t))))).trans
      (R53 (z * t))).trans
      (congrArg (fun s => x * (y * s)) (R29 t))).trans
      (congrArg (fun s => x * s) (R8 (z * (y * t))))
  have R75 : ∀ t : G, z * (x * (z * (y * t))) = y * (x * (z * (x * t))) := fun t =>
    (congrArg (fun s => z * s) ((R74 t).symm)).trans
      (R9 (y * (x * (z * (x * t)))))
  have R76 : ∀ t : G, x * (y * (x * (z * (x * t)))) = z * (x * (x * (y * t))) := fun t =>
    ((R30 (x * t)).symm).trans
      (congrArg (fun s => z * s) (R35 t))
  have R77 : ∀ t : G, y * (x * (x * (z * (x * (y * t))))) = x * (z * (x * (x * (y * (x * t))))) := fun t =>
    ((R45 t).symm).trans
      (congrArg (fun s => x * s) (R76 (x * t)))
  have R78 : ∀ t : G, y * (x * (y * (z * (x * (y * t))))) = z * (x * (x * (y * (x * t)))) := fun t =>
    (R46 t).trans
      (R76 (x * t))
  have R80 : ∀ t : G, y * (z * (x * (x * (y * (x * t))))) = x * (y * (z * (x * (y * t)))) := fun t =>
    (congrArg (fun s => y * s) ((R78 t).symm)).trans
      (R8 (x * (y * (z * (x * (y * t))))))
  have R81 : ∀ t : G, z * (x * (y * (z * (x * (y * t))))) = x * (y * (z * (x * t))) := fun t =>
    (((congrArg (fun s => z * s) ((R80 t).symm)).trans
      (R29 (x * (x * (y * (x * t)))))).trans
      (R53 (y * (x * t)))).trans
      (congrArg (fun s => x * (y * (z * s))) (R8 (x * t)))
  have R82 : ∀ t : G, z * (x * (y * (z * (x * t)))) = x * (y * (z * (x * (y * t)))) := fun t =>
    (congrArg (fun s => z * s) ((R81 t).symm)).trans
      (R9 (x * (y * (z * (x * (y * t))))))
  have R83 : ∀ t : G, y * (x * (z * (y * (x * t)))) = x * (z * (y * (x * (z * t)))) := fun t =>
    (((((((R64 (x * t)).symm).trans
      ((R58 (y * (x * (x * t)))).symm)).trans
      ((R31 (x * (y * (x * (x * t))))).symm)).trans
      (congrArg (fun s => x * (x * (z * (x * s)))) (R21 t))).trans
      (congrArg (fun s => x * (x * s)) (R39 (y * t)))).trans
      (congrArg (fun s => x * s) (R24 (z * (y * t))))).trans
      (congrArg (fun s => x * s) (R71 t))
  have R84 : ∀ t : G, y * (x * (z * (x * (x * (y * t))))) = x * (y * (x * (x * (z * (x * t))))) := fun t =>
    (((((R75 (x * (y * t))).symm).trans
      ((R31 (y * (x * (y * t)))).symm)).trans
      (congrArg (fun s => x * (x * (z * (x * s)))) (R24 t))).trans
      (congrArg (fun s => x * (x * s)) (R39 (x * t)))).trans
      (congrArg (fun s => x * s) (R24 (z * (x * t))))
  have R85 : ∀ t : G, y * (z * (x * (x * (y * t)))) = z * (x * (y * (z * t))) := fun t =>
    ((((((congrArg (fun s => y * s) ((R7 (z * (x * (x * (y * t))))).symm)).trans
      ((R24 (x * (z * (x * (x * (y * t)))))).symm)).trans
      (congrArg (fun s => x * (y * (x * s))) (R84 t))).trans
      (congrArg (fun s => x * s) (R36 (x * (x * (z * (x * t))))))).trans
      (R21 (x * (z * (x * t))))).trans
      (R35 (z * (x * t)))).trans
      (R49 t)
  have R86 : ∀ t : G, y * (z * (x * (y * (z * t)))) = z * (x * (x * (y * t))) := fun t =>
    (congrArg (fun s => y * s) ((R85 t).symm)).trans
      (R8 (z * (x * (x * (y * t)))))
  have R87 : ∀ t : G, x * (z * (x * (x * (y * (x * (z * t)))))) = y * (x * (y * (z * (x * t)))) := fun t =>
    ((((((R77 (z * t)).symm).trans
      ((R24 (z * (x * (y * (z * t))))).symm)).trans
      (congrArg (fun s => x * (y * (x * s))) (R86 t))).trans
      (R76 (x * (y * t)))).trans
      (congrArg (fun s => z * (x * s)) (R24 t))).trans
      (R39 (x * t))
  have R88 : ∀ t : G, z * (x * (x * (y * (x * (z * t))))) = x * (y * (x * (x * (z * (x * t))))) := fun t =>
    (((R7 (z * (x * (x * (y * (x * (z * t))))))).symm).trans
      (congrArg (fun s => x * (x * s)) (R87 t))).trans
      (congrArg (fun s => x * s) (R24 (z * (x * t))))
  have R89 : ∀ t : G, z * (x * (x * (y * (z * t)))) = y * (z * (x * (y * t))) := fun t =>
    ((((congrArg (fun s => z * (x * s)) ((R9 (x * (y * (z * t)))).symm)).trans
      ((R31 (z * (x * (y * (z * t))))).symm)).trans
      (congrArg (fun s => x * (x * (z * (x * s)))) (R52 t))).trans
      (congrArg (fun s => x * s) (R52 (x * t)))).trans
      (R40 t)
  exact ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩

/-- The 60-element coset table. -/
def a5Set {G : Type} [Group G] (x y z : G) : Set G :=
  {1, x, y, z, x * x, x * y, x * z, y * x, y * z, z * x, z * y, x * (x * y), x * (x * z), x * (y * x), x * (y * z), x * (z * x), x * (z * y), y * (x * x), y * (x * y), y * (x * z), y * (z * x), y * (z * y), z * (x * x), z * (x * y), z * (x * z), z * (y * x), x * (x * (y * x)), x * (x * (y * z)), x * (x * (z * x)), x * (x * (z * y)), x * (y * (x * x)), x * (y * (x * z)), x * (y * (z * x)), x * (y * (z * y)), x * (z * (x * x)), x * (z * (x * y)), x * (z * (y * x)), y * (x * (x * z)), y * (x * (y * z)), y * (x * (z * x)), y * (x * (z * y)), y * (z * (x * x)), y * (z * (x * y)), y * (z * (y * x)), z * (x * (x * y)), z * (x * (y * z)), z * (y * (x * x)), z * (y * (x * z)), x * (x * (y * (x * z))), x * (x * (z * (x * y))), x * (y * (x * (x * z))), x * (y * (z * (x * y))), x * (z * (x * (x * y))), x * (z * (y * (x * z))), y * (x * (x * (z * x))), y * (x * (y * (z * x))), y * (x * (z * (x * x))), z * (x * (x * (y * x))), x * (y * (x * (x * (z * x)))), x * (z * (x * (x * (y * x))))}

theorem a5Set_mul_x_c1 {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s : G, (s = 1 ∨ s = x ∨ s = y ∨ s = z ∨ s = x * x ∨ s = x * y ∨ s = x * z ∨ s = y * x ∨ s = y * z ∨ s = z * x ∨ s = z * y ∨ s = x * (x * y) ∨ s = x * (x * z) ∨ s = x * (y * x) ∨ s = x * (y * z)) → s * x ∈ a5Set x y z := by
  obtain ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩ := h
  have R7' := R7 1
  simp only [mul_one] at R7'
  have R8' := R8 1
  simp only [mul_one] at R8'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R21' := R21 1
  simp only [mul_one] at R21'
  have R24' := R24 1
  simp only [mul_one] at R24'
  have R29' := R29 1
  simp only [mul_one] at R29'
  have R30' := R30 1
  simp only [mul_one] at R30'
  have R31' := R31 1
  simp only [mul_one] at R31'
  have R33' := R33 1
  simp only [mul_one] at R33'
  have R35' := R35 1
  simp only [mul_one] at R35'
  have R36' := R36 1
  simp only [mul_one] at R36'
  have R39' := R39 1
  simp only [mul_one] at R39'
  have R40' := R40 1
  simp only [mul_one] at R40'
  have R44' := R44 1
  simp only [mul_one] at R44'
  have R48' := R48 1
  simp only [mul_one] at R48'
  have R49' := R49 1
  simp only [mul_one] at R49'
  have R50' := R50 1
  simp only [mul_one] at R50'
  have R52' := R52 1
  simp only [mul_one] at R52'
  have R53' := R53 1
  simp only [mul_one] at R53'
  have R54' := R54 1
  simp only [mul_one] at R54'
  have R57' := R57 1
  simp only [mul_one] at R57'
  have R58' := R58 1
  simp only [mul_one] at R58'
  have R63' := R63 1
  simp only [mul_one] at R63'
  have R64' := R64 1
  simp only [mul_one] at R64'
  have R67' := R67 1
  simp only [mul_one] at R67'
  have R68' := R68 1
  simp only [mul_one] at R68'
  have R69' := R69 1
  simp only [mul_one] at R69'
  have R70' := R70 1
  simp only [mul_one] at R70'
  have R71' := R71 1
  simp only [mul_one] at R71'
  have R72' := R72 1
  simp only [mul_one] at R72'
  have R73' := R73 1
  simp only [mul_one] at R73'
  have R74' := R74 1
  simp only [mul_one] at R74'
  have R75' := R75 1
  simp only [mul_one] at R75'
  have R76' := R76 1
  simp only [mul_one] at R76'
  have R77' := R77 1
  simp only [mul_one] at R77'
  have R78' := R78 1
  simp only [mul_one] at R78'
  have R82' := R82 1
  simp only [mul_one] at R82'
  have R83' := R83 1
  simp only [mul_one] at R83'
  have R84' := R84 1
  simp only [mul_one] at R84'
  have R85' := R85 1
  simp only [mul_one] at R85'
  have R86' := R86 1
  simp only [mul_one] at R86'
  have R88' := R88 1
  simp only [mul_one] at R88'
  have R89' := R89 1
  simp only [mul_one] at R89'
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R7, R7', R8, R8', R9, R9', R21, R21', R24, R24', R29, R29', R30, R30', R31, R31', R33, R33', R35, R35', R36, R36', R39, R39', R40, R40', R44, R44', R48, R48', R49, R49', R50, R50', R52, R52', R53, R53', R54, R54', R57, R57', R58, R58', R63, R63', R64, R64', R67, R67', R68, R68', R69, R69', R70, R70', R71, R71', R72, R72', R73, R73', R74, R74', R75, R75', R76, R76', R77, R77', R78, R78', R82, R82', R83, R83', R84, R84', R85, R85', R86, R86', R88, R88', R89, R89', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem a5Set_mul_x_c2 {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s : G, (s = x * (z * x) ∨ s = x * (z * y) ∨ s = y * (x * x) ∨ s = y * (x * y) ∨ s = y * (x * z) ∨ s = y * (z * x) ∨ s = y * (z * y) ∨ s = z * (x * x) ∨ s = z * (x * y) ∨ s = z * (x * z) ∨ s = z * (y * x) ∨ s = x * (x * (y * x)) ∨ s = x * (x * (y * z)) ∨ s = x * (x * (z * x)) ∨ s = x * (x * (z * y))) → s * x ∈ a5Set x y z := by
  obtain ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩ := h
  have R7' := R7 1
  simp only [mul_one] at R7'
  have R8' := R8 1
  simp only [mul_one] at R8'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R21' := R21 1
  simp only [mul_one] at R21'
  have R24' := R24 1
  simp only [mul_one] at R24'
  have R29' := R29 1
  simp only [mul_one] at R29'
  have R30' := R30 1
  simp only [mul_one] at R30'
  have R31' := R31 1
  simp only [mul_one] at R31'
  have R33' := R33 1
  simp only [mul_one] at R33'
  have R35' := R35 1
  simp only [mul_one] at R35'
  have R36' := R36 1
  simp only [mul_one] at R36'
  have R39' := R39 1
  simp only [mul_one] at R39'
  have R40' := R40 1
  simp only [mul_one] at R40'
  have R44' := R44 1
  simp only [mul_one] at R44'
  have R48' := R48 1
  simp only [mul_one] at R48'
  have R49' := R49 1
  simp only [mul_one] at R49'
  have R50' := R50 1
  simp only [mul_one] at R50'
  have R52' := R52 1
  simp only [mul_one] at R52'
  have R53' := R53 1
  simp only [mul_one] at R53'
  have R54' := R54 1
  simp only [mul_one] at R54'
  have R57' := R57 1
  simp only [mul_one] at R57'
  have R58' := R58 1
  simp only [mul_one] at R58'
  have R63' := R63 1
  simp only [mul_one] at R63'
  have R64' := R64 1
  simp only [mul_one] at R64'
  have R67' := R67 1
  simp only [mul_one] at R67'
  have R68' := R68 1
  simp only [mul_one] at R68'
  have R69' := R69 1
  simp only [mul_one] at R69'
  have R70' := R70 1
  simp only [mul_one] at R70'
  have R71' := R71 1
  simp only [mul_one] at R71'
  have R72' := R72 1
  simp only [mul_one] at R72'
  have R73' := R73 1
  simp only [mul_one] at R73'
  have R74' := R74 1
  simp only [mul_one] at R74'
  have R75' := R75 1
  simp only [mul_one] at R75'
  have R76' := R76 1
  simp only [mul_one] at R76'
  have R77' := R77 1
  simp only [mul_one] at R77'
  have R78' := R78 1
  simp only [mul_one] at R78'
  have R82' := R82 1
  simp only [mul_one] at R82'
  have R83' := R83 1
  simp only [mul_one] at R83'
  have R84' := R84 1
  simp only [mul_one] at R84'
  have R85' := R85 1
  simp only [mul_one] at R85'
  have R86' := R86 1
  simp only [mul_one] at R86'
  have R88' := R88 1
  simp only [mul_one] at R88'
  have R89' := R89 1
  simp only [mul_one] at R89'
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R7, R7', R8, R8', R9, R9', R21, R21', R24, R24', R29, R29', R30, R30', R31, R31', R33, R33', R35, R35', R36, R36', R39, R39', R40, R40', R44, R44', R48, R48', R49, R49', R50, R50', R52, R52', R53, R53', R54, R54', R57, R57', R58, R58', R63, R63', R64, R64', R67, R67', R68, R68', R69, R69', R70, R70', R71, R71', R72, R72', R73, R73', R74, R74', R75, R75', R76, R76', R77, R77', R78, R78', R82, R82', R83, R83', R84, R84', R85, R85', R86, R86', R88, R88', R89, R89', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem a5Set_mul_x_c3 {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s : G, (s = x * (y * (x * x)) ∨ s = x * (y * (x * z)) ∨ s = x * (y * (z * x)) ∨ s = x * (y * (z * y)) ∨ s = x * (z * (x * x)) ∨ s = x * (z * (x * y)) ∨ s = x * (z * (y * x)) ∨ s = y * (x * (x * z)) ∨ s = y * (x * (y * z)) ∨ s = y * (x * (z * x)) ∨ s = y * (x * (z * y)) ∨ s = y * (z * (x * x)) ∨ s = y * (z * (x * y)) ∨ s = y * (z * (y * x)) ∨ s = z * (x * (x * y))) → s * x ∈ a5Set x y z := by
  obtain ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩ := h
  have R7' := R7 1
  simp only [mul_one] at R7'
  have R8' := R8 1
  simp only [mul_one] at R8'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R21' := R21 1
  simp only [mul_one] at R21'
  have R24' := R24 1
  simp only [mul_one] at R24'
  have R29' := R29 1
  simp only [mul_one] at R29'
  have R30' := R30 1
  simp only [mul_one] at R30'
  have R31' := R31 1
  simp only [mul_one] at R31'
  have R33' := R33 1
  simp only [mul_one] at R33'
  have R35' := R35 1
  simp only [mul_one] at R35'
  have R36' := R36 1
  simp only [mul_one] at R36'
  have R39' := R39 1
  simp only [mul_one] at R39'
  have R40' := R40 1
  simp only [mul_one] at R40'
  have R44' := R44 1
  simp only [mul_one] at R44'
  have R48' := R48 1
  simp only [mul_one] at R48'
  have R49' := R49 1
  simp only [mul_one] at R49'
  have R50' := R50 1
  simp only [mul_one] at R50'
  have R52' := R52 1
  simp only [mul_one] at R52'
  have R53' := R53 1
  simp only [mul_one] at R53'
  have R54' := R54 1
  simp only [mul_one] at R54'
  have R57' := R57 1
  simp only [mul_one] at R57'
  have R58' := R58 1
  simp only [mul_one] at R58'
  have R63' := R63 1
  simp only [mul_one] at R63'
  have R64' := R64 1
  simp only [mul_one] at R64'
  have R67' := R67 1
  simp only [mul_one] at R67'
  have R68' := R68 1
  simp only [mul_one] at R68'
  have R69' := R69 1
  simp only [mul_one] at R69'
  have R70' := R70 1
  simp only [mul_one] at R70'
  have R71' := R71 1
  simp only [mul_one] at R71'
  have R72' := R72 1
  simp only [mul_one] at R72'
  have R73' := R73 1
  simp only [mul_one] at R73'
  have R74' := R74 1
  simp only [mul_one] at R74'
  have R75' := R75 1
  simp only [mul_one] at R75'
  have R76' := R76 1
  simp only [mul_one] at R76'
  have R77' := R77 1
  simp only [mul_one] at R77'
  have R78' := R78 1
  simp only [mul_one] at R78'
  have R82' := R82 1
  simp only [mul_one] at R82'
  have R83' := R83 1
  simp only [mul_one] at R83'
  have R84' := R84 1
  simp only [mul_one] at R84'
  have R85' := R85 1
  simp only [mul_one] at R85'
  have R86' := R86 1
  simp only [mul_one] at R86'
  have R88' := R88 1
  simp only [mul_one] at R88'
  have R89' := R89 1
  simp only [mul_one] at R89'
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R7, R7', R8, R8', R9, R9', R21, R21', R24, R24', R29, R29', R30, R30', R31, R31', R33, R33', R35, R35', R36, R36', R39, R39', R40, R40', R44, R44', R48, R48', R49, R49', R50, R50', R52, R52', R53, R53', R54, R54', R57, R57', R58, R58', R63, R63', R64, R64', R67, R67', R68, R68', R69, R69', R70, R70', R71, R71', R72, R72', R73, R73', R74, R74', R75, R75', R76, R76', R77, R77', R78, R78', R82, R82', R83, R83', R84, R84', R85, R85', R86, R86', R88, R88', R89, R89', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem a5Set_mul_x_c4 {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s : G, (s = z * (x * (y * z)) ∨ s = z * (y * (x * x)) ∨ s = z * (y * (x * z)) ∨ s = x * (x * (y * (x * z))) ∨ s = x * (x * (z * (x * y))) ∨ s = x * (y * (x * (x * z))) ∨ s = x * (y * (z * (x * y))) ∨ s = x * (z * (x * (x * y))) ∨ s = x * (z * (y * (x * z))) ∨ s = y * (x * (x * (z * x))) ∨ s = y * (x * (y * (z * x))) ∨ s = y * (x * (z * (x * x))) ∨ s = z * (x * (x * (y * x))) ∨ s = x * (y * (x * (x * (z * x)))) ∨ s = x * (z * (x * (x * (y * x))))) → s * x ∈ a5Set x y z := by
  obtain ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩ := h
  have R7' := R7 1
  simp only [mul_one] at R7'
  have R8' := R8 1
  simp only [mul_one] at R8'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R21' := R21 1
  simp only [mul_one] at R21'
  have R24' := R24 1
  simp only [mul_one] at R24'
  have R29' := R29 1
  simp only [mul_one] at R29'
  have R30' := R30 1
  simp only [mul_one] at R30'
  have R31' := R31 1
  simp only [mul_one] at R31'
  have R33' := R33 1
  simp only [mul_one] at R33'
  have R35' := R35 1
  simp only [mul_one] at R35'
  have R36' := R36 1
  simp only [mul_one] at R36'
  have R39' := R39 1
  simp only [mul_one] at R39'
  have R40' := R40 1
  simp only [mul_one] at R40'
  have R44' := R44 1
  simp only [mul_one] at R44'
  have R48' := R48 1
  simp only [mul_one] at R48'
  have R49' := R49 1
  simp only [mul_one] at R49'
  have R50' := R50 1
  simp only [mul_one] at R50'
  have R52' := R52 1
  simp only [mul_one] at R52'
  have R53' := R53 1
  simp only [mul_one] at R53'
  have R54' := R54 1
  simp only [mul_one] at R54'
  have R57' := R57 1
  simp only [mul_one] at R57'
  have R58' := R58 1
  simp only [mul_one] at R58'
  have R63' := R63 1
  simp only [mul_one] at R63'
  have R64' := R64 1
  simp only [mul_one] at R64'
  have R67' := R67 1
  simp only [mul_one] at R67'
  have R68' := R68 1
  simp only [mul_one] at R68'
  have R69' := R69 1
  simp only [mul_one] at R69'
  have R70' := R70 1
  simp only [mul_one] at R70'
  have R71' := R71 1
  simp only [mul_one] at R71'
  have R72' := R72 1
  simp only [mul_one] at R72'
  have R73' := R73 1
  simp only [mul_one] at R73'
  have R74' := R74 1
  simp only [mul_one] at R74'
  have R75' := R75 1
  simp only [mul_one] at R75'
  have R76' := R76 1
  simp only [mul_one] at R76'
  have R77' := R77 1
  simp only [mul_one] at R77'
  have R78' := R78 1
  simp only [mul_one] at R78'
  have R82' := R82 1
  simp only [mul_one] at R82'
  have R83' := R83 1
  simp only [mul_one] at R83'
  have R84' := R84 1
  simp only [mul_one] at R84'
  have R85' := R85 1
  simp only [mul_one] at R85'
  have R86' := R86 1
  simp only [mul_one] at R86'
  have R88' := R88 1
  simp only [mul_one] at R88'
  have R89' := R89 1
  simp only [mul_one] at R89'
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R7, R7', R8, R8', R9, R9', R21, R21', R24, R24', R29, R29', R30, R30', R31, R31', R33, R33', R35, R35', R36, R36', R39, R39', R40, R40', R44, R44', R48, R48', R49, R49', R50, R50', R52, R52', R53, R53', R54, R54', R57, R57', R58, R58', R63, R63', R64, R64', R67, R67', R68, R68', R69, R69', R70, R70', R71, R71', R72, R72', R73, R73', R74, R74', R75, R75', R76, R76', R77, R77', R78, R78', R82, R82', R83, R83', R84, R84', R85, R85', R86, R86', R88, R88', R89, R89', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem a5Set_mul_x {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s ∈ a5Set x y z, s * x ∈ a5Set x y z := by
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  have hs' : (s = 1 ∨ s = x ∨ s = y ∨ s = z ∨ s = x * x ∨ s = x * y ∨ s = x * z ∨ s = y * x ∨ s = y * z ∨ s = z * x ∨ s = z * y ∨ s = x * (x * y) ∨ s = x * (x * z) ∨ s = x * (y * x) ∨ s = x * (y * z)) ∨ (s = x * (z * x) ∨ s = x * (z * y) ∨ s = y * (x * x) ∨ s = y * (x * y) ∨ s = y * (x * z) ∨ s = y * (z * x) ∨ s = y * (z * y) ∨ s = z * (x * x) ∨ s = z * (x * y) ∨ s = z * (x * z) ∨ s = z * (y * x) ∨ s = x * (x * (y * x)) ∨ s = x * (x * (y * z)) ∨ s = x * (x * (z * x)) ∨ s = x * (x * (z * y))) ∨ (s = x * (y * (x * x)) ∨ s = x * (y * (x * z)) ∨ s = x * (y * (z * x)) ∨ s = x * (y * (z * y)) ∨ s = x * (z * (x * x)) ∨ s = x * (z * (x * y)) ∨ s = x * (z * (y * x)) ∨ s = y * (x * (x * z)) ∨ s = y * (x * (y * z)) ∨ s = y * (x * (z * x)) ∨ s = y * (x * (z * y)) ∨ s = y * (z * (x * x)) ∨ s = y * (z * (x * y)) ∨ s = y * (z * (y * x)) ∨ s = z * (x * (x * y))) ∨ (s = z * (x * (y * z)) ∨ s = z * (y * (x * x)) ∨ s = z * (y * (x * z)) ∨ s = x * (x * (y * (x * z))) ∨ s = x * (x * (z * (x * y))) ∨ s = x * (y * (x * (x * z))) ∨ s = x * (y * (z * (x * y))) ∨ s = x * (z * (x * (x * y))) ∨ s = x * (z * (y * (x * z))) ∨ s = y * (x * (x * (z * x))) ∨ s = y * (x * (y * (z * x))) ∨ s = y * (x * (z * (x * x))) ∨ s = z * (x * (x * (y * x))) ∨ s = x * (y * (x * (x * (z * x)))) ∨ s = x * (z * (x * (x * (y * x))))) := by
    simpa only [or_assoc] using hs
  rcases hs' with h1 | h1 | h1 | h1
  · exact a5Set_mul_x_c1 h s h1
  · exact a5Set_mul_x_c2 h s h1
  · exact a5Set_mul_x_c3 h s h1
  · exact a5Set_mul_x_c4 h s h1

theorem a5Set_mul_y_c1 {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s : G, (s = 1 ∨ s = x ∨ s = y ∨ s = z ∨ s = x * x ∨ s = x * y ∨ s = x * z ∨ s = y * x ∨ s = y * z ∨ s = z * x ∨ s = z * y ∨ s = x * (x * y) ∨ s = x * (x * z) ∨ s = x * (y * x) ∨ s = x * (y * z)) → s * y ∈ a5Set x y z := by
  obtain ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩ := h
  have R7' := R7 1
  simp only [mul_one] at R7'
  have R8' := R8 1
  simp only [mul_one] at R8'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R21' := R21 1
  simp only [mul_one] at R21'
  have R24' := R24 1
  simp only [mul_one] at R24'
  have R29' := R29 1
  simp only [mul_one] at R29'
  have R30' := R30 1
  simp only [mul_one] at R30'
  have R31' := R31 1
  simp only [mul_one] at R31'
  have R33' := R33 1
  simp only [mul_one] at R33'
  have R35' := R35 1
  simp only [mul_one] at R35'
  have R36' := R36 1
  simp only [mul_one] at R36'
  have R39' := R39 1
  simp only [mul_one] at R39'
  have R40' := R40 1
  simp only [mul_one] at R40'
  have R44' := R44 1
  simp only [mul_one] at R44'
  have R48' := R48 1
  simp only [mul_one] at R48'
  have R49' := R49 1
  simp only [mul_one] at R49'
  have R50' := R50 1
  simp only [mul_one] at R50'
  have R52' := R52 1
  simp only [mul_one] at R52'
  have R53' := R53 1
  simp only [mul_one] at R53'
  have R54' := R54 1
  simp only [mul_one] at R54'
  have R57' := R57 1
  simp only [mul_one] at R57'
  have R58' := R58 1
  simp only [mul_one] at R58'
  have R63' := R63 1
  simp only [mul_one] at R63'
  have R64' := R64 1
  simp only [mul_one] at R64'
  have R67' := R67 1
  simp only [mul_one] at R67'
  have R68' := R68 1
  simp only [mul_one] at R68'
  have R69' := R69 1
  simp only [mul_one] at R69'
  have R70' := R70 1
  simp only [mul_one] at R70'
  have R71' := R71 1
  simp only [mul_one] at R71'
  have R72' := R72 1
  simp only [mul_one] at R72'
  have R73' := R73 1
  simp only [mul_one] at R73'
  have R74' := R74 1
  simp only [mul_one] at R74'
  have R75' := R75 1
  simp only [mul_one] at R75'
  have R76' := R76 1
  simp only [mul_one] at R76'
  have R77' := R77 1
  simp only [mul_one] at R77'
  have R78' := R78 1
  simp only [mul_one] at R78'
  have R82' := R82 1
  simp only [mul_one] at R82'
  have R83' := R83 1
  simp only [mul_one] at R83'
  have R84' := R84 1
  simp only [mul_one] at R84'
  have R85' := R85 1
  simp only [mul_one] at R85'
  have R86' := R86 1
  simp only [mul_one] at R86'
  have R88' := R88 1
  simp only [mul_one] at R88'
  have R89' := R89 1
  simp only [mul_one] at R89'
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R7, R7', R8, R8', R9, R9', R21, R21', R24, R24', R29, R29', R30, R30', R31, R31', R33, R33', R35, R35', R36, R36', R39, R39', R40, R40', R44, R44', R48, R48', R49, R49', R50, R50', R52, R52', R53, R53', R54, R54', R57, R57', R58, R58', R63, R63', R64, R64', R67, R67', R68, R68', R69, R69', R70, R70', R71, R71', R72, R72', R73, R73', R74, R74', R75, R75', R76, R76', R77, R77', R78, R78', R82, R82', R83, R83', R84, R84', R85, R85', R86, R86', R88, R88', R89, R89', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem a5Set_mul_y_c2 {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s : G, (s = x * (z * x) ∨ s = x * (z * y) ∨ s = y * (x * x) ∨ s = y * (x * y) ∨ s = y * (x * z) ∨ s = y * (z * x) ∨ s = y * (z * y) ∨ s = z * (x * x) ∨ s = z * (x * y) ∨ s = z * (x * z) ∨ s = z * (y * x) ∨ s = x * (x * (y * x)) ∨ s = x * (x * (y * z)) ∨ s = x * (x * (z * x)) ∨ s = x * (x * (z * y))) → s * y ∈ a5Set x y z := by
  obtain ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩ := h
  have R7' := R7 1
  simp only [mul_one] at R7'
  have R8' := R8 1
  simp only [mul_one] at R8'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R21' := R21 1
  simp only [mul_one] at R21'
  have R24' := R24 1
  simp only [mul_one] at R24'
  have R29' := R29 1
  simp only [mul_one] at R29'
  have R30' := R30 1
  simp only [mul_one] at R30'
  have R31' := R31 1
  simp only [mul_one] at R31'
  have R33' := R33 1
  simp only [mul_one] at R33'
  have R35' := R35 1
  simp only [mul_one] at R35'
  have R36' := R36 1
  simp only [mul_one] at R36'
  have R39' := R39 1
  simp only [mul_one] at R39'
  have R40' := R40 1
  simp only [mul_one] at R40'
  have R44' := R44 1
  simp only [mul_one] at R44'
  have R48' := R48 1
  simp only [mul_one] at R48'
  have R49' := R49 1
  simp only [mul_one] at R49'
  have R50' := R50 1
  simp only [mul_one] at R50'
  have R52' := R52 1
  simp only [mul_one] at R52'
  have R53' := R53 1
  simp only [mul_one] at R53'
  have R54' := R54 1
  simp only [mul_one] at R54'
  have R57' := R57 1
  simp only [mul_one] at R57'
  have R58' := R58 1
  simp only [mul_one] at R58'
  have R63' := R63 1
  simp only [mul_one] at R63'
  have R64' := R64 1
  simp only [mul_one] at R64'
  have R67' := R67 1
  simp only [mul_one] at R67'
  have R68' := R68 1
  simp only [mul_one] at R68'
  have R69' := R69 1
  simp only [mul_one] at R69'
  have R70' := R70 1
  simp only [mul_one] at R70'
  have R71' := R71 1
  simp only [mul_one] at R71'
  have R72' := R72 1
  simp only [mul_one] at R72'
  have R73' := R73 1
  simp only [mul_one] at R73'
  have R74' := R74 1
  simp only [mul_one] at R74'
  have R75' := R75 1
  simp only [mul_one] at R75'
  have R76' := R76 1
  simp only [mul_one] at R76'
  have R77' := R77 1
  simp only [mul_one] at R77'
  have R78' := R78 1
  simp only [mul_one] at R78'
  have R82' := R82 1
  simp only [mul_one] at R82'
  have R83' := R83 1
  simp only [mul_one] at R83'
  have R84' := R84 1
  simp only [mul_one] at R84'
  have R85' := R85 1
  simp only [mul_one] at R85'
  have R86' := R86 1
  simp only [mul_one] at R86'
  have R88' := R88 1
  simp only [mul_one] at R88'
  have R89' := R89 1
  simp only [mul_one] at R89'
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R7, R7', R8, R8', R9, R9', R21, R21', R24, R24', R29, R29', R30, R30', R31, R31', R33, R33', R35, R35', R36, R36', R39, R39', R40, R40', R44, R44', R48, R48', R49, R49', R50, R50', R52, R52', R53, R53', R54, R54', R57, R57', R58, R58', R63, R63', R64, R64', R67, R67', R68, R68', R69, R69', R70, R70', R71, R71', R72, R72', R73, R73', R74, R74', R75, R75', R76, R76', R77, R77', R78, R78', R82, R82', R83, R83', R84, R84', R85, R85', R86, R86', R88, R88', R89, R89', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem a5Set_mul_y_c3 {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s : G, (s = x * (y * (x * x)) ∨ s = x * (y * (x * z)) ∨ s = x * (y * (z * x)) ∨ s = x * (y * (z * y)) ∨ s = x * (z * (x * x)) ∨ s = x * (z * (x * y)) ∨ s = x * (z * (y * x)) ∨ s = y * (x * (x * z)) ∨ s = y * (x * (y * z)) ∨ s = y * (x * (z * x)) ∨ s = y * (x * (z * y)) ∨ s = y * (z * (x * x)) ∨ s = y * (z * (x * y)) ∨ s = y * (z * (y * x)) ∨ s = z * (x * (x * y))) → s * y ∈ a5Set x y z := by
  obtain ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩ := h
  have R7' := R7 1
  simp only [mul_one] at R7'
  have R8' := R8 1
  simp only [mul_one] at R8'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R21' := R21 1
  simp only [mul_one] at R21'
  have R24' := R24 1
  simp only [mul_one] at R24'
  have R29' := R29 1
  simp only [mul_one] at R29'
  have R30' := R30 1
  simp only [mul_one] at R30'
  have R31' := R31 1
  simp only [mul_one] at R31'
  have R33' := R33 1
  simp only [mul_one] at R33'
  have R35' := R35 1
  simp only [mul_one] at R35'
  have R36' := R36 1
  simp only [mul_one] at R36'
  have R39' := R39 1
  simp only [mul_one] at R39'
  have R40' := R40 1
  simp only [mul_one] at R40'
  have R44' := R44 1
  simp only [mul_one] at R44'
  have R48' := R48 1
  simp only [mul_one] at R48'
  have R49' := R49 1
  simp only [mul_one] at R49'
  have R50' := R50 1
  simp only [mul_one] at R50'
  have R52' := R52 1
  simp only [mul_one] at R52'
  have R53' := R53 1
  simp only [mul_one] at R53'
  have R54' := R54 1
  simp only [mul_one] at R54'
  have R57' := R57 1
  simp only [mul_one] at R57'
  have R58' := R58 1
  simp only [mul_one] at R58'
  have R63' := R63 1
  simp only [mul_one] at R63'
  have R64' := R64 1
  simp only [mul_one] at R64'
  have R67' := R67 1
  simp only [mul_one] at R67'
  have R68' := R68 1
  simp only [mul_one] at R68'
  have R69' := R69 1
  simp only [mul_one] at R69'
  have R70' := R70 1
  simp only [mul_one] at R70'
  have R71' := R71 1
  simp only [mul_one] at R71'
  have R72' := R72 1
  simp only [mul_one] at R72'
  have R73' := R73 1
  simp only [mul_one] at R73'
  have R74' := R74 1
  simp only [mul_one] at R74'
  have R75' := R75 1
  simp only [mul_one] at R75'
  have R76' := R76 1
  simp only [mul_one] at R76'
  have R77' := R77 1
  simp only [mul_one] at R77'
  have R78' := R78 1
  simp only [mul_one] at R78'
  have R82' := R82 1
  simp only [mul_one] at R82'
  have R83' := R83 1
  simp only [mul_one] at R83'
  have R84' := R84 1
  simp only [mul_one] at R84'
  have R85' := R85 1
  simp only [mul_one] at R85'
  have R86' := R86 1
  simp only [mul_one] at R86'
  have R88' := R88 1
  simp only [mul_one] at R88'
  have R89' := R89 1
  simp only [mul_one] at R89'
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R7, R7', R8, R8', R9, R9', R21, R21', R24, R24', R29, R29', R30, R30', R31, R31', R33, R33', R35, R35', R36, R36', R39, R39', R40, R40', R44, R44', R48, R48', R49, R49', R50, R50', R52, R52', R53, R53', R54, R54', R57, R57', R58, R58', R63, R63', R64, R64', R67, R67', R68, R68', R69, R69', R70, R70', R71, R71', R72, R72', R73, R73', R74, R74', R75, R75', R76, R76', R77, R77', R78, R78', R82, R82', R83, R83', R84, R84', R85, R85', R86, R86', R88, R88', R89, R89', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem a5Set_mul_y_c4 {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s : G, (s = z * (x * (y * z)) ∨ s = z * (y * (x * x)) ∨ s = z * (y * (x * z)) ∨ s = x * (x * (y * (x * z))) ∨ s = x * (x * (z * (x * y))) ∨ s = x * (y * (x * (x * z))) ∨ s = x * (y * (z * (x * y))) ∨ s = x * (z * (x * (x * y))) ∨ s = x * (z * (y * (x * z))) ∨ s = y * (x * (x * (z * x))) ∨ s = y * (x * (y * (z * x))) ∨ s = y * (x * (z * (x * x))) ∨ s = z * (x * (x * (y * x))) ∨ s = x * (y * (x * (x * (z * x)))) ∨ s = x * (z * (x * (x * (y * x))))) → s * y ∈ a5Set x y z := by
  obtain ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩ := h
  have R7' := R7 1
  simp only [mul_one] at R7'
  have R8' := R8 1
  simp only [mul_one] at R8'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R21' := R21 1
  simp only [mul_one] at R21'
  have R24' := R24 1
  simp only [mul_one] at R24'
  have R29' := R29 1
  simp only [mul_one] at R29'
  have R30' := R30 1
  simp only [mul_one] at R30'
  have R31' := R31 1
  simp only [mul_one] at R31'
  have R33' := R33 1
  simp only [mul_one] at R33'
  have R35' := R35 1
  simp only [mul_one] at R35'
  have R36' := R36 1
  simp only [mul_one] at R36'
  have R39' := R39 1
  simp only [mul_one] at R39'
  have R40' := R40 1
  simp only [mul_one] at R40'
  have R44' := R44 1
  simp only [mul_one] at R44'
  have R48' := R48 1
  simp only [mul_one] at R48'
  have R49' := R49 1
  simp only [mul_one] at R49'
  have R50' := R50 1
  simp only [mul_one] at R50'
  have R52' := R52 1
  simp only [mul_one] at R52'
  have R53' := R53 1
  simp only [mul_one] at R53'
  have R54' := R54 1
  simp only [mul_one] at R54'
  have R57' := R57 1
  simp only [mul_one] at R57'
  have R58' := R58 1
  simp only [mul_one] at R58'
  have R63' := R63 1
  simp only [mul_one] at R63'
  have R64' := R64 1
  simp only [mul_one] at R64'
  have R67' := R67 1
  simp only [mul_one] at R67'
  have R68' := R68 1
  simp only [mul_one] at R68'
  have R69' := R69 1
  simp only [mul_one] at R69'
  have R70' := R70 1
  simp only [mul_one] at R70'
  have R71' := R71 1
  simp only [mul_one] at R71'
  have R72' := R72 1
  simp only [mul_one] at R72'
  have R73' := R73 1
  simp only [mul_one] at R73'
  have R74' := R74 1
  simp only [mul_one] at R74'
  have R75' := R75 1
  simp only [mul_one] at R75'
  have R76' := R76 1
  simp only [mul_one] at R76'
  have R77' := R77 1
  simp only [mul_one] at R77'
  have R78' := R78 1
  simp only [mul_one] at R78'
  have R82' := R82 1
  simp only [mul_one] at R82'
  have R83' := R83 1
  simp only [mul_one] at R83'
  have R84' := R84 1
  simp only [mul_one] at R84'
  have R85' := R85 1
  simp only [mul_one] at R85'
  have R86' := R86 1
  simp only [mul_one] at R86'
  have R88' := R88 1
  simp only [mul_one] at R88'
  have R89' := R89 1
  simp only [mul_one] at R89'
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R7, R7', R8, R8', R9, R9', R21, R21', R24, R24', R29, R29', R30, R30', R31, R31', R33, R33', R35, R35', R36, R36', R39, R39', R40, R40', R44, R44', R48, R48', R49, R49', R50, R50', R52, R52', R53, R53', R54, R54', R57, R57', R58, R58', R63, R63', R64, R64', R67, R67', R68, R68', R69, R69', R70, R70', R71, R71', R72, R72', R73, R73', R74, R74', R75, R75', R76, R76', R77, R77', R78, R78', R82, R82', R83, R83', R84, R84', R85, R85', R86, R86', R88, R88', R89, R89', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem a5Set_mul_y {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s ∈ a5Set x y z, s * y ∈ a5Set x y z := by
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  have hs' : (s = 1 ∨ s = x ∨ s = y ∨ s = z ∨ s = x * x ∨ s = x * y ∨ s = x * z ∨ s = y * x ∨ s = y * z ∨ s = z * x ∨ s = z * y ∨ s = x * (x * y) ∨ s = x * (x * z) ∨ s = x * (y * x) ∨ s = x * (y * z)) ∨ (s = x * (z * x) ∨ s = x * (z * y) ∨ s = y * (x * x) ∨ s = y * (x * y) ∨ s = y * (x * z) ∨ s = y * (z * x) ∨ s = y * (z * y) ∨ s = z * (x * x) ∨ s = z * (x * y) ∨ s = z * (x * z) ∨ s = z * (y * x) ∨ s = x * (x * (y * x)) ∨ s = x * (x * (y * z)) ∨ s = x * (x * (z * x)) ∨ s = x * (x * (z * y))) ∨ (s = x * (y * (x * x)) ∨ s = x * (y * (x * z)) ∨ s = x * (y * (z * x)) ∨ s = x * (y * (z * y)) ∨ s = x * (z * (x * x)) ∨ s = x * (z * (x * y)) ∨ s = x * (z * (y * x)) ∨ s = y * (x * (x * z)) ∨ s = y * (x * (y * z)) ∨ s = y * (x * (z * x)) ∨ s = y * (x * (z * y)) ∨ s = y * (z * (x * x)) ∨ s = y * (z * (x * y)) ∨ s = y * (z * (y * x)) ∨ s = z * (x * (x * y))) ∨ (s = z * (x * (y * z)) ∨ s = z * (y * (x * x)) ∨ s = z * (y * (x * z)) ∨ s = x * (x * (y * (x * z))) ∨ s = x * (x * (z * (x * y))) ∨ s = x * (y * (x * (x * z))) ∨ s = x * (y * (z * (x * y))) ∨ s = x * (z * (x * (x * y))) ∨ s = x * (z * (y * (x * z))) ∨ s = y * (x * (x * (z * x))) ∨ s = y * (x * (y * (z * x))) ∨ s = y * (x * (z * (x * x))) ∨ s = z * (x * (x * (y * x))) ∨ s = x * (y * (x * (x * (z * x)))) ∨ s = x * (z * (x * (x * (y * x))))) := by
    simpa only [or_assoc] using hs
  rcases hs' with h1 | h1 | h1 | h1
  · exact a5Set_mul_y_c1 h s h1
  · exact a5Set_mul_y_c2 h s h1
  · exact a5Set_mul_y_c3 h s h1
  · exact a5Set_mul_y_c4 h s h1

theorem a5Set_mul_z_c1 {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s : G, (s = 1 ∨ s = x ∨ s = y ∨ s = z ∨ s = x * x ∨ s = x * y ∨ s = x * z ∨ s = y * x ∨ s = y * z ∨ s = z * x ∨ s = z * y ∨ s = x * (x * y) ∨ s = x * (x * z) ∨ s = x * (y * x) ∨ s = x * (y * z)) → s * z ∈ a5Set x y z := by
  obtain ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩ := h
  have R7' := R7 1
  simp only [mul_one] at R7'
  have R8' := R8 1
  simp only [mul_one] at R8'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R21' := R21 1
  simp only [mul_one] at R21'
  have R24' := R24 1
  simp only [mul_one] at R24'
  have R29' := R29 1
  simp only [mul_one] at R29'
  have R30' := R30 1
  simp only [mul_one] at R30'
  have R31' := R31 1
  simp only [mul_one] at R31'
  have R33' := R33 1
  simp only [mul_one] at R33'
  have R35' := R35 1
  simp only [mul_one] at R35'
  have R36' := R36 1
  simp only [mul_one] at R36'
  have R39' := R39 1
  simp only [mul_one] at R39'
  have R40' := R40 1
  simp only [mul_one] at R40'
  have R44' := R44 1
  simp only [mul_one] at R44'
  have R48' := R48 1
  simp only [mul_one] at R48'
  have R49' := R49 1
  simp only [mul_one] at R49'
  have R50' := R50 1
  simp only [mul_one] at R50'
  have R52' := R52 1
  simp only [mul_one] at R52'
  have R53' := R53 1
  simp only [mul_one] at R53'
  have R54' := R54 1
  simp only [mul_one] at R54'
  have R57' := R57 1
  simp only [mul_one] at R57'
  have R58' := R58 1
  simp only [mul_one] at R58'
  have R63' := R63 1
  simp only [mul_one] at R63'
  have R64' := R64 1
  simp only [mul_one] at R64'
  have R67' := R67 1
  simp only [mul_one] at R67'
  have R68' := R68 1
  simp only [mul_one] at R68'
  have R69' := R69 1
  simp only [mul_one] at R69'
  have R70' := R70 1
  simp only [mul_one] at R70'
  have R71' := R71 1
  simp only [mul_one] at R71'
  have R72' := R72 1
  simp only [mul_one] at R72'
  have R73' := R73 1
  simp only [mul_one] at R73'
  have R74' := R74 1
  simp only [mul_one] at R74'
  have R75' := R75 1
  simp only [mul_one] at R75'
  have R76' := R76 1
  simp only [mul_one] at R76'
  have R77' := R77 1
  simp only [mul_one] at R77'
  have R78' := R78 1
  simp only [mul_one] at R78'
  have R82' := R82 1
  simp only [mul_one] at R82'
  have R83' := R83 1
  simp only [mul_one] at R83'
  have R84' := R84 1
  simp only [mul_one] at R84'
  have R85' := R85 1
  simp only [mul_one] at R85'
  have R86' := R86 1
  simp only [mul_one] at R86'
  have R88' := R88 1
  simp only [mul_one] at R88'
  have R89' := R89 1
  simp only [mul_one] at R89'
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R7, R7', R8, R8', R9, R9', R21, R21', R24, R24', R29, R29', R30, R30', R31, R31', R33, R33', R35, R35', R36, R36', R39, R39', R40, R40', R44, R44', R48, R48', R49, R49', R50, R50', R52, R52', R53, R53', R54, R54', R57, R57', R58, R58', R63, R63', R64, R64', R67, R67', R68, R68', R69, R69', R70, R70', R71, R71', R72, R72', R73, R73', R74, R74', R75, R75', R76, R76', R77, R77', R78, R78', R82, R82', R83, R83', R84, R84', R85, R85', R86, R86', R88, R88', R89, R89', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem a5Set_mul_z_c2 {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s : G, (s = x * (z * x) ∨ s = x * (z * y) ∨ s = y * (x * x) ∨ s = y * (x * y) ∨ s = y * (x * z) ∨ s = y * (z * x) ∨ s = y * (z * y) ∨ s = z * (x * x) ∨ s = z * (x * y) ∨ s = z * (x * z) ∨ s = z * (y * x) ∨ s = x * (x * (y * x)) ∨ s = x * (x * (y * z)) ∨ s = x * (x * (z * x)) ∨ s = x * (x * (z * y))) → s * z ∈ a5Set x y z := by
  obtain ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩ := h
  have R7' := R7 1
  simp only [mul_one] at R7'
  have R8' := R8 1
  simp only [mul_one] at R8'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R21' := R21 1
  simp only [mul_one] at R21'
  have R24' := R24 1
  simp only [mul_one] at R24'
  have R29' := R29 1
  simp only [mul_one] at R29'
  have R30' := R30 1
  simp only [mul_one] at R30'
  have R31' := R31 1
  simp only [mul_one] at R31'
  have R33' := R33 1
  simp only [mul_one] at R33'
  have R35' := R35 1
  simp only [mul_one] at R35'
  have R36' := R36 1
  simp only [mul_one] at R36'
  have R39' := R39 1
  simp only [mul_one] at R39'
  have R40' := R40 1
  simp only [mul_one] at R40'
  have R44' := R44 1
  simp only [mul_one] at R44'
  have R48' := R48 1
  simp only [mul_one] at R48'
  have R49' := R49 1
  simp only [mul_one] at R49'
  have R50' := R50 1
  simp only [mul_one] at R50'
  have R52' := R52 1
  simp only [mul_one] at R52'
  have R53' := R53 1
  simp only [mul_one] at R53'
  have R54' := R54 1
  simp only [mul_one] at R54'
  have R57' := R57 1
  simp only [mul_one] at R57'
  have R58' := R58 1
  simp only [mul_one] at R58'
  have R63' := R63 1
  simp only [mul_one] at R63'
  have R64' := R64 1
  simp only [mul_one] at R64'
  have R67' := R67 1
  simp only [mul_one] at R67'
  have R68' := R68 1
  simp only [mul_one] at R68'
  have R69' := R69 1
  simp only [mul_one] at R69'
  have R70' := R70 1
  simp only [mul_one] at R70'
  have R71' := R71 1
  simp only [mul_one] at R71'
  have R72' := R72 1
  simp only [mul_one] at R72'
  have R73' := R73 1
  simp only [mul_one] at R73'
  have R74' := R74 1
  simp only [mul_one] at R74'
  have R75' := R75 1
  simp only [mul_one] at R75'
  have R76' := R76 1
  simp only [mul_one] at R76'
  have R77' := R77 1
  simp only [mul_one] at R77'
  have R78' := R78 1
  simp only [mul_one] at R78'
  have R82' := R82 1
  simp only [mul_one] at R82'
  have R83' := R83 1
  simp only [mul_one] at R83'
  have R84' := R84 1
  simp only [mul_one] at R84'
  have R85' := R85 1
  simp only [mul_one] at R85'
  have R86' := R86 1
  simp only [mul_one] at R86'
  have R88' := R88 1
  simp only [mul_one] at R88'
  have R89' := R89 1
  simp only [mul_one] at R89'
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R7, R7', R8, R8', R9, R9', R21, R21', R24, R24', R29, R29', R30, R30', R31, R31', R33, R33', R35, R35', R36, R36', R39, R39', R40, R40', R44, R44', R48, R48', R49, R49', R50, R50', R52, R52', R53, R53', R54, R54', R57, R57', R58, R58', R63, R63', R64, R64', R67, R67', R68, R68', R69, R69', R70, R70', R71, R71', R72, R72', R73, R73', R74, R74', R75, R75', R76, R76', R77, R77', R78, R78', R82, R82', R83, R83', R84, R84', R85, R85', R86, R86', R88, R88', R89, R89', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem a5Set_mul_z_c3 {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s : G, (s = x * (y * (x * x)) ∨ s = x * (y * (x * z)) ∨ s = x * (y * (z * x)) ∨ s = x * (y * (z * y)) ∨ s = x * (z * (x * x)) ∨ s = x * (z * (x * y)) ∨ s = x * (z * (y * x)) ∨ s = y * (x * (x * z)) ∨ s = y * (x * (y * z)) ∨ s = y * (x * (z * x)) ∨ s = y * (x * (z * y)) ∨ s = y * (z * (x * x)) ∨ s = y * (z * (x * y)) ∨ s = y * (z * (y * x)) ∨ s = z * (x * (x * y))) → s * z ∈ a5Set x y z := by
  obtain ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩ := h
  have R7' := R7 1
  simp only [mul_one] at R7'
  have R8' := R8 1
  simp only [mul_one] at R8'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R21' := R21 1
  simp only [mul_one] at R21'
  have R24' := R24 1
  simp only [mul_one] at R24'
  have R29' := R29 1
  simp only [mul_one] at R29'
  have R30' := R30 1
  simp only [mul_one] at R30'
  have R31' := R31 1
  simp only [mul_one] at R31'
  have R33' := R33 1
  simp only [mul_one] at R33'
  have R35' := R35 1
  simp only [mul_one] at R35'
  have R36' := R36 1
  simp only [mul_one] at R36'
  have R39' := R39 1
  simp only [mul_one] at R39'
  have R40' := R40 1
  simp only [mul_one] at R40'
  have R44' := R44 1
  simp only [mul_one] at R44'
  have R48' := R48 1
  simp only [mul_one] at R48'
  have R49' := R49 1
  simp only [mul_one] at R49'
  have R50' := R50 1
  simp only [mul_one] at R50'
  have R52' := R52 1
  simp only [mul_one] at R52'
  have R53' := R53 1
  simp only [mul_one] at R53'
  have R54' := R54 1
  simp only [mul_one] at R54'
  have R57' := R57 1
  simp only [mul_one] at R57'
  have R58' := R58 1
  simp only [mul_one] at R58'
  have R63' := R63 1
  simp only [mul_one] at R63'
  have R64' := R64 1
  simp only [mul_one] at R64'
  have R67' := R67 1
  simp only [mul_one] at R67'
  have R68' := R68 1
  simp only [mul_one] at R68'
  have R69' := R69 1
  simp only [mul_one] at R69'
  have R70' := R70 1
  simp only [mul_one] at R70'
  have R71' := R71 1
  simp only [mul_one] at R71'
  have R72' := R72 1
  simp only [mul_one] at R72'
  have R73' := R73 1
  simp only [mul_one] at R73'
  have R74' := R74 1
  simp only [mul_one] at R74'
  have R75' := R75 1
  simp only [mul_one] at R75'
  have R76' := R76 1
  simp only [mul_one] at R76'
  have R77' := R77 1
  simp only [mul_one] at R77'
  have R78' := R78 1
  simp only [mul_one] at R78'
  have R82' := R82 1
  simp only [mul_one] at R82'
  have R83' := R83 1
  simp only [mul_one] at R83'
  have R84' := R84 1
  simp only [mul_one] at R84'
  have R85' := R85 1
  simp only [mul_one] at R85'
  have R86' := R86 1
  simp only [mul_one] at R86'
  have R88' := R88 1
  simp only [mul_one] at R88'
  have R89' := R89 1
  simp only [mul_one] at R89'
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R7, R7', R8, R8', R9, R9', R21, R21', R24, R24', R29, R29', R30, R30', R31, R31', R33, R33', R35, R35', R36, R36', R39, R39', R40, R40', R44, R44', R48, R48', R49, R49', R50, R50', R52, R52', R53, R53', R54, R54', R57, R57', R58, R58', R63, R63', R64, R64', R67, R67', R68, R68', R69, R69', R70, R70', R71, R71', R72, R72', R73, R73', R74, R74', R75, R75', R76, R76', R77, R77', R78, R78', R82, R82', R83, R83', R84, R84', R85, R85', R86, R86', R88, R88', R89, R89', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem a5Set_mul_z_c4 {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s : G, (s = z * (x * (y * z)) ∨ s = z * (y * (x * x)) ∨ s = z * (y * (x * z)) ∨ s = x * (x * (y * (x * z))) ∨ s = x * (x * (z * (x * y))) ∨ s = x * (y * (x * (x * z))) ∨ s = x * (y * (z * (x * y))) ∨ s = x * (z * (x * (x * y))) ∨ s = x * (z * (y * (x * z))) ∨ s = y * (x * (x * (z * x))) ∨ s = y * (x * (y * (z * x))) ∨ s = y * (x * (z * (x * x))) ∨ s = z * (x * (x * (y * x))) ∨ s = x * (y * (x * (x * (z * x)))) ∨ s = x * (z * (x * (x * (y * x))))) → s * z ∈ a5Set x y z := by
  obtain ⟨R7, R8, R9, R21, R24, R29, R30, R31, R33, R35, R36, R39, R40, R44, R48, R49, R50, R52, R53, R54, R57, R58, R63, R64, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R82, R83, R84, R85, R86, R88, R89⟩ := h
  have R7' := R7 1
  simp only [mul_one] at R7'
  have R8' := R8 1
  simp only [mul_one] at R8'
  have R9' := R9 1
  simp only [mul_one] at R9'
  have R21' := R21 1
  simp only [mul_one] at R21'
  have R24' := R24 1
  simp only [mul_one] at R24'
  have R29' := R29 1
  simp only [mul_one] at R29'
  have R30' := R30 1
  simp only [mul_one] at R30'
  have R31' := R31 1
  simp only [mul_one] at R31'
  have R33' := R33 1
  simp only [mul_one] at R33'
  have R35' := R35 1
  simp only [mul_one] at R35'
  have R36' := R36 1
  simp only [mul_one] at R36'
  have R39' := R39 1
  simp only [mul_one] at R39'
  have R40' := R40 1
  simp only [mul_one] at R40'
  have R44' := R44 1
  simp only [mul_one] at R44'
  have R48' := R48 1
  simp only [mul_one] at R48'
  have R49' := R49 1
  simp only [mul_one] at R49'
  have R50' := R50 1
  simp only [mul_one] at R50'
  have R52' := R52 1
  simp only [mul_one] at R52'
  have R53' := R53 1
  simp only [mul_one] at R53'
  have R54' := R54 1
  simp only [mul_one] at R54'
  have R57' := R57 1
  simp only [mul_one] at R57'
  have R58' := R58 1
  simp only [mul_one] at R58'
  have R63' := R63 1
  simp only [mul_one] at R63'
  have R64' := R64 1
  simp only [mul_one] at R64'
  have R67' := R67 1
  simp only [mul_one] at R67'
  have R68' := R68 1
  simp only [mul_one] at R68'
  have R69' := R69 1
  simp only [mul_one] at R69'
  have R70' := R70 1
  simp only [mul_one] at R70'
  have R71' := R71 1
  simp only [mul_one] at R71'
  have R72' := R72 1
  simp only [mul_one] at R72'
  have R73' := R73 1
  simp only [mul_one] at R73'
  have R74' := R74 1
  simp only [mul_one] at R74'
  have R75' := R75 1
  simp only [mul_one] at R75'
  have R76' := R76 1
  simp only [mul_one] at R76'
  have R77' := R77 1
  simp only [mul_one] at R77'
  have R78' := R78 1
  simp only [mul_one] at R78'
  have R82' := R82 1
  simp only [mul_one] at R82'
  have R83' := R83 1
  simp only [mul_one] at R83'
  have R84' := R84 1
  simp only [mul_one] at R84'
  have R85' := R85 1
  simp only [mul_one] at R85'
  have R86' := R86 1
  simp only [mul_one] at R86'
  have R88' := R88 1
  simp only [mul_one] at R88'
  have R89' := R89 1
  simp only [mul_one] at R89'
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [mul_assoc, one_mul, mul_one, R7, R7', R8, R8', R9, R9', R21, R21', R24, R24', R29, R29', R30, R30', R31, R31', R33, R33', R35, R35', R36, R36', R39, R39', R40, R40', R44, R44', R48, R48', R49, R49', R50, R50', R52, R52', R53, R53', R54, R54', R57, R57', R58, R58', R63, R63', R64, R64', R67, R67', R68, R68', R69, R69', R70, R70', R71, R71', R72, R72', R73, R73', R74, R74', R75, R75', R76, R76', R77, R77', R78, R78', R82, R82', R83, R83', R84, R84', R85, R85', R86, R86', R88, R88', R89, R89', Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true]

theorem a5Set_mul_z {G : Type} [Group G] {x y z : G} (h : A5Rules x y z) :
    ∀ s ∈ a5Set x y z, s * z ∈ a5Set x y z := by
  intro s hs
  simp only [a5Set, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  have hs' : (s = 1 ∨ s = x ∨ s = y ∨ s = z ∨ s = x * x ∨ s = x * y ∨ s = x * z ∨ s = y * x ∨ s = y * z ∨ s = z * x ∨ s = z * y ∨ s = x * (x * y) ∨ s = x * (x * z) ∨ s = x * (y * x) ∨ s = x * (y * z)) ∨ (s = x * (z * x) ∨ s = x * (z * y) ∨ s = y * (x * x) ∨ s = y * (x * y) ∨ s = y * (x * z) ∨ s = y * (z * x) ∨ s = y * (z * y) ∨ s = z * (x * x) ∨ s = z * (x * y) ∨ s = z * (x * z) ∨ s = z * (y * x) ∨ s = x * (x * (y * x)) ∨ s = x * (x * (y * z)) ∨ s = x * (x * (z * x)) ∨ s = x * (x * (z * y))) ∨ (s = x * (y * (x * x)) ∨ s = x * (y * (x * z)) ∨ s = x * (y * (z * x)) ∨ s = x * (y * (z * y)) ∨ s = x * (z * (x * x)) ∨ s = x * (z * (x * y)) ∨ s = x * (z * (y * x)) ∨ s = y * (x * (x * z)) ∨ s = y * (x * (y * z)) ∨ s = y * (x * (z * x)) ∨ s = y * (x * (z * y)) ∨ s = y * (z * (x * x)) ∨ s = y * (z * (x * y)) ∨ s = y * (z * (y * x)) ∨ s = z * (x * (x * y))) ∨ (s = z * (x * (y * z)) ∨ s = z * (y * (x * x)) ∨ s = z * (y * (x * z)) ∨ s = x * (x * (y * (x * z))) ∨ s = x * (x * (z * (x * y))) ∨ s = x * (y * (x * (x * z))) ∨ s = x * (y * (z * (x * y))) ∨ s = x * (z * (x * (x * y))) ∨ s = x * (z * (y * (x * z))) ∨ s = y * (x * (x * (z * x))) ∨ s = y * (x * (y * (z * x))) ∨ s = y * (x * (z * (x * x))) ∨ s = z * (x * (x * (y * x))) ∨ s = x * (y * (x * (x * (z * x)))) ∨ s = x * (z * (x * (x * (y * x))))) := by
    simpa only [or_assoc] using hs
  rcases hs' with h1 | h1 | h1 | h1
  · exact a5Set_mul_z_c1 h s h1
  · exact a5Set_mul_z_c2 h s h1
  · exact a5Set_mul_z_c3 h s h1
  · exact a5Set_mul_z_c4 h s h1

theorem finite_closure_A5 {G : Type} [Group G] (x y z : G) (hx : x ^ 3 = 1) (hy : y ^ 2 = 1)
    (hz : z ^ 2 = 1) (hyx : (y * x⁻¹) ^ 3 = 1) (hzx : (z * x⁻¹) ^ 3 = 1) (hyz : (y * z) ^ 3 = 1)
    (hr : (x * y * x * z) ^ 2 = 1) :
    Finite (Subgroup.closure ({x, y, z} : Set G)) := by
  have h := A5Rules.of_relations x y z hx hy hz hyx hzx hyz hr
  refine finite_closure_of_mul_mem _ (a5Set x y z) (by unfold a5Set; exact Set.toFinite _) (by simp [a5Set]) ?_
  intro s hs g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl
  · exact a5Set_mul_x h s hs
  · exact a5Set_mul_y h s hs
  · exact a5Set_mul_z h s hs

end AbsoluteProfiniteRigidity.Submission.D1
