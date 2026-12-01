module

public import LeanEval.Ore.Sporadic.J4Two.PM

/-!
# J4-2: `P_M` has exactly the elements of `Ldat`, hence order `2^10`; it is a Sylow 2-subgroup of `M24`
-/

public section

namespace CFSG.LeanEval.Ore.J4Two

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CertificateChecks.KernelJ4Count.Stars

theorem closure_mono_right {M : Type*} [Monoid M] {s : Set M} {P : M → Prop} (h1 : P 1)
    (h : ∀ x y, y ∈ s → P x → P (x * y)) {x : M} (hx : x ∈ Submonoid.closure s) : P x :=
  Submonoid.closure_induction_right (motive := fun m _ => P m) h1 (fun x _ y hy hx => h x y hy hx) hx

theorem Ldat_length : Ldat.length = 1024 := by
  have := chkLen_true; unfold chkLen at this
  simpa using (Bool.and_eq_true_iff.1 this).1

theorem Wdat_length : Wdat.length = 1024 := by
  have := chkLen_true; unfold chkLen at this
  simpa using (Bool.and_eq_true_iff.1 this).2

theorem PM_tl_mem : ∀ x ∈ PM, ∃ k < 1024, tl x = Ldat.getD k [] := by
  have hid : idl ∈ Ldat := by
    have := chkId_true; unfold chkId at this
    simpa using (Bool.and_eq_true_iff.1 this).1
  have hcl := chkClosure_true
  intro x hx
  have hx' : x ∈ Submonoid.closure ({gP 0, gP 1, gP 2, gP 3} : Set (Equiv.Perm (Fin 24))) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]; exact hx
  refine closure_mono_right (P := fun x => ∃ k < 1024, tl x = Ldat.getD k []) ?_ ?_ hx'
  · obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hid
    refine ⟨k, by rw [← Ldat_length]; exact hk, ?_⟩
    rw [tl_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hk']
    rfl
  · intro y z hz ⟨k, hk, hy⟩
    have : ∃ j < 4, z = gP j := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [⟨0, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩, ⟨2, by norm_num, rfl⟩, ⟨3, by norm_num, rfl⟩]
    obtain ⟨j, hj, rfl⟩ := this
    have h1 := all_of (all_of hcl hk) hj
    unfold chkClosure at hcl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    refine ⟨(Idat.getD k []).getD j 0, h1.1, ?_⟩
    rw [tl_mul, hy, tl_gP, h1.2]

end CFSG.LeanEval.Ore.J4Two
