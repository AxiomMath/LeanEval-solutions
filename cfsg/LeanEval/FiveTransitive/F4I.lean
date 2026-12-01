module

public import LeanEval.FiveTransitive.F4G
public import LeanEval.FiveTransitive.F4H
public import LeanEval.FiveTransitive.HRc10

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Chevalley.ExceptionalCover
open scoped commutatorElement

namespace F4C

variable {F : Type} [Field F] [CharP F 2]

/-- Product of the commutator factors. -/
@[expose] noncomputable def FL (F : Type) [Field F] (L : List (ℕ × ℕ × ℕ)) (t a : F) :
    adjointGroup Tag.F4 F :=
  (L.map fun f => pinF F (rp f.2.2) (Multiplicative.ofAdd (t ^ f.1 * a ^ f.2.1))).prod

/-- coordinates of a root element at position `k` -/
@[expose] noncomputable def fpos (F : Type) [Field F] [CharP F 2] (k : ℕ) (c : F) : Fin 14 → F :=
  (f4D1 F).f (pinF F (rp k) (Multiplicative.ofAdd c))

theorem FL_mem [Fintype F] (L : List (ℕ × ℕ × ℕ)) (hL : ∀ f ∈ L, f.2.2 ∈ S1pos) (t a : F) :
    FL F L t a ∈ (f4D1 F).E := by
  induction L with
  | nil => exact (f4D1 F).E.one_mem
  | cons f L ih =>
    simp only [FL, List.map_cons, List.prod_cons]
    refine (f4D1 F).E.mul_mem ?_ (ih (fun g hg => hL g (List.mem_cons_of_mem _ hg)))
    rcases S1pos_cases _ (hL f List.mem_cons_self) with h | ⟨i, h⟩
    · rw [h]; exact (f4D1 F).Zc_mem_E _
    · rw [← h]; exact (f4D1 F).X_mem_E i _

theorem f_FL [Fintype F] (L : List (ℕ × ℕ × ℕ)) (hL : ∀ f ∈ L, f.2.2 ∈ S1pos) (t a : F) :
    (f4D1 F).f (FL F L t a) = (L.map fun f => fpos F f.2.2 (t ^ f.1 * a ^ f.2.1)).sum := by
  induction L with
  | nil =>
    simp only [FL, List.map_nil, List.prod_nil, List.sum_nil]
    funext i; exact (f4D1 F).f_one i
  | cons f L ih =>
    have hf : pinF F (rp f.2.2) (Multiplicative.ofAdd (t ^ f.1 * a ^ f.2.1)) ∈ (f4D1 F).E := by
      rcases S1pos_cases _ (hL f List.mem_cons_self) with h | ⟨i, h⟩
      · rw [h]; exact (f4D1 F).Zc_mem_E _
      · rw [← h]; exact (f4D1 F).X_mem_E i _
    have hL' : ∀ g ∈ L, g.2.2 ∈ S1pos := fun g hg => hL g (List.mem_cons_of_mem _ hg)
    simp only [FL, List.map_cons, List.prod_cons]
    have h2 := ih hL'
    have h3 : (f4D1 F).f (pinF F (rp f.2.2) (Multiplicative.ofAdd (t ^ f.1 * a ^ f.2.1)) *
        (L.map fun f => pinF F (rp f.2.2) (Multiplicative.ofAdd (t ^ f.1 * a ^ f.2.1))).prod) =
        (f4D1 F).f (pinF F (rp f.2.2) (Multiplicative.ofAdd (t ^ f.1 * a ^ f.2.1))) +
        (f4D1 F).f (L.map fun f => pinF F (rp f.2.2) (Multiplicative.ofAdd (t ^ f.1 * a ^ f.2.1))).prod :=
      funext ((f4D1 F).f_mul hf (FL_mem L hL' t a))
    rw [h3]
    simp only [List.map_cons, List.sum_cons]
    congr 1

/-- Conjugating a radical generator by a Levi root element. -/
theorem conj_gen [Fintype F] {γ : ℕ} (hγ : γ ∈ Lpos)
    (hS : ∀ j : Fin 14, ∀ f ∈ commList γ (pos1 j), f.2.2 ∈ S1pos)
    (hne : ∀ j : Fin 14, γ ≠ pos1 j) (j : Fin 14) (t a : F) :
    pinF F (rp γ) (Multiplicative.ofAdd t) * (f4D1 F).X j a * (pinF F (rp γ) (Multiplicative.ofAdd t))⁻¹ =
      FL F (commList γ (pos1 j)) t a * (f4D1 F).X j a := by
  have hb : 24 ≤ γ ∧ γ ≤ 47 := by
    simp only [Lpos, Finset.mem_insert, Finset.mem_singleton] at hγ
    omega
  have h := tabK (F := F) hb.1 hb.2 (pos1_bounds j).1 (pos1_bounds j).2 (hne j) t a
  rw [commutatorElement_def] at h
  change _ = FL F (commList γ (pos1 j)) t a at h
  show pinF F (rp γ) (Multiplicative.ofAdd t) * pinF F (rp (pos1 j)) (Multiplicative.ofAdd a) *
    (pinF F (rp γ) (Multiplicative.ofAdd t))⁻¹ = FL F (commList γ (pos1 j)) t a *
    pinF F (rp (pos1 j)) (Multiplicative.ofAdd a)
  rw [← h]
  group

theorem fpos_pos1 [Fintype F] (m : Fin 14) (c : F) :
    fpos F (pos1 m) c = Pi.single (par1 m) ((if m.val < 8 then (1 : F) else 0) * c) := by
  unfold fpos
  have := (f4D1 F).f_X_eq m c
  exact this

theorem fpos_44 [Fintype F] (c : F) : fpos F 44 c = 0 := by
  funext i
  exact (f4D1 F).f_Zc c i

theorem fpos_24 [Fintype F] (c : F) : fpos F 24 c = Pi.single (7 : Fin 14) c := by
  have := fpos_pos1 (F := F) (0 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_26 [Fintype F] (c : F) : fpos F 26 c = Pi.single (6 : Fin 14) c := by
  have := fpos_pos1 (F := F) (1 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_29 [Fintype F] (c : F) : fpos F 29 c = Pi.single (5 : Fin 14) c := by
  have := fpos_pos1 (F := F) (2 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_31 [Fintype F] (c : F) : fpos F 31 c = Pi.single (4 : Fin 14) c := by
  have := fpos_pos1 (F := F) (3 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_36 [Fintype F] (c : F) : fpos F 36 c = Pi.single (3 : Fin 14) c := by
  have := fpos_pos1 (F := F) (4 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_38 [Fintype F] (c : F) : fpos F 38 c = Pi.single (2 : Fin 14) c := by
  have := fpos_pos1 (F := F) (5 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_41 [Fintype F] (c : F) : fpos F 41 c = Pi.single (1 : Fin 14) c := by
  have := fpos_pos1 (F := F) (6 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_43 [Fintype F] (c : F) : fpos F 43 c = Pi.single (0 : Fin 14) c := by
  have := fpos_pos1 (F := F) (7 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_32 [Fintype F] (c : F) : fpos F 32 c = 0 := by
  have := fpos_pos1 (F := F) (8 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_39 [Fintype F] (c : F) : fpos F 39 c = 0 := by
  have := fpos_pos1 (F := F) (9 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_42 [Fintype F] (c : F) : fpos F 42 c = 0 := by
  have := fpos_pos1 (F := F) (10 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_45 [Fintype F] (c : F) : fpos F 45 c = 0 := by
  have := fpos_pos1 (F := F) (11 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_46 [Fintype F] (c : F) : fpos F 46 c = 0 := by
  have := fpos_pos1 (F := F) (12 : Fin 14) c
  simpa [pos1, par1] using this

theorem fpos_47 [Fintype F] (c : F) : fpos F 47 c = 0 := by
  have := fpos_pos1 (F := F) (13 : Fin 14) c
  simpa [pos1, par1] using this

/-- The commutator lists for `γ = 25`. -/
@[expose] def cl25 : Fin 14 → List (ℕ × ℕ × ℕ) := ![[(1, 1, 26)], [], [(1, 1, 31)], [], [(1, 1, 38)], [], [(1, 1, 43)], [], [], [], [(1, 1, 44), (2, 1, 45)], [], [], []]

theorem cl25_eq : ∀ j : Fin 14, commList 25 (pos1 j) = cl25 j := by decide +kernel
theorem cl25_S : ∀ j : Fin 14, ∀ f ∈ commList 25 (pos1 j), f.2.2 ∈ S1pos := by decide +kernel
theorem ne25 : ∀ j : Fin 14, 25 ≠ pos1 j := by decide

theorem fconj25 [Fintype F] (j : Fin 14) (t a : F) :
    (f4D1 F).f (pinF F (rp 25) (Multiplicative.ofAdd t) * (f4D1 F).X j a *
        (pinF F (rp 25) (Multiplicative.ofAdd t))⁻¹) =
      (f4D1 F).f ((f4D1 F).X j a) + t • N3 ((f4D1 F).f ((f4D1 F).X j a)) := by
  rw [conj_gen (by decide) cl25_S ne25]
  rw [funext ((f4D1 F).f_mul (FL_mem _ (cl25_S j) t a) ((f4D1 F).X_mem_E j a)),
    f_FL _ (cl25_S j) t a]
  rw [cl25_eq]
  rw [(f4D1 F).f_X_eq]
  funext i
  fin_cases j <;> fin_cases i <;>
    simp [cl25, fpos_24, fpos_26, fpos_29, fpos_31, fpos_36, fpos_38, fpos_41, fpos_43, fpos_32,
      fpos_39, fpos_42, fpos_45, fpos_46, fpos_47, fpos_44, N3, Pi.single_apply, f4D1, mkD, par1]

/-- The commutator lists for `γ = 27`. -/
@[expose] def cl27 : Fin 14 → List (ℕ × ℕ × ℕ) := ![[], [(1, 1, 29), (1, 2, 32)], [], [], [], [(1, 1, 41), (1, 2, 47)], [], [], [], [(1, 1, 42)], [], [(1, 1, 46)], [], []]

theorem cl27_eq : ∀ j : Fin 14, commList 27 (pos1 j) = cl27 j := by decide +kernel
theorem cl27_S : ∀ j : Fin 14, ∀ f ∈ commList 27 (pos1 j), f.2.2 ∈ S1pos := by decide +kernel
theorem ne27 : ∀ j : Fin 14, 27 ≠ pos1 j := by decide

theorem fconj27 [Fintype F] (j : Fin 14) (t a : F) :
    (f4D1 F).f (pinF F (rp 27) (Multiplicative.ofAdd t) * (f4D1 F).X j a *
        (pinF F (rp 27) (Multiplicative.ofAdd t))⁻¹) =
      (f4D1 F).f ((f4D1 F).X j a) + t • N2 ((f4D1 F).f ((f4D1 F).X j a)) := by
  rw [conj_gen (by decide) cl27_S ne27]
  rw [funext ((f4D1 F).f_mul (FL_mem _ (cl27_S j) t a) ((f4D1 F).X_mem_E j a)),
    f_FL _ (cl27_S j) t a]
  rw [cl27_eq]
  rw [(f4D1 F).f_X_eq]
  funext i
  fin_cases j <;> fin_cases i <;>
    simp [cl27, fpos_24, fpos_26, fpos_29, fpos_31, fpos_36, fpos_38, fpos_41, fpos_43, fpos_32,
      fpos_39, fpos_42, fpos_45, fpos_46, fpos_47, fpos_44, N2, Pi.single_apply, f4D1, mkD, par1]

/-- The commutator lists for `γ = 33`. -/
@[expose] def cl33 : Fin 14 → List (ℕ × ℕ × ℕ) := ![[], [], [(1, 1, 36), (1, 2, 42)], [(1, 1, 38), (1, 2, 45)], [], [], [], [], [(1, 1, 39)], [], [], [], [(1, 1, 47)], []]

theorem cl33_eq : ∀ j : Fin 14, commList 33 (pos1 j) = cl33 j := by decide +kernel
theorem cl33_S : ∀ j : Fin 14, ∀ f ∈ commList 33 (pos1 j), f.2.2 ∈ S1pos := by decide +kernel
theorem ne33 : ∀ j : Fin 14, 33 ≠ pos1 j := by decide

theorem fconj33 [Fintype F] (j : Fin 14) (t a : F) :
    (f4D1 F).f (pinF F (rp 33) (Multiplicative.ofAdd t) * (f4D1 F).X j a *
        (pinF F (rp 33) (Multiplicative.ofAdd t))⁻¹) =
      (f4D1 F).f ((f4D1 F).X j a) + t • N1 ((f4D1 F).f ((f4D1 F).X j a)) := by
  rw [conj_gen (by decide) cl33_S ne33]
  rw [funext ((f4D1 F).f_mul (FL_mem _ (cl33_S j) t a) ((f4D1 F).X_mem_E j a)),
    f_FL _ (cl33_S j) t a]
  rw [cl33_eq]
  rw [(f4D1 F).f_X_eq]
  funext i
  fin_cases j <;> fin_cases i <;>
    simp [cl33, fpos_24, fpos_26, fpos_29, fpos_31, fpos_36, fpos_38, fpos_41, fpos_43, fpos_32,
      fpos_39, fpos_42, fpos_45, fpos_46, fpos_47, fpos_44, N1, Pi.single_apply, f4D1, mkD, par1]

theorem N3_add (v w : Fin 14 → F) : N3 (v + w) = N3 v + N3 w := by
  funext i; simp only [N3, Pi.add_apply]; split_ifs <;> simp
theorem N2_add (v w : Fin 14 → F) : N2 (v + w) = N2 v + N2 w := by
  funext i; simp only [N2, Pi.add_apply]; split_ifs <;> simp
theorem N1_add (v w : Fin 14 → F) : N1 (v + w) = N1 v + N1 w := by
  funext i; simp only [N1, Pi.add_apply]; split_ifs <;> simp

/-- `v ↦ v + t • N v` as an additive map. -/
@[expose] def Tadd (N : (Fin 14 → F) → (Fin 14 → F)) (hN : ∀ v w, N (v + w) = N v + N w) (t : F) :
    (Fin 14 → F) →+ (Fin 14 → F) :=
  AddMonoidHom.mk' (fun v => v + t • N v) (fun v w => by
    simp only [hN, smul_add]; abel)

theorem N_zero (N : (Fin 14 → F) → (Fin 14 → F)) (hN : ∀ v w, N (v + w) = N v + N w) : N 0 = 0 := by
  have := hN 0 0
  simpa using this

/-- Conjugation by a simple Levi root element acts on `E` through `v ↦ v + t N v`. -/
theorem simple_conj [Fintype F] {γ : ℕ} (hγ : γ ∈ Lpos)
    (hS : ∀ j : Fin 14, ∀ f ∈ commList γ (pos1 j), f.2.2 ∈ S1pos)
    (hne : ∀ j : Fin 14, γ ≠ pos1 j) (hZ : commList γ 44 = [])
    (N : (Fin 14 → F) → (Fin 14 → F)) (hN : ∀ v w, N (v + w) = N v + N w)
    (hf : ∀ (j : Fin 14) (t a : F), (f4D1 F).f (pinF F (rp γ) (Multiplicative.ofAdd t) * (f4D1 F).X j a *
        (pinF F (rp γ) (Multiplicative.ofAdd t))⁻¹) =
      (f4D1 F).f ((f4D1 F).X j a) + t • N ((f4D1 F).f ((f4D1 F).X j a))) (t : F) :
    ∀ e ∈ (f4D1 F).E, pinF F (rp γ) (Multiplicative.ofAdd t) * e *
        (pinF F (rp γ) (Multiplicative.ofAdd t))⁻¹ ∈ (f4D1 F).E ∧
      (f4D1 F).f (pinF F (rp γ) (Multiplicative.ofAdd t) * e *
        (pinF F (rp γ) (Multiplicative.ofAdd t))⁻¹) = Tadd N hN t ((f4D1 F).f e) := by
  refine (f4D1 F).conj_closure _ (Tadd N hN t) (fun j a => ⟨?_, ?_⟩) (fun c => ⟨?_, ?_⟩)
  · rw [conj_gen hγ hS hne]
    exact (f4D1 F).E.mul_mem (FL_mem _ (hS j) t a) ((f4D1 F).X_mem_E j a)
  · rw [hf j t a]; rfl
  · have hb : 24 ≤ γ ∧ γ ≤ 47 := by
      simp only [Lpos, Finset.mem_insert, Finset.mem_singleton] at hγ
      omega
    have h := tabK (F := F) hb.1 hb.2 (by norm_num : 24 ≤ 44) (by norm_num) (by
      simp only [Lpos, Finset.mem_insert, Finset.mem_singleton] at hγ
      omega) t c
    rw [hZ] at h
    simp only [List.map_nil, List.prod_nil] at h
    have hc : pinF F (rp γ) (Multiplicative.ofAdd t) * (f4D1 F).Zc c *
        (pinF F (rp γ) (Multiplicative.ofAdd t))⁻¹ = (f4D1 F).Zc c := by
      have := commutatorElement_eq_one_iff_commute.1 h
      change pinF F (rp γ) (Multiplicative.ofAdd t) * pinF F (rp 44) (Multiplicative.ofAdd c) = _ at this
      exact mul_inv_eq_iff_eq_mul.2 this
    rw [hc]; exact (f4D1 F).Zc_mem_E c
  · have hb : 24 ≤ γ ∧ γ ≤ 47 := by
      simp only [Lpos, Finset.mem_insert, Finset.mem_singleton] at hγ
      omega
    have h := tabK (F := F) hb.1 hb.2 (by norm_num : 24 ≤ 44) (by norm_num) (by
      simp only [Lpos, Finset.mem_insert, Finset.mem_singleton] at hγ
      omega) t c
    rw [hZ] at h
    simp only [List.map_nil, List.prod_nil] at h
    have hc : pinF F (rp γ) (Multiplicative.ofAdd t) * (f4D1 F).Zc c *
        (pinF F (rp γ) (Multiplicative.ofAdd t))⁻¹ = (f4D1 F).Zc c := by
      have := commutatorElement_eq_one_iff_commute.1 h
      exact mul_inv_eq_iff_eq_mul.2 this
    rw [hc]
    have h0 : (f4D1 F).f ((f4D1 F).Zc c) = 0 := funext ((f4D1 F).f_Zc c)
    rw [h0, map_zero]

end F4C

end CFSG.Applications.LeanEval.FiveTransitive
