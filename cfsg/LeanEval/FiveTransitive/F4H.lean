module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

namespace F4C

variable {F : Type} [Field F]

/-- The three raising operators of the Levi on the `f`-coordinates (arrows of the spin module). -/
@[expose] def N3 (v : Fin 14 → F) : Fin 14 → F := fun i =>
  if i = 6 then v 7 else if i = 4 then v 5 else if i = 2 then v 3 else if i = 0 then v 1 else 0
@[expose] def N2 (v : Fin 14 → F) : Fin 14 → F := fun i =>
  if i = 5 then v 6 else if i = 1 then v 2 else 0
@[expose] def N1 (v : Fin 14 → F) : Fin 14 → F := fun i =>
  if i = 3 then v 5 else if i = 2 then v 4 else 0

/-- The three simple reflections on indices. -/
@[expose] def s3 : Fin 14 → Fin 14 := ![1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11, 12, 13]
@[expose] def s2 : Fin 14 → Fin 14 := ![0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12, 13]
@[expose] def s1 : Fin 14 → Fin 14 := ![0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13]

/-- The pairing on the first eight coordinates. -/
@[expose] def Bf (v w : Fin 14 → F) : F := v 0 * w 7 + v 1 * w 6 + v 2 * w 5 + v 3 * w 4 +
  v 4 * w 3 + v 5 * w 2 + v 6 * w 1 + v 7 * w 0

theorem N3_smul (t : F) (v : Fin 14 → F) : N3 (t • v) = t • N3 v := by
  funext i; simp only [N3, Pi.smul_apply]; split_ifs <;> simp
theorem N2_smul (t : F) (v : Fin 14 → F) : N2 (t • v) = t • N2 v := by
  funext i; simp only [N2, Pi.smul_apply]; split_ifs <;> simp
theorem N1_smul (t : F) (v : Fin 14 → F) : N1 (t • v) = t • N1 v := by
  funext i; simp only [N1, Pi.smul_apply]; split_ifs <;> simp

/-- Operators in a word compose inside `W`. -/
theorem comp_mem {W : AddSubgroup (Fin 14 → F)} {Na Nb : (Fin 14 → F) → (Fin 14 → F)}
    (hb : ∀ (t : F) (u : Fin 14 → F), Nb (t • u) = t • Nb u)
    (ha : ∀ v ∈ W, ∀ t : F, t • Na v ∈ W) (hbW : ∀ v ∈ W, ∀ t : F, t • Nb v ∈ W) :
    ∀ v ∈ W, ∀ t : F, t • Nb (Na v) ∈ W := by
  intro v hv t
  have h1 := ha v hv t
  have h2 := hbW _ h1 1
  rw [hb] at h2
  simpa using h2

theorem single_smul_mem {W : AddSubgroup (Fin 14 → F)} {v : Fin 14 → F} {j : Fin 14} (hvj : v j ≠ 0)
    (h : ∀ t : F, t • Pi.single (0 : Fin 14) (v j) ∈ W) : ∀ s : F, s • Pi.single (0 : Fin 14) (1 : F) ∈ W := by
  intro s
  have := h (s / v j)
  convert this using 1
  funext i
  simp only [Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp
  field_simp

/-- The pure vector `e₀` can be reached from every nonzero stable `W`. -/
theorem reach_e0 (W : AddSubgroup (Fin 14 → F))
    (h1 : ∀ v ∈ W, ∀ t : F, t • N1 v ∈ W) (h2 : ∀ v ∈ W, ∀ t : F, t • N2 v ∈ W)
    (h3 : ∀ v ∈ W, ∀ t : F, t • N3 v ∈ W)
    (hp3 : ∀ v ∈ W, (fun i => v (s3 i)) ∈ W)
    (v : Fin 14 → F) (hv : v ∈ W) (j : Fin 14) (hvj : v j ≠ 0) (hmax : ∀ i, j < i → v i = 0)
    (hj8 : j.val < 8) : ∀ s : F, s • Pi.single (0 : Fin 14) (1 : F) ∈ W := by
  have hz : ∀ i : Fin 14, j < i → v i = 0 := hmax
  have use : ∀ (A : (Fin 14 → F) → (Fin 14 → F)), (∀ v ∈ W, ∀ t : F, t • A v ∈ W) →
      A v = Pi.single 0 (v j) → ∀ s : F, s • Pi.single (0 : Fin 14) (1 : F) ∈ W := by
    intro A hA hAv
    refine single_smul_mem hvj (fun t => ?_)
    rw [← hAv]; exact hA v hv t
  fin_cases j
  · -- j = 0
    refine single_smul_mem (v := fun i => v (s3 i)) (j := 1) (by simpa [s3] using hvj) (fun t => ?_)
    have hw := hp3 v hv
    have := h3 _ hw t
    convert this using 2
    funext i
    simp only [N3, Pi.single_apply]
    fin_cases i <;> simp [s3, hz]
  · exact use N3 h3 (by funext i; fin_cases i <;> simp [N3, hz])
  · exact use (fun v => N3 (N2 v)) (comp_mem N3_smul h2 h3)
      (by funext i; fin_cases i <;> simp [N3, N2, hz])
  · exact use (fun v => N3 (N2 (N3 v))) (comp_mem N3_smul (comp_mem N2_smul h3 h2) h3)
      (by funext i; fin_cases i <;> simp [N3, N2, hz])
  · exact use (fun v => N3 (N2 (N1 v))) (comp_mem N3_smul (comp_mem N2_smul h1 h2) h3)
      (by funext i; fin_cases i <;> simp [N3, N2, N1, hz])
  · exact use (fun v => N3 (N2 (N1 (N3 v))))
      (comp_mem N3_smul (comp_mem N2_smul (comp_mem N1_smul h3 h1) h2) h3)
      (by funext i; fin_cases i <;> simp [N3, N2, N1, hz])
  · exact use (fun v => N3 (N2 (N1 (N3 (N2 v)))))
      (comp_mem N3_smul (comp_mem N2_smul (comp_mem N1_smul (comp_mem N3_smul h2 h3) h1) h2) h3)
      (by funext i; fin_cases i <;> simp [N3, N2, N1, hz])
  · exact use (fun v => N3 (N2 (N1 (N3 (N2 (N3 v))))))
      (comp_mem N3_smul (comp_mem N2_smul (comp_mem N1_smul (comp_mem N3_smul (comp_mem N2_smul h3 h2) h3) h1) h2) h3)
      (by funext i; fin_cases i <;> simp [N3, N2, N1, hz])
  all_goals exact absurd hj8 (by decide)

/-- **Irreducibility of the spin module (on `f`-coordinates).** -/
theorem irr8 (l : F →+ ZMod 2) (hl : ∃ u, l u ≠ 0) (W : AddSubgroup (Fin 14 → F))
    (hsupp : ∀ v ∈ W, ∀ i : Fin 14, 8 ≤ i.val → v i = 0)
    (hiso : ∀ v ∈ W, ∀ w ∈ W, l (Bf v w) = 0)
    (h1 : ∀ v ∈ W, ∀ t : F, t • N1 v ∈ W) (h2 : ∀ v ∈ W, ∀ t : F, t • N2 v ∈ W)
    (h3 : ∀ v ∈ W, ∀ t : F, t • N3 v ∈ W)
    (hp1 : ∀ v ∈ W, (fun i => v (s1 i)) ∈ W) (hp2 : ∀ v ∈ W, (fun i => v (s2 i)) ∈ W)
    (hp3 : ∀ v ∈ W, (fun i => v (s3 i)) ∈ W) : ∀ v ∈ W, v = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hv0⟩ := hcon
  have hne : (Finset.univ.filter fun i : Fin 14 => v i ≠ 0).Nonempty := by
    by_contra h
    apply hv0
    funext i
    by_contra hi
    exact h ⟨i, by simpa using hi⟩
  set j := (Finset.univ.filter fun i : Fin 14 => v i ≠ 0).max' hne with hjdef
  have hjmem : j ∈ (Finset.univ.filter fun i : Fin 14 => v i ≠ 0) := Finset.max'_mem _ _
  have hvj : v j ≠ 0 := by simpa using hjmem
  have hmax : ∀ i, j < i → v i = 0 := by
    intro i hi
    by_contra hvi
    have : i ∈ (Finset.univ.filter fun i : Fin 14 => v i ≠ 0) := by simpa using hvi
    exact absurd (Finset.le_max' _ i this) (not_le.2 hi)
  have hj8 : j.val < 8 := by
    by_contra h
    exact hvj (hsupp v hv j (by omega))
  have he0 := reach_e0 W h1 h2 h3 hp3 v hv j hvj hmax hj8
  have step : ∀ (σ : Fin 14 → Fin 14), (∀ w ∈ W, (fun i => w (σ i)) ∈ W) →
      ∀ (a b : Fin 14), (∀ i, σ i = a ↔ i = b) → (∀ s : F, s • Pi.single a (1 : F) ∈ W) →
      ∀ s : F, s • Pi.single b (1 : F) ∈ W := by
    intro σ hσ a b hab ha s
    have := hσ _ (ha s)
    convert this using 1
    funext i
    simp only [Pi.smul_apply, Pi.single_apply]
    by_cases h : i = b
    · subst h
      have h' := (hab i).2 rfl
      simp [h']
    · have : σ i ≠ a := fun h' => h ((hab i).1 h')
      simp [h, this]
  have e1 := step s3 hp3 0 1 (by decide) he0
  have e2 := step s2 hp2 1 2 (by decide) e1
  have e4 := step s1 hp1 2 4 (by decide) e2
  have e5 := step s3 hp3 4 5 (by decide) e4
  have e6 := step s2 hp2 5 6 (by decide) e5
  have e7 := step s3 hp3 6 7 (by decide) e6
  obtain ⟨u, hu⟩ := hl
  apply hu
  have := hiso _ (by simpa using he0 1) _ (e7 u)
  convert this using 2
  simp [Bf, Pi.single_apply]

end F4C

end CFSG.Applications.LeanEval.FiveTransitive
