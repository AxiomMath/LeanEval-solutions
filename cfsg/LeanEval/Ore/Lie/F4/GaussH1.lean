module

public import LeanEval.Ore.Lie.F4.GaussBridge

/-!
# H1': generic case of the Gauss torus reduction (proved)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag}

/-- Every simple-root coordinate of `c` is nonzero. -/
@[expose] def SimpleNe {K : Type} [Field K] (cm : Fin (nPos τ) → K) : Prop :=
  ∀ j, (∃ k : Fin τ.rank, posRootEnum τ j = Pi.single k 1) → cm j ≠ 0

variable {K : Type} [Field K]

theorem pinnedX_mem_Rad_of_ne {k : Fin τ.rank} {j : Fin (nPos τ)}
    (hj : posRootEnum τ j ≠ Pi.single k 1) (c : K) :
    pinnedX τ K (posRootEnum τ j) c ∈ Rad τ K k := by
  obtain ⟨hr, hp⟩ := posRootEnum_pos τ j
  refine pinnedX_mem_rootSpan (S := parabolicRadicalRoots τ {k}) ?_ c
  refine ⟨⟨hr, hp⟩, fun h => hj ?_⟩
  exact parabolicPosRoots_sub_single k h

theorem prod_coord (k : Fin τ.rank) (jk : Fin (nPos τ)) (hjk : posRootEnum τ jk = Pi.single k 1)
    (cp : Fin (nPos τ) → K) :
    ∀ l : List (Fin (nPos τ)), l.Nodup →
      ∃ b : K, Coord τ K k (l.map fun j => pinnedX τ K (posRootEnum τ j) (cp j)).prod b ∧
        (jk ∈ l → b = cp jk) ∧ (jk ∉ l → b = 0) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨0, ⟨1, one_mem _, by simp [xUnit_zero]⟩, fun h => absurd h (by simp),
      fun _ => rfl⟩
  | cons j l ih =>
    intro hnd
    obtain ⟨hjl, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨b, hb, hb1, hb2⟩ := ih hnd'
    by_cases hj : j = jk
    · subst hj
      have hx : Coord τ K k (pinnedX τ K (posRootEnum τ j) (cp j)) (cp j) :=
        ⟨1, one_mem _, by rw [hjk, pinnedX_single]; simp⟩
      refine ⟨cp j + b, ?_, fun _ => ?_, fun h => absurd (List.mem_cons_self) h⟩
      · simpa using hx.mul hb
      · rw [hb2 hjl]; simp
    · have hne : posRootEnum τ j ≠ Pi.single k 1 := fun e =>
        hj (posRootEnum_injective τ (e.trans hjk.symm))
      have hx : Coord τ K k (pinnedX τ K (posRootEnum τ j) (cp j)) 0 :=
        ⟨_, pinnedX_mem_Rad_of_ne hne (cp j), by simp [xUnit_zero]⟩
      refine ⟨0 + b, ?_, fun h => ?_, fun h => ?_⟩
      · simpa using hx.mul hb
      · rw [zero_add]
        exact hb1 (List.mem_of_ne_of_mem (Ne.symm hj) h)
      · rw [zero_add]
        exact hb2 (fun h' => h (List.mem_cons_of_mem _ h'))

theorem uProd_coord {cp : Fin (nPos τ) → K} (hcp : SimpleNe cp) (k : Fin τ.rank) :
    ∃ b : K, b ≠ 0 ∧ Coord τ K k (uProd K cp) b := by
  obtain ⟨jk, hjk⟩ : ∃ jk, posRootEnum τ jk = Pi.single k 1 := by
    have : (Pi.single k 1 : Fin τ.rank → ℤ) ∈ Set.range (posRootEnum τ) := by
      rw [range_posRootEnum]
      exact ⟨isRoot_single τ k, by rw [height_single]; exact one_pos⟩
    exact this
  obtain ⟨b, hb, hb1, -⟩ := prod_coord k jk hjk cp (List.finRange (nPos τ))
    (List.nodup_finRange _)
  have hmem : jk ∈ List.finRange (nPos τ) := List.mem_finRange _
  refine ⟨b, ?_, ?_⟩
  · rw [hb1 hmem]; exact hcp jk ⟨k, hjk⟩
  · rw [uProd, List.ofFn_eq_map]
    exact hb

end CFSG.LeanEval.Ore.Chev
