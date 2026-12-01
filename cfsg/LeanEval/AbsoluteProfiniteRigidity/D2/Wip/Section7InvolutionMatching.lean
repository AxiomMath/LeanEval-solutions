module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7PermutationTransitivity

@[expose] public section

/-!
# Relator-pruned enumeration of involutions

An involution is a matching: at the first unassigned point it either has a
fixed point or pairs that point with one of the remaining points.  The search
below follows precisely this recursion.  It also checks every instance of
the mixed order-three relation as soon as all three values of the partial
matching occurring in that instance have been assigned.  Thus the large
list of all involutions is never constructed.

The completeness theorem is independent of the concrete degrees used later:
every involution satisfying the mixed relation occurs in the pruned list.
-/

namespace Submission.Section7InvolutionMatching

noncomputable section

/-- The part of `(b * x⁻¹) ^ 3 = 1` which is already determined when the
points in `remaining` have not yet been assigned by the matching search. -/
def PartialCubeCompatible {n : ℕ}
    (x b : Equiv.Perm (Fin n)) (remaining : List (Fin n)) : Prop :=
  ∀ i : Fin n,
    let i₁ := x⁻¹ i
    let i₂ := x⁻¹ (b i₁)
    let i₃ := x⁻¹ (b i₂)
    i₁ ∉ remaining → i₂ ∉ remaining → i₃ ∉ remaining → b i₃ = i

/-- Executable form of `PartialCubeCompatible`.  A coordinate passes when
at least one required matching value is still unassigned, or when the fully
determined cube equation holds. -/
def partialCubeCompatibleB {n : ℕ}
    (x b : Equiv.Perm (Fin n)) (remaining : List (Fin n)) : Bool :=
  (List.finRange n).all fun i =>
    let i₁ := x⁻¹ i
    let i₂ := x⁻¹ (b i₁)
    let i₃ := x⁻¹ (b i₂)
    decide (i₁ ∈ remaining) || decide (i₂ ∈ remaining) ||
      decide (i₃ ∈ remaining) || decide (b i₃ = i)

theorem partialCubeCompatibleB_eq_true {n : ℕ}
    {x b : Equiv.Perm (Fin n)} {remaining : List (Fin n)}
    (h : PartialCubeCompatible x b remaining) :
    partialCubeCompatibleB x b remaining = true := by
  rw [partialCubeCompatibleB, List.all_eq_true]
  intro i _
  dsimp only
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  by_cases h₁ : x⁻¹ i ∈ remaining
  · exact Or.inl (Or.inl (Or.inl h₁))
  by_cases h₂ : x⁻¹ (b (x⁻¹ i)) ∈ remaining
  · exact Or.inl (Or.inl (Or.inr h₂))
  by_cases h₃ : x⁻¹ (b (x⁻¹ (b (x⁻¹ i)))) ∈ remaining
  · exact Or.inl (Or.inr h₃)
  exact Or.inr (h i h₁ h₂ h₃)

/-- A partial matching which agrees with a genuine solution at every
assigned point passes the partial compatibility test. -/
theorem partialCubeCompatible_of_agrees {n : ℕ}
    {x b q : Equiv.Perm (Fin n)} {remaining : List (Fin n)}
    (hq : (q * x⁻¹) ^ 3 = 1)
    (hagree : ∀ i, i ∉ remaining → b i = q i) :
    PartialCubeCompatible x b remaining := by
  intro i
  dsimp only
  intro h₁ h₂ h₃
  have hb₁ := hagree (x⁻¹ i) h₁
  have hb₂ := hagree (x⁻¹ (b (x⁻¹ i))) h₂
  have hb₃ := hagree
    (x⁻¹ (b (x⁻¹ (b (x⁻¹ i))))) h₃
  have hi := DFunLike.congr_fun hq i
  change q (x⁻¹ (q (x⁻¹ (q (x⁻¹ i))))) = i at hi
  rw [hb₃, hb₂, hb₁]
  exact hi

/-- Recursive matching search with early pruning by the mixed relator.
`fuel` makes the definition structurally recursive; the public entry point
uses one more unit of fuel than the number of unassigned points. -/
def compatibleInvolutionsAux {n : ℕ} (x : Equiv.Perm (Fin n)) :
    ℕ → List (Fin n) → Equiv.Perm (Fin n) →
      List (Equiv.Perm (Fin n))
  | 0, _, _ => []
  | fuel + 1, remaining, b =>
      if partialCubeCompatibleB x b remaining = true then
        match remaining with
        | [] => [b]
        | a :: rest =>
            compatibleInvolutionsAux x fuel rest b ++
              rest.flatMap fun c =>
                compatibleInvolutionsAux x fuel (rest.erase c)
                  (Equiv.swap a c * b)
      else []

/-- All mixed-compatible involutions on `Fin n`, generated without first
enumerating the telephone-number-sized list of all involutions. -/
def compatibleInvolutions {n : ℕ} (x : Equiv.Perm (Fin n)) :
    List (Equiv.Perm (Fin n)) :=
  compatibleInvolutionsAux x ((List.finRange n).length + 1)
    (List.finRange n) 1

private theorem mem_compatibleInvolutionsAux {n : ℕ}
    (x q : Equiv.Perm (Fin n))
    (hqinv : ∀ i, q (q i) = i)
    (hqcube : (q * x⁻¹) ^ 3 = 1) :
    ∀ (fuel : ℕ) (remaining : List (Fin n))
      (b : Equiv.Perm (Fin n)),
      remaining.length < fuel → remaining.Nodup →
      (∀ i, i ∈ remaining → b i = i) →
      (∀ i, i ∉ remaining → b i = q i) →
      q ∈ compatibleInvolutionsAux x fuel remaining b := by
  intro fuel
  induction fuel with
  | zero =>
      intro remaining b hlength
      simp at hlength
  | succ fuel ih =>
      intro remaining b hlength hnodup hfix hagree
      have hpartial : PartialCubeCompatible x b remaining :=
        partialCubeCompatible_of_agrees hqcube hagree
      have hpartialB := partialCubeCompatibleB_eq_true hpartial
      change q ∈ compatibleInvolutionsAux x (Nat.succ fuel) remaining b
      simp only [compatibleInvolutionsAux, hpartialB, if_true]
      cases remaining with
      | nil =>
          have hbq : b = q := by
            apply Equiv.ext
            intro i
            exact hagree i (by simp)
          simp [hbq]
      | cons a rest =>
          change q ∈
            compatibleInvolutionsAux x fuel rest b ++
              rest.flatMap fun c =>
                compatibleInvolutionsAux x fuel (rest.erase c)
                  (Equiv.swap a c * b)
          have hrestlength : rest.length < fuel := by
            simpa using hlength
          have hrestnodup : rest.Nodup := hnodup.tail
          by_cases hqa : q a = a
          · apply List.mem_append.mpr
            left
            apply ih rest b hrestlength hrestnodup
            · intro i hi
              exact hfix i (by simp [hi])
            · intro i hi
              by_cases hia : i = a
              · subst i
                exact (hfix a (by simp)).trans hqa.symm
              · exact hagree i (by simpa [hia] using hi)
          · let c : Fin n := q a
            have hca : c ≠ a := by
              intro h
              exact hqa h
            have hqc : q c = a := by
              simpa only [c] using hqinv a
            have hcrest : c ∈ rest := by
              by_contra hc
              have hcout : c ∉ a :: rest := by
                simp [hca, hc]
              have hbc : b c = q c := hagree c hcout
              have hba : b a = a := hfix a (by simp)
              have hsame : b c = b a := by
                rw [hbc, hqc, hba]
              exact hca (b.injective hsame)
            have hba : b a = a := hfix a (by simp)
            have hbc : b c = c := hfix c (by simp [hcrest])
            let b' : Equiv.Perm (Fin n) := Equiv.swap a c * b
            have hb'fix : ∀ i, i ∈ rest.erase c → b' i = i := by
              intro i hi
              have hirest : i ∈ rest := List.mem_of_mem_erase hi
              have hic : i ≠ c :=
                (hrestnodup.mem_erase_iff.mp hi).1
              have hia : i ≠ a := by
                intro hai
                subst i
                exact hnodup.notMem hirest
              change Equiv.swap a c (b i) = i
              rw [hfix i (by simp [hirest])]
              simp [Equiv.swap_apply_def, hia, hic]
            have hb'agree : ∀ i, i ∉ rest.erase c → b' i = q i := by
              intro i hi
              by_cases hia : i = a
              · subst i
                change Equiv.swap a c (b a) = q a
                rw [hba]
                simp [Equiv.swap_apply_def, c, hca]
              · by_cases hic : i = c
                · subst i
                  change Equiv.swap a c (b c) = q c
                  rw [hbc, hqc]
                  simp [Equiv.swap_apply_def, hca]
                · have hirest : i ∉ rest := by
                    intro hir
                    exact hi ((hrestnodup.mem_erase_iff).2 ⟨hic, hir⟩)
                  have hiout : i ∉ a :: rest := by simp [hia, hirest]
                  have hbi : b i = q i := hagree i hiout
                  have hqia : q i ≠ a := by
                    intro h
                    have : i = c := q.injective (h.trans hqc.symm)
                    exact hic this
                  have hqic : q i ≠ c := by
                    intro h
                    have : i = a := q.injective (by simpa only [c] using h)
                    exact hia this
                  change Equiv.swap a c (b i) = q i
                  rw [hbi]
                  simp [Equiv.swap_apply_def, hqia, hqic]
            have heraselength : (rest.erase c).length < fuel :=
              lt_of_le_of_lt List.length_erase_le hrestlength
            have herasenodup : (rest.erase c).Nodup :=
              hrestnodup.erase c
            have hqmem : q ∈ compatibleInvolutionsAux x fuel
                (rest.erase c) b' :=
              ih (rest.erase c) b' heraselength herasenodup
                hb'fix hb'agree
            apply List.mem_append.mpr
            right
            apply List.mem_flatMap.mpr
            exact ⟨c, hcrest, hqmem⟩

/-- Completeness of the pruned matching search. -/
theorem mem_compatibleInvolutions {n : ℕ}
    (x q : Equiv.Perm (Fin n))
    (hqinv : q ^ 2 = 1) (hqcube : (q * x⁻¹) ^ 3 = 1) :
    q ∈ compatibleInvolutions x := by
  have hqinv' : ∀ i, q (q i) = i := by
    intro i
    have hi := DFunLike.congr_fun hqinv i
    change q (q i) = i at hi
    exact hi
  apply mem_compatibleInvolutionsAux x q hqinv' hqcube
  · simp
  · exact List.nodup_finRange n
  · intro i hi
    simp
  · intro i hi
    simp at hi

end

end Submission.Section7InvolutionMatching
