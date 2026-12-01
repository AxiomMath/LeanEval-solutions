module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
import Mathlib.Tactic.Group

/-! # Chief factors below `G₀` (node `rc-g0`)

A non-abelian chief factor `A/B` of `G` with `A ≤ G₀` is not simple: otherwise
`C = C_G(A/B) = {g | ∀ a ∈ A, [g,a] ∈ B}` is normal, `G/C` is almost simple with socle `AC/C ≅ A/B`,
so `G₀ ≤ C`, hence `[A,A] ≤ B`, contradicting non-abelian. -/

public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

/-- The centralizer of the section `A/B` (`B` normal, so that this is a subgroup). -/
def secCentralizer (A B : Subgroup G) (hB : B.Normal) : Subgroup G where
  carrier := {g | ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B}
  mul_mem' := by
    intro g h hg hh a ha
    have e : g * h * a * (g * h)⁻¹ * a⁻¹ =
        (g * (h * a * h⁻¹ * a⁻¹) * g⁻¹) * (g * a * g⁻¹ * a⁻¹) := by group
    rw [e]
    exact B.mul_mem (hB.conj_mem _ (hh a ha) g) (hg a ha)
  one_mem' := by intro a ha; simp
  inv_mem' := by
    intro g hg a ha
    have e : g⁻¹ * a * g⁻¹⁻¹ * a⁻¹ = g⁻¹ * (g * a * g⁻¹ * a⁻¹)⁻¹ * g⁻¹⁻¹ := by group
    rw [e]
    exact hB.conj_mem _ (B.inv_mem (hg a ha)) g⁻¹

/-- If `A/B` is a non-abelian chief-type section of `G` (no `A`-invariant subgroup strictly between
`B` and `A`), then `G ⧸ C_G(A/B)` is almost simple, so `G₀ ≤ C_G(A/B)`. -/
theorem mem_secCentralizer {A B : Subgroup G} {hB : B.Normal} {g : G} :
    g ∈ secCentralizer A B hB ↔ ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B := Iff.rfl

theorem isAlmostSimpleQuot_secCentralizer {A B : Subgroup G} (hA : A.Normal) (hB : B.Normal)
    (hBA : B < A)
    (hsimple : ∀ M : Subgroup G, B ≤ M → M ≤ A → (∀ a ∈ A, ∀ m ∈ M, a * m * a⁻¹ ∈ M) →
      M = B ∨ M = A)
    (hnab : ¬ ⁅A, A⁆ ≤ B) : IsAlmostSimpleQuot (secCentralizer A B hB) := by
  set C := secCentralizer A B hB with hC
  have hCmem : ∀ g, g ∈ C ↔ ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B := fun g => Iff.rfl
  have hCn : C.Normal := by
    refine ⟨fun g hg x a ha => ?_⟩
    have h1 := hB.conj_mem _ ((hCmem g).1 hg (x⁻¹ * a * x) (by
      simpa [mul_assoc] using hA.conj_mem a ha x⁻¹)) x
    have e : x * (g * (x⁻¹ * a * x) * g⁻¹ * (x⁻¹ * a * x)⁻¹) * x⁻¹ =
        (x * g * x⁻¹) * a * (x * g * x⁻¹)⁻¹ * a⁻¹ := by group
    rw [e] at h1
    exact h1
  have hBC : B ≤ C := by
    intro b hb a ha
    have e : b * a * b⁻¹ * a⁻¹ = b * (a * b⁻¹ * a⁻¹) := by group
    rw [e]; exact B.mul_mem hb (hB.conj_mem _ (B.inv_mem hb) a)
  -- `C ⊓ A` is `A`-invariant between `B` and `A`
  have hZ : C ⊓ A = B := by
    rcases hsimple (C ⊓ A) (le_inf hBC hBA.le) inf_le_right (by
      intro a ha m hm
      exact ⟨hCn.conj_mem m hm.1 a, hA.conj_mem m hm.2 a⟩) with h | h
    · exact h
    · exfalso; apply hnab
      rw [Subgroup.commutator_le]
      intro a ha a' ha'
      have hmem : a ∈ C := (h.ge ha).1
      exact (hCmem a).1 hmem a' ha'
  have hCA : ∀ a ∈ A, a ∈ C → a ∈ B := fun a ha h => hZ ▸ (⟨h, ha⟩ : a ∈ C ⊓ A)
  -- `G ⧸ C` is almost simple
  let S : Subgroup (G ⧸ C) := A.map (QuotientGroup.mk' C)
  have hSmem : ∀ x ∈ S, ∃ a ∈ A, (a : G ⧸ C) = x := by
    rintro x ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  have hmkS : ∀ a ∈ A, (a : G ⧸ C) ∈ S := fun a ha => ⟨a, ha, rfl⟩
  have hSn : S.Normal := hA.map (QuotientGroup.mk' C) (QuotientGroup.mk'_surjective C)
  -- non-commutativity of the image
  have hnc : ∃ a ∈ A, ∃ a' ∈ A, (a : G ⧸ C) * a' ≠ a' * a := by
    by_contra hcon
    push Not at hcon
    apply hnab
    rw [Subgroup.commutator_le]
    intro a ha a' ha'
    have h1 : ((a * a' * a⁻¹ * a'⁻¹ : G) : G ⧸ C) = 1 := by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hcon a ha a' ha']; group
    exact hCA _ (A.mul_mem (A.mul_mem (A.mul_mem ha ha') (A.inv_mem ha)) (A.inv_mem ha'))
      ((QuotientGroup.eq_one_iff _).1 h1) |> fun h => h
  have hCG : IsAlmostSimpleQuot C := by
    refine ⟨hCn, S, hSn, ?_, ?_, ?_⟩
    · obtain ⟨a, ha, a', ha', hne⟩ := hnc
      have hnt : Nontrivial S := by
        by_contra hnt
        rw [not_nontrivial_iff_subsingleton] at hnt
        apply hne
        have := congrArg Subtype.val (Subsingleton.elim (⟨_, hmkS a ha⟩ : S) ⟨_, hmkS a' ha'⟩)
        have h2 := congrArg Subtype.val (Subsingleton.elim (⟨_, hmkS a ha⟩ : S) 1)
        have h3 := congrArg Subtype.val (Subsingleton.elim (⟨_, hmkS a' ha'⟩ : S) 1)
        simp only [OneMemClass.coe_one] at h2 h3
        rw [h2, h3]
      refine ⟨fun N hN => ?_⟩
      -- pull `N` back
      set M : Subgroup G := A ⊓ (N.map S.subtype).comap (QuotientGroup.mk' C) with hM
      have hmemM : ∀ x, x ∈ M ↔ x ∈ A ∧ ∃ h : (x : G ⧸ C) ∈ S, (⟨_, h⟩ : S) ∈ N := by
        intro x
        simp only [hM, Subgroup.mem_inf, Subgroup.mem_comap, QuotientGroup.mk'_apply,
          Subgroup.mem_map, Subgroup.subtype_apply]
        constructor
        · rintro ⟨h1, y, hy, hyx⟩
          have hS : (x : G ⧸ C) ∈ S := hyx ▸ y.2
          exact ⟨h1, hS, by
            have : y = ⟨_, hS⟩ := Subtype.ext hyx
            exact this ▸ hy⟩
        · rintro ⟨h1, hS, hh⟩
          exact ⟨h1, ⟨_, hS⟩, hh, rfl⟩
      have hBM : B ≤ M := by
        intro b hb
        rw [hmemM]
        have h1 : ((b : G) : G ⧸ C) = 1 := (QuotientGroup.eq_one_iff _).2 (hBC hb)
        refine ⟨hBA.le hb, hmkS b (hBA.le hb), ?_⟩
        have : (⟨_, hmkS b (hBA.le hb)⟩ : S) = 1 := Subtype.ext h1
        rw [this]; exact N.one_mem
      have hMA : M ≤ A := fun x hx => ((hmemM x).1 hx).1
      have hinv : ∀ a ∈ A, ∀ m ∈ M, a * m * a⁻¹ ∈ M := by
        intro a ha m hm
        obtain ⟨hmA, hS, hmN⟩ := (hmemM m).1 hm
        rw [hmemM]
        refine ⟨hA.conj_mem m hmA a, ?_, ?_⟩
        · exact hmkS _ (hA.conj_mem m hmA a)
        · have := hN.conj_mem _ hmN ⟨_, hmkS a ha⟩
          convert this using 1
          exact Subtype.ext (by simp)
      rcases hsimple M hBM hMA hinv with h | h
      · left
        rw [eq_bot_iff]
        intro x hx
        obtain ⟨a, ha, hax⟩ := hSmem x.1 x.2
        have haM : a ∈ M := by
          rw [hmemM]
          refine ⟨ha, hmkS a ha, ?_⟩
          have : (⟨_, hmkS a ha⟩ : S) = x := Subtype.ext hax
          rw [this]; exact hx
        rw [h] at haM
        have h1 : ((a : G) : G ⧸ C) = 1 := (QuotientGroup.eq_one_iff _).2 (hBC haM)
        rw [Subgroup.mem_bot]
        exact Subtype.ext (hax ▸ h1)
      · right
        rw [eq_top_iff]
        intro x _
        obtain ⟨a, ha, hax⟩ := hSmem x.1 x.2
        have haM : a ∈ M := h ▸ ha
        obtain ⟨_, _, hh⟩ := (hmemM a).1 haM
        have : (⟨_, hmkS a ha⟩ : S) = x := Subtype.ext hax
        rw [this] at hh; exact hh
    · rintro ⟨hcomm⟩
      obtain ⟨a, ha, a', ha', hne⟩ := hnc
      apply hne
      have := congrArg Subtype.val
        (hcomm.comm (⟨_, hmkS a ha⟩ : S) ⟨_, hmkS a' ha'⟩)
      exact this
    · ext x
      induction x using QuotientGroup.induction_on with | _ g
      rw [Subgroup.mem_centralizer_iff, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      constructor
      · intro h
        rw [hCmem]
        intro a ha
        apply hCA _ (by simpa [mul_assoc] using A.mul_mem (hA.conj_mem a ha g) (A.inv_mem ha))
        rw [← QuotientGroup.eq_one_iff]
        have := h _ (hmkS a ha)
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [← this]; group
      · intro hg h hh
        obtain ⟨a, ha, rfl⟩ := hSmem h hh
        have h1 := (QuotientGroup.eq_one_iff _).2 (hBC ((hCmem g).1 hg a ha))
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
        exact h1.symm
  exact hCG

theorem not_simple_of_le_finG0 [Finite G] {A B : Subgroup G} (hA : A.Normal) (hB : B.Normal)
    (hBA : B < A) (hAG0 : A ≤ finG0 G)
    (hmin : ∀ M : Subgroup G, M.Normal → B ≤ M → M ≤ A → M = B ∨ M = A)
    (hnab : ¬ ⁅A, A⁆ ≤ B) :
    ∃ M : Subgroup G, B < M ∧ M < A ∧ ∀ a ∈ A, ∀ m ∈ M, a * m * a⁻¹ ∈ M := by
  by_contra hno
  push Not at hno
  -- every `A`-invariant `M` with `B ≤ M ≤ A` is `B` or `A`
  have hsimple : ∀ M : Subgroup G, B ≤ M → M ≤ A → (∀ a ∈ A, ∀ m ∈ M, a * m * a⁻¹ ∈ M) →
      M = B ∨ M = A := by
    intro M hBM hMA hinv
    by_contra hne
    push Not at hne
    obtain ⟨a, ha, m, hm, hn⟩ := hno M (lt_of_le_of_ne hBM (Ne.symm hne.1))
      (lt_of_le_of_ne hMA hne.2)
    exact hn (hinv a ha m hm)
  have hCG := isAlmostSimpleQuot_secCentralizer hA hB hBA hsimple hnab
  set C := secCentralizer A B hB with hC
  have hCmem : ∀ g, g ∈ C ↔ ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B := fun g => Iff.rfl
  have hle : A ≤ C := fun a ha => (iInf₂_le C hCG : finG0 G ≤ C) (hAG0 ha)
  apply hnab
  rw [Subgroup.commutator_le]
  intro a ha a' ha'
  exact (hCmem a).1 (hle ha) a' ha'

end NikolovSegal.RelComm
