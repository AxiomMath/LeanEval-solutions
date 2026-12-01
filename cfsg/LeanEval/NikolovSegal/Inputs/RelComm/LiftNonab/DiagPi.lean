module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Setoid.Basic

/-! # Abstract counting of diagonal subgroups of `∏ S i`

`IsDiag r φ D` says `D = {x | ∀ i ~ j, x_j = φ_{ij}(x_i)}` for an equivalence relation `r` on
`Fin n`.  Every `i` has a canonical representative `setoidRep r i` (the least element of its class);
`D` is determined by `r` and the `φ_{setoidRep i, i}`, which we record as automorphisms `alphaAux`
    of a
fixed factor.  This is the combinatorial half of NS07's count of diagonal-type supplements. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

section Pi

variable {n : ℕ} {S : Fin n → Type u} [∀ i, Group (S i)]

/-- `i ~ j` iff the `i`th and `j`th coordinates of elements of `D` vanish simultaneously. -/
def PiRel (D : Subgroup (∀ i, S i)) (i j : Fin n) : Prop := ∀ x ∈ D, x i = 1 ↔ x j = 1

/-- `PiRel` as a setoid. -/
def piSetoid (D : Subgroup (∀ i, S i)) : Setoid (Fin n) where
  r := PiRel D
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h x hx => (h x hx).symm,
    fun h h' x hx => (h x hx).trans (h' x hx)⟩

/-- `D` is the diagonal subgroup cut out by `φ` along the equivalence relation `r`. -/
def IsDiag (r : Setoid (Fin n)) (φ : ∀ i j, r i j → S i ≃* S j) (D : Subgroup (∀ i, S i)) :
    Prop :=
  ∀ x, x ∈ D ↔ ∀ i j (h : r i j), x j = φ i j h (x i)

/-- `D` projects onto every factor. -/
def PiSubdir (D : Subgroup (∀ i, S i)) : Prop :=
  ∀ i (t : S i), ∃ z ∈ D, z i = t

variable {r : Setoid (Fin n)} {φ : ∀ i j, r i j → S i ≃* S j} {D : Subgroup (∀ i, S i)}

theorem IsDiag.apply (hD : IsDiag r φ D) {x : ∀ i, S i} (hx : x ∈ D) {i j : Fin n} (h : r i j) :
    x j = φ i j h (x i) := (hD x).1 hx i j h

theorem IsDiag.cocycle (hD : IsDiag r φ D) (hs : PiSubdir D) {i j k : Fin n} (h1 : r i j)
    (h2 : r j k) (h3 : r i k) (s : S i) : φ j k h2 (φ i j h1 s) = φ i k h3 s := by
  obtain ⟨y, hy, rfl⟩ := hs i s
  rw [← hD.apply hy h1, ← hD.apply hy h2, ← hD.apply hy h3]

theorem IsDiag.refl (hD : IsDiag r φ D) (hs : PiSubdir D) {i : Fin n} (h : r i i) (s : S i) :
    φ i i h s = s := by
  obtain ⟨y, hy, rfl⟩ := hs i s
  exact (hD.apply hy h).symm

/-- If only trivial relations hold, `D` is everything. -/
theorem IsDiag.eq_top (hD : IsDiag r φ D) (hs : PiSubdir D) (hr : ∀ i j, r i j → i = j) :
    D = ⊤ := by
  refine eq_top_iff.2 fun x _ => (hD x).2 fun i j h => ?_
  obtain rfl := hr i j h
  exact (hD.refl hs h _).symm

open Classical in
/-- The least element of the class of `i`. -/
noncomputable def setoidRep (r : Setoid (Fin n)) (i : Fin n) : Fin n :=
  (Finset.univ.filter (fun j => r i j)).min' ⟨i, by simp [r.refl' i]⟩

theorem rep_rel (r : Setoid (Fin n)) (i : Fin n) : r i (setoidRep r i) := by
  classical
  have := Finset.min'_mem (Finset.univ.filter (fun j => r i j)) ⟨i, by simp [r.refl' i]⟩
  simpa [setoidRep] using this

theorem rep_le {r : Setoid (Fin n)} {i j : Fin n} (h : r i j) : setoidRep r i ≤ j := by
  classical
  exact Finset.min'_le _ _ (by simp [h])

theorem rep_eq {r : Setoid (Fin n)} {i j : Fin n} (h : r i j) : setoidRep r i = setoidRep r j :=
  le_antisymm (rep_le (r.trans' h (rep_rel r j))) (rep_le (r.trans' (r.symm' h) (rep_rel r i)))

theorem rep_rep (r : Setoid (Fin n)) (i : Fin n) : setoidRep r (setoidRep r i) = setoidRep r i :=
  rep_eq (r.symm' (rep_rel r i))

/-- The class representatives. -/
noncomputable def reps (r : Setoid (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i => setoidRep r i = i)

theorem mem_reps {r : Setoid (Fin n)} {i : Fin n} : i ∈ reps r ↔ setoidRep r i = i := by
  classical simp [reps]

/-- `|D| ≤ t^{#classes}`. -/
theorem IsDiag.card_le (hD : IsDiag r φ D) (t : ℕ) [∀ i, Finite (S i)]
    (ht : ∀ i, Nat.card (S i) = t) : Nat.card D ≤ t ^ (reps r).card := by
  classical
  let f : D → ((i : reps r) → S i) := fun x i => (x : ∀ i, S i) i
  have hf : Function.Injective f := by
    intro x y hxy
    refine Subtype.ext (funext fun i => ?_)
    have hx := hD.apply x.2 (r.symm' (rep_rel r i))
    have hy := hD.apply y.2 (r.symm' (rep_rel r i))
    have : (x : ∀ i, S i) (setoidRep r i) = (y : ∀ i, S i) (setoidRep r i) :=
      congrFun hxy ⟨setoidRep r i, mem_reps.2 (rep_rep r i)⟩
    rw [hx, hy, this]
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_pi]
  simp [ht]

/-- If every class has at least two elements, at most half of the indices are representatives. -/
theorem two_mul_card_reps_le (hcl : ∀ i, ∃ j, j ≠ i ∧ r i j) : 2 * (reps r).card ≤ n := by
  classical
  choose g hg1 hg2 using hcl
  have hmaps : ∀ a ∈ reps r, g a ∈ (reps r)ᶜ := by
    intro a ha
    simp only [Finset.mem_compl, mem_reps]
    intro h
    have e := rep_eq (hg2 a)
    rw [mem_reps.1 ha, h] at e
    exact hg1 a e.symm
  have hinj : Set.InjOn g (reps r : Set (Fin n)) := by
    intro a ha b hb hab
    have e1 := rep_eq (hg2 a)
    have e2 := rep_eq (hg2 b)
    rw [mem_reps.1 (Finset.mem_coe.1 ha)] at e1
    rw [mem_reps.1 (Finset.mem_coe.1 hb)] at e2
    calc a = setoidRep r (g a) := e1
      _ = setoidRep r (g b) := by rw [hab]
      _ = b := e2.symm
  have := Finset.card_le_card_of_injOn g hmaps hinj
  have h2 := Finset.card_compl (reps r)
  simp only [Fintype.card_fin] at h2
  omega

section Alpha

variable (i0 : Fin n) (ψ : ∀ i, S i0 ≃* S i)

/-- The automorphism of the base factor `S i0` encoding `φ_{setoidRep i, i}`. -/
noncomputable def alphaAux (r : Setoid (Fin n)) (φ : ∀ i j, r i j → S i ≃* S j) (i : Fin n) :
    S i0 ≃* S i0 :=
  ((ψ (setoidRep r i)).trans (φ (setoidRep r i) i (r.symm' (rep_rel r i)))).trans (ψ i).symm

include i0 in
theorem alphaAux_eq_one (hD : IsDiag r φ D) (hs : PiSubdir D) {i : Fin n} (hi : i ∈ reps r) :
    alphaAux i0 ψ r φ i = 1 := by
  have key : ∀ a (e : a = i) (h : r a i),
      ((ψ a).trans (φ a i h)).trans (ψ i).symm = 1 := by
    intro a e h
    subst e
    ext t
    simp [hD.refl hs h]
  exact key _ (mem_reps.1 hi) _

/-- Diagonal subgroups with the same relation are determined by their `alphaAux`. -/
theorem diag_ext {φ₂ : ∀ i j, r i j → S i ≃* S j} {D₂ : Subgroup (∀ i, S i)}
    (h₁ : IsDiag r φ D) (h₂ : IsDiag r φ₂ D₂) (s₂ : PiSubdir D₂)
    (h : alphaAux i0 ψ r φ = alphaAux i0 ψ r φ₂) : D ≤ D₂ := by
  have heq : ∀ i s, φ (setoidRep r i) i (r.symm' (rep_rel r i)) s = φ₂ (setoidRep r i)
      i (r.symm' (rep_rel r i)) s := by
    intro i s
    have := congrArg (fun f => (ψ i) (f ((ψ (setoidRep r i)).symm s))) (congrFun h i)
    simpa [alphaAux] using this
  intro x hx
  have F : ∀ a i (hai : r a i), setoidRep r i = a → x i = φ₂ a i hai (x a) := by
    intro a i hai e
    subst e
    rw [h₁.apply hx hai, heq]
  refine (h₂ x).2 fun i j hij => ?_
  have e : setoidRep r j = setoidRep r i := (rep_eq hij).symm
  have hi := F (setoidRep r i) i (r.symm' (rep_rel r i)) rfl
  have hj := F (setoidRep r i) j (r.symm' (rep_rel r i) |> fun h => r.trans' h hij) (e)
  rw [hj, hi]
  exact (h₂.cocycle s₂ _ _ _ _).symm

theorem diag_inj {r₁ r₂ : Setoid (Fin n)} (hr : r₁ = r₂) {φ₁ : ∀ i j, r₁ i j → S i ≃* S j}
    {φ₂ : ∀ i j, r₂ i j → S i ≃* S j} {D₁ D₂ : Subgroup (∀ i, S i)}
    (h₁ : IsDiag r₁ φ₁ D₁) (h₂ : IsDiag r₂ φ₂ D₂) (s₁ : PiSubdir D₁) (s₂ : PiSubdir D₂)
    (h : alphaAux i0 ψ r₁ φ₁ = alphaAux i0 ψ r₂ φ₂) : D₁ = D₂ := by
  subst hr
  exact le_antisymm (diag_ext i0 ψ h₁ h₂ s₂ h) (diag_ext i0 ψ h₂ h₁ s₁ h.symm)

end Alpha

/-- Functions that are trivial on `s` form a set of size at most `|A|^{n - |s|}`. -/
theorem card_funOne_le (A : Type u) [Group A] [Finite A] (s : Finset (Fin n)) :
    Nat.card {a : Fin n → A // ∀ i ∈ s, a i = 1} ≤ Nat.card A ^ (n - s.card) := by
  classical
  let f : {a : Fin n → A // ∀ i ∈ s, a i = 1} → ({i : Fin n // i ∉ s} → A) :=
    fun a i => a.1 i
  have hf : Function.Injective f := by
    intro a b hab
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : i ∈ s
    · rw [a.2 i hi, b.2 i hi]
    · exact congrFun hab ⟨i, hi⟩
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := {i : Fin n // i ∉ s}),
      Fintype.card_subtype_compl]
  simp

end Pi

end NikolovSegal.RelComm
