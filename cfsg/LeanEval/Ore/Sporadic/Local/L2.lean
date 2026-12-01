module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group

/-!
# L2: extraspecial (central-quotient) absorption

`E ≤ G`, `Z ≤ E` central in `E`, `h ∈ G`, and `δ e = h⁻¹ e⁻¹ h e`.

* `absorb`: if `δ` is onto `E` modulo `Z` (`hsurj`), then every `h v` (`v ∈ E`) is `E`-conjugate to
  some `h z`, `z ∈ Z`.  No normality is needed.
* `mem_commutatorSet_of_absorb`: hence `h E ⊆ commutatorSet G` once `h Z ⊆ commutatorSet G`.
* `surj_of_gen`: the surjectivity hypothesis follows from its truth on generators of `E`, when
  `E / Z` is abelian and `h` normalises `E` (this is the `F₂`-rank check: `δ` is linear on `E / Z`).
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local

variable {G : Type*} [Group G]

/-- **Absorption.** -/
theorem absorb (E Z : Subgroup G) (hZc : ∀ z ∈ Z, ∀ x ∈ E, z * x = x * z) (h : G)
    (hsurj : ∀ v ∈ E, ∃ e ∈ E, ∃ z ∈ Z, h⁻¹ * e⁻¹ * h * e = v * z) :
    ∀ v ∈ E, ∃ e ∈ E, ∃ z ∈ Z, e * (h * v) * e⁻¹ = h * z := by
  intro v hv
  obtain ⟨e, he, z, hz, hez⟩ := hsurj v hv
  have hv' : v = h⁻¹ * e⁻¹ * h * e * z⁻¹ := by rw [hez]; group
  refine ⟨e, he, z⁻¹, Z.inv_mem hz, ?_⟩
  rw [hv']
  have hc : e * z⁻¹ * e⁻¹ = z⁻¹ := by
    rw [← hZc _ (Z.inv_mem hz) e he]; group
  calc e * (h * (h⁻¹ * e⁻¹ * h * e * z⁻¹)) * e⁻¹ = h * (e * z⁻¹ * e⁻¹) := by group
    _ = h * z⁻¹ := by rw [hc]

theorem conj_mem_commutatorSet {g x : G} (hx : x ∈ commutatorSet G) :
    g * x * g⁻¹ ∈ commutatorSet G := by
  obtain ⟨a, b, rfl⟩ := hx
  exact ⟨g * a * g⁻¹, g * b * g⁻¹, by simp only [commutatorElement_def]; group⟩

/-- **Corollary.** If every `h z` (`z ∈ Z`) is a commutator, so is every `h v` (`v ∈ E`). -/
theorem mem_commutatorSet_of_absorb (E Z : Subgroup G) (hZc : ∀ z ∈ Z, ∀ x ∈ E, z * x = x * z)
    (h : G) (hsurj : ∀ v ∈ E, ∃ e ∈ E, ∃ z ∈ Z, h⁻¹ * e⁻¹ * h * e = v * z)
    (hZ : ∀ z ∈ Z, h * z ∈ commutatorSet G) : ∀ v ∈ E, h * v ∈ commutatorSet G := by
  intro v hv
  obtain ⟨e, -, z, hz, hconj⟩ := absorb E Z hZc h hsurj v hv
  have := conj_mem_commutatorSet (g := e⁻¹) (hZ z hz)
  rw [← hconj] at this
  simpa [mul_assoc] using this

/-- **Generators suffice.** `E / Z` abelian (`hab`), `h` normalising `E` (`hnE`); if every
generator `s ∈ S` of `E` is `δ e` modulo `Z`, then `δ` is onto `E` modulo `Z`. -/
theorem surj_of_gen (E Z : Subgroup G) (hZE : Z ≤ E) (hZc : ∀ z ∈ Z, ∀ x ∈ E, z * x = x * z)
    (hab : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z) (h : G)
    (hnE : ∀ e ∈ E, h⁻¹ * e * h ∈ E) (S : Set G) (hS : E = Subgroup.closure S)
    (hgen : ∀ s ∈ S, ∃ e ∈ E, ∃ z ∈ Z, h⁻¹ * e⁻¹ * h * e = s * z) :
    ∀ v ∈ E, ∃ e ∈ E, ∃ z ∈ Z, h⁻¹ * e⁻¹ * h * e = v * z := by
  -- `δ` is a homomorphism modulo `Z`
  have hδE : ∀ e ∈ E, h⁻¹ * e⁻¹ * h * e ∈ E := fun e he =>
    E.mul_mem (hnE _ (E.inv_mem he)) he
  have hmul : ∀ e ∈ E, ∀ e' ∈ E, ∃ c ∈ Z, h⁻¹ * (e * e')⁻¹ * h * (e * e') =
      (h⁻¹ * e⁻¹ * h * e) * (h⁻¹ * e'⁻¹ * h * e') * c := by
    intro e he e' he'
    set a := h⁻¹ * e'⁻¹ * h
    set d := h⁻¹ * e⁻¹ * h * e
    have ha : a ∈ E := hnE _ (E.inv_mem he')
    have hd : d ∈ E := hδE e he
    have hc : a⁻¹ * d⁻¹ * a * d ∈ Z := by
      have := hab _ (E.inv_mem ha) _ (E.inv_mem hd)
      simpa only [inv_inv] using this
    refine ⟨a⁻¹ * d⁻¹ * a * d, hc, ?_⟩
    have hk := hZc _ hc e' he'
    calc h⁻¹ * (e * e')⁻¹ * h * (e * e') = d * a * (a⁻¹ * d⁻¹ * a * d) * e' := by
          simp only [a, d]; group
      _ = d * a * e' * (a⁻¹ * d⁻¹ * a * d) := by rw [mul_assoc (d * a), hk, ← mul_assoc]
      _ = _ := by simp only [a, d]; group
  let T : Subgroup G :=
    { carrier := {v | v ∈ E ∧ ∃ e ∈ E, ∃ z ∈ Z, h⁻¹ * e⁻¹ * h * e = v * z}
      mul_mem' := by
        rintro v v' ⟨hv, e, he, z, hz, hez⟩ ⟨hv', e', he', z', hz', hez'⟩
        obtain ⟨c, hc, hce⟩ := hmul e he e' he'
        refine ⟨E.mul_mem hv hv', e * e', E.mul_mem he he', z' * z * c,
          Z.mul_mem (Z.mul_mem hz' hz) hc, ?_⟩
        rw [hce, hez, hez', mul_assoc v, hZc z hz _ (E.mul_mem hv' (hZE hz'))]
        group
      one_mem' := ⟨E.one_mem, 1, E.one_mem, 1, Z.one_mem, by group⟩
      inv_mem' := by
        rintro v ⟨hv, e, he, z, hz, hez⟩
        obtain ⟨c, hc, hce⟩ := hmul e he e⁻¹ (E.inv_mem he)
        simp only [mul_inv_cancel, inv_one, mul_one] at hce
        refine ⟨E.inv_mem hv, e⁻¹, E.inv_mem he, z⁻¹ * c⁻¹, Z.mul_mem (Z.inv_mem hz) (Z.inv_mem hc),
          ?_⟩
        rw [hez] at hce
        have hX : h⁻¹ * e⁻¹⁻¹ * h * e⁻¹ = z⁻¹ * v⁻¹ * c⁻¹ := by
          calc h⁻¹ * e⁻¹⁻¹ * h * e⁻¹ = (v * z)⁻¹ * ((v * z) * (h⁻¹ * e⁻¹⁻¹ * h * e⁻¹) * c) * c⁻¹ := by
                group
            _ = z⁻¹ * v⁻¹ * c⁻¹ := by rw [← hce]; group
        rw [hX, hZc _ (Z.inv_mem hz) _ (E.inv_mem hv)]
        group }

  intro v hv
  have hle : E ≤ T := by
    rw [hS, Subgroup.closure_le]
    intro s hs
    exact ⟨hS ▸ Subgroup.subset_closure hs, hgen s hs⟩
  exact (hle hv).2

end CFSG.LeanEval.Ore.Sporadic.Local
