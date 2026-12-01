module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Frame
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur

/-!
# Node `lf-SR-layer`: generic layer step for `StdCover` and scalar layers via `sur_a`

* `sr_stdCover_layer`: if `N'` is `StdCover`ed, and a layer of `L₁` corrected automorphisms produces
  every value of a "coordinate" `π` on `N` (with product in `N`), then `N` is `StdCover`ed.
* `sr_scalar_layer`: the finite-field part (`sur_a` plus re-parametrisation of the torus).
* `sr_exists_pow_gcd`: `x^d` is an `m`-th power in a finite group of order `N` when `gcd m N = d`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open NikolovSegal.Quasisimple NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField.A

universe u
variable {G : Type u} [Group G]

theorem sr_stdCover_layer {𝒜 : Set (MulAut G)} {N N' : Set G} {F : Type*} (π : G → F)
    {L₁ L₂ : ℕ} (h' : StdCover N' 𝒜 L₂)
    (hker : ∀ g ∈ N, ∀ h ∈ N, π h = π g → h⁻¹ * g ∈ N')
    (hlay : ∀ γ : Fin L₁ → MulAut G, (∀ l, γ l ∈ 𝒜) → ∃ c : Fin L₁ → G, ∀ y : F,
      ∃ x : Fin L₁ → G, (prodFin fun l => twComm (MulAut.conj (c l) * γ l) (x l)) ∈ N ∧
        π (prodFin fun l => twComm (MulAut.conj (c l) * γ l) (x l)) = y)
    (hπ : ∀ g ∈ N, ∃ y, π g = y := fun g _ => ⟨_, rfl⟩) :
    StdCover N 𝒜 (L₁ + L₂) := by
  intro γ hγ
  obtain ⟨c₁, hc₁⟩ := hlay (fun l => γ (Fin.castAdd L₂ l)) (fun l => hγ _)
  obtain ⟨c₂, hc₂⟩ := h' (fun l => γ (Fin.natAdd L₁ l)) (fun l => hγ _)
  refine ⟨Fin.append c₁ c₂, ?_⟩
  have e : (fun i => MulAut.conj (Fin.append c₁ c₂ i) * γ i) =
      Fin.append (fun l => MulAut.conj (c₁ l) * γ (Fin.castAdd L₂ l))
        (fun l => MulAut.conj (c₂ l) * γ (Fin.natAdd L₁ l)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [e]
  let S₁ : Set G := {h | h ∈ N ∧ ∃ x : Fin L₁ → G,
    h = prodFin fun l => twComm (MulAut.conj (c₁ l) * γ (Fin.castAdd L₂ l)) (x l)}
  have h1 : CoverSet S₁ Set.univ (fun l => MulAut.conj (c₁ l) * γ (Fin.castAdd L₂ l)) :=
    fun h hh => by
      obtain ⟨-, x, hx⟩ := hh
      exact ⟨x, fun _ => Set.mem_univ _, hx⟩
  have h2 := h1.mul hc₂
  refine h2.mono ?_ subset_rfl
  intro g hg
  obtain ⟨x, hxN, hxπ⟩ := hc₁ (π g)
  refine ⟨_, ⟨hxN, x, rfl⟩, _, hker g hg _ hxN hxπ, by group⟩

theorem sr_prod10 {H : Type*} [Group H] (c : MulAut H) (x₁ x₂ x₃ x₄ x₅ p₁ p₂ p₃ p₄ p₅ : H) :
    prodFin ![c x₁, c x₂, c x₃, c x₄, c x₅, p₁, p₂, p₃, p₄, p₅] =
      c (x₁ * x₂ * x₃ * x₄ * x₅) * (p₁ * p₂ * p₃ * p₄ * p₅) := by
  simp [prodFin, List.ofFn_succ, map_mul, mul_assoc]

/-- `w · p` with `w ∈ (S₁S₂S₁S₂S₁)^g`, `p ∈ S₁S₂S₁S₂S₁` is `StdCover`ed by `10 L` automorphisms. -/
theorem sr_stdCover_w5 {𝒜 : Set (MulAut G)} {L : ℕ} (S₁ S₂ : Set G) (h₁ : StdCover S₁ 𝒜 L)
    (h₂ : StdCover S₂ 𝒜 L) (g : G) :
    StdCover {x | ∃ w ∈ MulAut.conj g '' {y | ∃ x₁ ∈ S₁, ∃ y₂ ∈ S₂, ∃ x₃ ∈ S₁, ∃ y₄ ∈ S₂,
        ∃ x₅ ∈ S₁, y = x₁ * y₂ * x₃ * y₄ * x₅},
      ∃ p ∈ {y | ∃ x₁ ∈ S₁, ∃ y₂ ∈ S₂, ∃ x₃ ∈ S₁, ∃ y₄ ∈ S₂, ∃ x₅ ∈ S₁,
        y = x₁ * y₂ * x₃ * y₄ * x₅}, x = w * p} 𝒜 (10 * L) := by
  have h := StdCover.prod (𝒜 := 𝒜) (N := 10) (L := L)
    ![MulAut.conj g '' S₁, MulAut.conj g '' S₂, MulAut.conj g '' S₁, MulAut.conj g '' S₂,
      MulAut.conj g '' S₁, S₁, S₂, S₁, S₂, S₁]
    (fun j => by
      fin_cases j
      · exact h₁.conj g
      · exact h₂.conj g
      · exact h₁.conj g
      · exact h₂.conj g
      · exact h₁.conj g
      · exact h₁
      · exact h₂
      · exact h₁
      · exact h₂
      · exact h₁)
  refine h.mono_set ?_
  rintro x ⟨w, ⟨y, ⟨x₁, a₁, y₂, a₂, x₃, a₃, y₄, a₄, x₅, a₅, rfl⟩, rfl⟩, p,
    ⟨p₁, b₁, q₂, b₂, p₃, b₃, q₄, b₄, p₅, b₅, rfl⟩, rfl⟩
  refine ⟨![MulAut.conj g x₁, MulAut.conj g y₂, MulAut.conj g x₃, MulAut.conj g y₄,
    MulAut.conj g x₅, p₁, q₂, p₃, q₄, p₅], ?_, (sr_prod10 _ _ _ _ _ _ _ _ _ _ _).symm⟩
  intro j
  fin_cases j
  · exact ⟨_, a₁, rfl⟩
  · exact ⟨_, a₂, rfl⟩
  · exact ⟨_, a₃, rfl⟩
  · exact ⟨_, a₄, rfl⟩
  · exact ⟨_, a₅, rfl⟩
  · exact b₁
  · exact b₂
  · exact b₃
  · exact b₄
  · exact b₅

/-- `x^d` is an `m`-th power when `gcd m |G| = d`. -/
theorem sr_exists_pow_gcd {H : Type*} [Group H] [Finite H] (m d : ℕ) (hd : Nat.gcd m (Nat.card H) = d)
    (x : H) : ∃ s : H, s ^ m = x ^ d := by
  have hb := Nat.gcd_eq_gcd_ab m (Nat.card H)
  rw [hd] at hb
  refine ⟨x ^ (m.gcdA (Nat.card H)), ?_⟩
  have h1 : x ^ (Nat.card H : ℤ) = 1 := by
    rw [zpow_natCast]; exact pow_card_eq_one'
  calc (x ^ (m.gcdA (Nat.card H))) ^ m = x ^ (m.gcdA (Nat.card H) * (m : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul]
    _ = x ^ (d : ℤ) := by
        have : (d : ℤ) = m.gcdA (Nat.card H) * (m : ℤ) +
            (Nat.card H : ℤ) * m.gcdB (Nat.card H) := by linarith
        have h2 : x ^ ((Nat.card H : ℤ) * m.gcdB (Nat.card H)) = 1 := by
          rw [zpow_mul, h1, one_zpow]
        rw [this, zpow_add, h2, mul_one]
    _ = x ^ d := zpow_natCast x d

/-- Scalar layer: `M` corrections with prescribed re-parametrisation of the scalars. -/
theorem sr_scalar_layer {K : Type} [Field K] [Finite K] {M c : ℕ} (hM : c + 1 < M)
    (hF : c * (c + 1) < Nat.card K) (φ : Fin M → (K ≃+* K)) (e : Fin M → ℕ)
    (he : ∀ i, 0 < e i ∧ e i ≤ c) (ch : Fin M → Kˣ → K)
    (hch : ∀ i (lam : K), lam ≠ 0 → ∃ s : Kˣ, ch i s = lam ^ e i) :
    ∃ s : Fin M → Kˣ, ∀ y : K, ∃ t : Fin M → K, y = ∑ i, (ch i (s i) * φ i (t i) - t i) := by
  obtain ⟨lam, hne, hsur⟩ := sur_a hM hF φ (fun _ => 1) (fun _ => one_ne_zero) e he
  choose s hs using fun i => hch i (lam i) (hne i)
  refine ⟨s, fun y => ?_⟩
  obtain ⟨t, ht⟩ := hsur y
  exact ⟨t, by simpa [hs] using ht⟩

end NikolovSegal.Quasisimple.LargeField.SR
