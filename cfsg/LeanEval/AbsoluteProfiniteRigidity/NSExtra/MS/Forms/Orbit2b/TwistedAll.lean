module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b.TwistedQuad

/-!
# O2b: classification of `τ`-adjoint field structures on a quadratic space

BLUEPRINT-MSForms.md §3, node O2b (`ctr2b_orbits_quad`; `ctr2b_three_quad`).  Assembly of
`conj_of_herm` (`τ ≠ 1`), `FieldExtForms.exists_intertwine` (`τ = 1`, odd characteristic) and
`qconj_char_two` (`τ = 1`, characteristic 2): among three `τ`-adjoint `E`-structures on a quadratic
space with nondegenerate polar form, two are conjugate by a `Q`-isometry (`qconj_three`).  In
characteristic 2 with `τ ≠ 1` one needs the compatibility `Q v = B (ρ c v) v` for `c + τ c = 1`,
which holds when `V` has no nonzero functional fixed by a group of `Q`-isometries commuting with `ρ`
(`Q_eq_of_noFixed`).

## Main results
* `Q_eq_of_noFixed`, `exists_trace_one`: the char-2 compatibility and existence of `c + τ c = 1`.
* `qiso_of_odd`, `qiso_of_conj_c`: polar-isometries are `Q`-isometries (odd characteristic, or
  when the compatibility holds).
* `qconj_three`: three `τ`-adjoint structures contain a `Q`-conjugate pair.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.Twisted

open RandomGeneration RandomGeneration.FieldExtForms

variable {K : Type*} [Field K] [Finite K] {E : Type*} [Field E] [Algebra K E] [Finite E]
  {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- General fact: a linear automorphism preserving a quadratic form `Q` preserves its polar bilinear
form. -/
theorem polarBilin_isometry {g : V ≃ₗ[K] V} (hg : ∀ u, Q (g u) = Q u) (x y : V) :
    QuadraticMap.polarBilin Q (g x) (g y) = QuadraticMap.polarBilin Q x y := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hg]

/-- In characteristic 2 with `c + τ c = 1`: `Q v = B (ρ c v) v`, provided `V` has no nonzero
functional fixed by a group `G` of `Q`-isometries commuting with `ρ`. -/
theorem Q_eq_of_noFixed (h2 : (2 : K) = 0) {τ : E ≃ₐ[K] E} (hτ : ∀ x, τ (τ x) = x)
    {ρ : E →ₐ[K] Module.End K V} (hρ : TwAdj (QuadraticMap.polarBilin Q) τ ρ) {c : E}
    (hc : c + τ c = 1) (G : Set (V ≃ₗ[K] V)) (hGQ : ∀ g ∈ G, ∀ u, Q (g u) = Q u)
    (hGρ : ∀ g ∈ G, ∀ x u, g (ρ x u) = ρ x (g u))
    (hfix : ∀ φ : V →ₗ[K] K, (∀ g ∈ G, ∀ u, φ (g u) = φ u) → φ = 0) (u : V) :
    Q u = QuadraticMap.polarBilin Q (ρ c u) u := by
  set B := QuadraticMap.polarBilin Q with hB
  have hsymm : ∀ x y, B x y = B y x := fun x y => (polarBilin_isSymm Q).eq x y
  let D : V → K := fun u => Q u - B (ρ c u) u
  have key : ∀ u v, B (ρ c u) v + B (ρ c v) u = B u v := by
    intro u v
    have h1 : B (ρ c v) u = B (ρ (τ c) u) v := by
      rw [hsymm, hρ (τ c) u v, hτ]
    rw [h1, ← LinearMap.add_apply, ← map_add, ← LinearMap.add_apply, ← map_add, hc, map_one]
    rfl
  have hadd : ∀ u v, D (u + v) = D u + D v := by
    intro u v
    simp only [D, QuadraticMap.map_add (⇑Q), map_add, LinearMap.add_apply]
    have := key u v
    have h3 : QuadraticMap.polar Q u v = B u v := rfl
    rw [h3]
    linear_combination (-1 : K) * this
  have hsm : ∀ (a : K) u, D (a • u) = a * a * D u := by
    intro a u
    simp only [D, QuadraticMap.map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨φ, hφ⟩ := exists_linear_sq h2 D hadd hsm
  have hinv : ∀ g ∈ G, ∀ u, φ (g u) = φ u := by
    intro g hg u
    apply eq_of_mul_self_eq h2
    rw [← hφ, ← hφ]
    have hiso := polarBilin_isometry (g := g) (hGQ g hg) (ρ c u) u
    simp only [D, hGQ g hg]
    rw [← hGρ g hg, hiso]
  have h0 := hfix φ hinv
  have := hφ u
  rw [h0] at this
  simp only [D, LinearMap.zero_apply, mul_zero] at this
  exact sub_eq_zero.1 this

/-- An element `c` with `c + τ c = 1` exists when `τ ≠ 1` in characteristic 2. -/
theorem exists_trace_one (h2 : (2 : K) = 0) {τ : E ≃ₐ[K] E} (hτ : ∀ x, τ (τ x) = x)
    (hne : ∃ x, τ x ≠ x) : ∃ c : E, c + τ c = 1 := by
  have h2E : (2 : E) = 0 := two_eq_zero_of_algebra h2
  obtain ⟨c₀, hc₀⟩ := hne
  set a := c₀ + τ c₀ with ha
  have ha0 : a ≠ 0 := by
    intro h
    apply hc₀
    have : τ c₀ = c₀ := by
      have : τ c₀ - c₀ = a - 2 * c₀ := by rw [ha]; ring
      rw [h, h2E] at this
      linear_combination this
    exact this
  have haτ : τ a = a := by
    rw [ha, map_add, hτ]; ring
  refine ⟨c₀ / a, ?_⟩
  rw [map_div₀, haτ, ← add_div, div_self ha0]

/-- In odd characteristic, polar-isometries are `Q`-isometries. -/
theorem qiso_of_odd (h2 : (2 : K) ≠ 0) {g : V ≃ₗ[K] V}
    (hg : ∀ x y, QuadraticMap.polarBilin Q (g x) (g y) = QuadraticMap.polarBilin Q x y) (u : V) :
    Q (g u) = Q u := by
  have h := hg u u
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_self, QuadraticMap.polar_self, two_nsmul, two_nsmul, ← two_mul,
    ← two_mul] at h
  exact mul_left_cancel₀ h2 h

/-- If `Q u = B (ρ c u) u` and `Q u = B (ρ' c u) u` for all `u`, then a polar-isometry intertwining
`ρ'` with `ρ` is a `Q`-isometry. -/
theorem qiso_of_conj_c {τ : E ≃ₐ[K] E} {ρ ρ' : E →ₐ[K] Module.End K V} (c : E)
    (hc : ∀ u, Q u = QuadraticMap.polarBilin Q (ρ c u) u)
    (hc' : ∀ u, Q u = QuadraticMap.polarBilin Q (ρ' c u) u) {g : V ≃ₗ[K] V}
    (hg : ∀ x y, QuadraticMap.polarBilin Q (g x) (g y) = QuadraticMap.polarBilin Q x y)
    (hgρ : ∀ x v, g (ρ' x v) = ρ x (g v)) (u : V) : Q (g u) = Q u := by
  rw [hc (g u), hc' u, ← hgρ, hg]

/-- **Three `τ`-adjoint structures on a quadratic space.**  Among three `τ`-adjoint `E`-structures
`ρ₁, ρ₂, ρ₃` on a quadratic space with nondegenerate polar form, two are conjugate by a
`Q`-isometry commuting with the `E`-actions.  In characteristic 2 with `τ ≠ 1` the compatibility
`Q v = B (ρᵢ c v) v` (for `c + τ c = 1`) is assumed. -/
theorem qconj_three [Module.Finite K V] (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {τ : E ≃ₐ[K] E} (hτ : ∀ x, τ (τ x) = x)
    {ρ₁ ρ₂ ρ₃ : E →ₐ[K] Module.End K V}
    (h₁ : TwAdj (QuadraticMap.polarBilin Q) τ ρ₁) (h₂ : TwAdj (QuadraticMap.polarBilin Q) τ ρ₂)
    (h₃ : TwAdj (QuadraticMap.polarBilin Q) τ ρ₃)
    (hc₁ : (2 : K) = 0 → (∃ x, τ x ≠ x) → ∀ c : E, c + τ c = 1 → ∀ u,
      Q u = QuadraticMap.polarBilin Q (ρ₁ c u) u)
    (hc₂ : (2 : K) = 0 → (∃ x, τ x ≠ x) → ∀ c : E, c + τ c = 1 → ∀ u,
      Q u = QuadraticMap.polarBilin Q (ρ₂ c u) u)
    (hc₃ : (2 : K) = 0 → (∃ x, τ x ≠ x) → ∀ c : E, c + τ c = 1 → ∀ u,
      Q u = QuadraticMap.polarBilin Q (ρ₃ c u) u) :
    QConj Q ρ₂ ρ₁ ∨ QConj Q ρ₃ ρ₁ ∨ QConj Q ρ₃ ρ₂ := by
  have hs : ∀ u v, QuadraticMap.polarBilin Q u v = QuadraticMap.polarBilin Q v u :=
    fun x y => (polarBilin_isSymm Q).eq x y
  by_cases hne : ∃ x, τ x ≠ x
  · have pair : ∀ {ρ ρ' : E →ₐ[K] Module.End K V}, TwAdj (QuadraticMap.polarBilin Q) τ ρ →
        TwAdj (QuadraticMap.polarBilin Q) τ ρ' →
        (∀ c : E, (2 : K) = 0 → c + τ c = 1 → (∀ u, Q u = QuadraticMap.polarBilin Q (ρ c u) u) ∧
          ∀ u, Q u = QuadraticMap.polarBilin Q (ρ' c u) u) → QConj Q ρ' ρ := by
      intro ρ ρ' hρ hρ' hcc
      obtain ⟨g, hg, hgρ⟩ := conj_of_herm hτ hρ hne hnd hs hρ'
      refine ⟨g, ?_, hgρ⟩
      by_cases h2 : (2 : K) = 0
      · obtain ⟨c, hc⟩ := exists_trace_one h2 hτ hne
        obtain ⟨a, b⟩ := hcc c h2 hc
        exact qiso_of_conj_c (τ := τ) c a b hg hgρ
      · exact qiso_of_odd h2 hg
    refine Or.inl (pair h₁ h₂ fun c h2 hc => ⟨?_, ?_⟩)
    · exact fun u => hc₁ h2 hne c hc u
    · exact fun u => hc₂ h2 hne c hc u
  · push Not at hne
    have sa : ∀ {ρ : E →ₐ[K] Module.End K V}, TwAdj (QuadraticMap.polarBilin Q) τ ρ →
        SelfAdj (QuadraticMap.polarBilin Q) ρ := fun hρ x v w => by
      rw [hρ, hne]
    by_cases h2 : (2 : K) = 0
    · obtain h | h | h := qconj_char_two h2 hnd (sa h₁) (sa h₂) (sa h₃)
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
    · have key : ∀ {ρ ρ' : E →ₐ[K] Module.End K V}, FieldExtForms.Conj (QuadraticMap.polarBilin Q) ρ' ρ →
          QConj Q ρ' ρ := by
        rintro ρ ρ' ⟨g, hg, hgρ⟩
        exact ⟨g, qiso_of_odd h2 hg, hgρ⟩
      obtain h | h | h := FieldExtForms.exists_intertwine h2 hnd (polarBilin_isSymm Q) (sa h₁)
        (sa h₂) (sa h₃)
      exacts [Or.inl (key h), Or.inr (Or.inl (key h)), Or.inr (Or.inr (key h))]

end NikolovSegal.MS.Forms.Twisted
