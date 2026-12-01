module

public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Operations

set_option maxSynthPendingDepth 3

/-!
# S4: a commutative algebra lemma
-/

@[expose] public noncomputable section

namespace KLOS.S893

/-- A principal ideal `(a)` is radical if at every maximal ideal `𝔪 ∋ a`, each `m ∈ 𝔪` is
locally a multiple of `a` (`s m ∈ (a)` for some `s ∉ 𝔪`). -/
theorem isRadical_span_singleton_of_local {R : Type*} [CommRing R] (a : R)
    (H : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → a ∈ 𝔪 → ∀ m ∈ 𝔪, ∃ s ∉ 𝔪, s * m ∈ Ideal.span {a}) :
    (Ideal.span {a}).IsRadical := by
  intro b ⟨n, hn⟩
  by_contra hb
  let J : Ideal R :=
    { carrier := {r | r * b ∈ Ideal.span {a}}
      add_mem' := fun {x y} hx hy => by
        simpa [add_mul] using Ideal.add_mem _ hx hy
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simpa [mul_assoc] using Ideal.mul_mem_left _ c hx }
  have hJ : J ≠ ⊤ := by
    intro h
    apply hb
    have : (1 : R) ∈ J := h ▸ Submodule.mem_top
    simpa [J] using this
  obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := Ideal.exists_le_maximal J hJ
  have haJ : a ∈ J := by
    show a * b ∈ Ideal.span {a}
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)
  have ha𝔪 : a ∈ 𝔪 := hJ𝔪 haJ
  have hb𝔪 : b ∈ 𝔪 := h𝔪.isPrime.mem_of_pow_mem n
    ((Ideal.span_singleton_le_iff_mem _).2 ha𝔪 hn)
  obtain ⟨s, hs, hsb⟩ := H 𝔪 h𝔪 ha𝔪 b hb𝔪
  exact hs (hJ𝔪 hsb)

end KLOS.S893

end
