module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen

/-! # `|Aut T| ≤ |T|^c` from bounded generation (node `rc-autbound`)
An automorphism is determined by the images of `c` generators (`MonoidHom.eq_of_eqOn_dense`-type
argument: two homs agreeing on a generating set agree), so `MulAut T ↪ (Fin c → T)`. -/

public section

namespace NikolovSegal.RelComm

universe u

theorem autBound_of_boundedGen (h : BoundedGenSimple.{u}) :
    ∃ c : ℕ, ∀ (T : Type u) [Group T] [Finite T], IsSimpleGroup T → ¬ IsMulCommutative T →
      Nat.card (MulAut T) ≤ Nat.card T ^ c := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun T _ _ hs hn => ?_⟩
  obtain ⟨x, hx⟩ := hc T hs hn
  have hinj : Function.Injective (fun φ : MulAut T => fun i => φ (x i)) := by
    intro φ ψ hφψ
    have : MonoidHom.eqLocus (φ : T →* T) (ψ : T →* T) = ⊤ := by
      rw [eq_top_iff, ← hx, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact congrFun hφψ i
    ext t
    have ht : t ∈ MonoidHom.eqLocus (φ : T →* T) (ψ : T →* T) := this ▸ Subgroup.mem_top t
    exact ht
  haveI : Finite (Fin c → T) := inferInstance
  haveI : Finite (MulAut T) := Finite.of_injective _ hinj
  calc Nat.card (MulAut T) ≤ Nat.card (Fin c → T) := Nat.card_le_card_of_injective _ hinj
    _ = Nat.card T ^ c := by simp [Nat.card_fun]

end NikolovSegal.RelComm
