module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.ClassGroup.Index
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.ClassGroup.CoprimeValue

set_option maxSynthPendingDepth 3

/-!
# Every ideal class contains an invertible integral ideal of norm prime to `m` (Cox Cor. 7.17)
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

namespace QOrd

variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}

theorem exists_invt_coprime (Q : QOrd O) (m : ℕ) (hm : 0 < m) (c : ClassGroup O) :
    ∃ (I : Ideal O) (h : Invt I), h.cls = c ∧ (Nat.card (O ⧸ I)).Coprime m := by
  obtain ⟨a, b, c', hpf, hc⟩ := exists_form_cls (Q := Q) c
  obtain ⟨x, y, hxy, hcop⟩ := exists_coprime_value hpf.prim m hm
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, x * u + y * v = 1 := by
    have := Int.isCoprime_iff_gcd_eq_one.2 hxy
    obtain ⟨u, v, h⟩ := this
    exact ⟨u, v, by linarith⟩
  have hdet : x * u - (-v) * y = 1 := by linarith
  have hpf' := IsPF.of_comp hpf hdet
  refine ⟨Q.Iform (a * x ^ 2 + b * x * y + c' * y ^ 2)
    (2 * a * x * (-v) + b * (x * u + (-v) * y) + 2 * c' * y * u), hpf'.invt, ?_, ?_⟩
  · have := cls_comp hpf hpf' hdet rfl rfl
    rw [← hc]
    exact this
  · show Nat.Coprime (Nat.card (O ⧸ Q.Iq _ _)) m
    rw [natCard_quot hpf'.normEq]
    exact hcop

end QOrd

end RamanujanPetersson
