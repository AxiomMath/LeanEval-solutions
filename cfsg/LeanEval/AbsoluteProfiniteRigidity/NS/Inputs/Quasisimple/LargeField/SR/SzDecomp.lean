module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.SzCover
public import CFSG.LieType.Ree.SuzukiBruhatNormalForm
public import CFSG.LieType.Ree.SuzukiFrobeniusExponents

/-!
# Node `lf-SR-sz-decomp`: `Sz(q) = U · U^W · U · U^W · U`

From the normal form `S D` / `S D W S` (`suzuki_bruhat_normal_form`) and the factorisation
`W S(0,v) W = S D(t^{2-θ}) W S` (`suzuki_bruhat_factorization`, `t = v^θ`), so that every `D(l) W`
and `W` lie in `U · U^W · U`; hence `g ∈ U · (U^W U U^W) · U`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.Blueprint CFSG.LieType.Ree NikolovSegal.Quasisimple.LargeField

variable {a : ℕ} {K : Type} [Field K] [Finite K]

/-- `P = U · (W U W) · U`. -/
@[expose] def srP (a : ℕ) (K : Type) [Field K] : Set (suzukiGroup a K) :=
  {g | ∃ b1 b2 b3 : K × K, g = suzukiSElt a K b1.1 b1.2 *
    (suzukiWElt a K * suzukiSElt a K b2.1 b2.2 * (suzukiWElt a K)⁻¹) * suzukiSElt a K b3.1 b3.2}

theorem sr_S_S (hK : Nat.card K = 2 ^ (2 * a + 1)) (x y : K × K) :
    ∃ z : K × K, suzukiSElt a K x.1 x.2 * suzukiSElt a K y.1 y.2 = suzukiSElt a K z.1 z.2 :=
  ⟨(x.1 + y.1, x.2 + y.2 + x.1 ^ 2 ^ (a + 1) * y.1), suzukiSElt_mul hK _ _ _ _⟩

theorem sr_DW (hK : Nat.card K = 2 ^ (2 * a + 1)) (l : Kˣ) :
    suzukiDElt a K l * suzukiWElt a K ∈ srP a K := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hbij, -⟩ := suzuki_frobenius_exponents a K hK
  obtain ⟨t, ht⟩ := hbij.2 l
  obtain ⟨hchar, ⟨φ, hφ⟩, -⟩ := suzuki_frobenius_exponents a K hK
  obtain ⟨v, hv⟩ := φ.surjective (t : K)
  rw [hφ] at hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact t.ne_zero (by rw [← hv]; exact zero_pow (pow_ne_zero _ two_ne_zero))
  have huv : ((0 : K), v) ≠ (0, 0) := fun h => hv0 (congrArg Prod.snd h)
  obtain ⟨hN, hfac⟩ := suzuki_bruhat_factorization hK 0 v huv
  have htN : (t : K) = suzukiN a 0 v := by
    rw [← hv, suzukiN]; simp [zero_pow (show 2 ^ (a + 1) + 2 ≠ 0 by positivity)]
  have key := suzukiSElt_ext (a := a) (K := K)
    (g := suzukiWElt a K * suzukiSElt a K 0 v * suzukiWElt a K)
    (h := suzukiSElt a K (v / t) (0 / t) * suzukiDElt a K (t ^ (2 - 2 ^ (a + 1) : ℤ)) *
      suzukiWElt a K * suzukiSElt a K ((0 ^ (2 ^ (a + 1) + 1) + v) / t) (v / (t : K) ^ 2 ^ (a + 1)))
    (hfac t htN)
  change t ^ (2 - 2 ^ (a + 1) : ℤ) = l at ht
  rw [ht] at key
  set S1 := suzukiSElt a K (v / t) (0 / t) with hS1
  set S2 := suzukiSElt a K ((0 ^ (2 ^ (a + 1) + 1) + v) / t) (v / (t : K) ^ 2 ^ (a + 1)) with hS2
  have e : suzukiDElt a K l * suzukiWElt a K =
      S1⁻¹ * (suzukiWElt a K * suzukiSElt a K 0 v * suzukiWElt a K) * S2⁻¹ := by
    rw [key]; group
  refine ⟨(v / t, 0 / t + (v / t) ^ (2 ^ (a + 1) + 1)), (0, v),
    ((0 ^ (2 ^ (a + 1) + 1) + v) / t,
      v / (t : K) ^ 2 ^ (a + 1) + ((0 ^ (2 ^ (a + 1) + 1) + v) / t) ^ (2 ^ (a + 1) + 1)), ?_⟩
  rw [e, suzukiWElt_inv, hS1, hS2, suzukiSElt_inv hK, suzukiSElt_inv hK]

theorem sr_W_mem (hK : Nat.card K = 2 ^ (2 * a + 1)) : suzukiWElt a K ∈ srP a K := by
  have := sr_DW hK 1
  rwa [suzukiDElt_one, one_mul] at this

theorem sr_decomp (hK : Nat.card K = 2 ^ (2 * a + 1)) (g : suzukiGroup a K) :
    ∃ a1 a2 a3 a4 a5 : K × K, g = suzukiSElt a K a1.1 a1.2 *
      (suzukiWElt a K * suzukiSElt a K a2.1 a2.2 * (suzukiWElt a K)⁻¹) *
      suzukiSElt a K a3.1 a3.2 *
      (suzukiWElt a K * suzukiSElt a K a4.1 a4.2 * (suzukiWElt a K)⁻¹) * suzukiSElt a K a5.1 a5.2 := by
  have hid : suzukiSElt a K (0 : K) (0 : K) = 1 := suzukiSElt_zero_zero hK
  rcases (suzuki_bruhat_normal_form hK g).1 with ⟨u, v, l, rfl⟩ | ⟨u, v, l, c, d, rfl⟩
  · -- g = S(u,v) D(l) = S(u,v) (D(l) W) W
    obtain ⟨b1, b2, b3, hb⟩ := sr_DW hK l
    obtain ⟨e1, e2, e3, he⟩ := sr_W_mem hK
    obtain ⟨z1, hz1⟩ := sr_S_S hK (u, v) b1
    obtain ⟨z3, hz3⟩ := sr_S_S hK b3 e1
    refine ⟨z1, b2, z3, e2, e3, ?_⟩
    have : suzukiDElt a K l = (suzukiDElt a K l * suzukiWElt a K) * suzukiWElt a K := by
      rw [mul_assoc, suzukiWElt_mul_self, mul_one]
    have key : suzukiSElt a K u v * suzukiDElt a K l =
        suzukiSElt a K u v * (suzukiSElt a K b1.1 b1.2 *
          (suzukiWElt a K * suzukiSElt a K b2.1 b2.2 * (suzukiWElt a K)⁻¹) *
            suzukiSElt a K b3.1 b3.2) *
        (suzukiSElt a K e1.1 e1.2 *
          (suzukiWElt a K * suzukiSElt a K e2.1 e2.2 * (suzukiWElt a K)⁻¹) *
            suzukiSElt a K e3.1 e3.2) := by
      calc suzukiSElt a K u v * suzukiDElt a K l
          = suzukiSElt a K u v * ((suzukiDElt a K l * suzukiWElt a K) * suzukiWElt a K) := by
            rw [← this]
        _ = _ := by rw [hb, ← he]; simp only [mul_assoc]
    rw [key]
    have hz1' : suzukiSElt a K u v * suzukiSElt a K b1.1 b1.2 = suzukiSElt a K z1.1 z1.2 := hz1
    have hz3' : suzukiSElt a K b3.1 b3.2 * suzukiSElt a K e1.1 e1.2 = suzukiSElt a K z3.1 z3.2 := hz3
    rw [← hz1', ← hz3']
    simp only [mul_assoc]
  · -- g = S D W S(c,d)
    obtain ⟨b1, b2, b3, hb⟩ := sr_DW hK l
    obtain ⟨z1, hz1⟩ := sr_S_S hK (u, v) b1
    obtain ⟨z3, hz3⟩ := sr_S_S hK b3 (c, d)
    refine ⟨z1, b2, z3, (0, 0), (0, 0), ?_⟩
    simp only [Prod.fst, Prod.snd, hid, mul_one, mul_inv_cancel]
    have key : suzukiSElt a K u v * suzukiDElt a K l * suzukiWElt a K * suzukiSElt a K c d =
        suzukiSElt a K u v * (suzukiDElt a K l * suzukiWElt a K) * suzukiSElt a K c d := by
      simp only [mul_assoc]
    rw [key, hb]
    have hz1' : suzukiSElt a K u v * suzukiSElt a K b1.1 b1.2 = suzukiSElt a K z1.1 z1.2 := hz1
    have hz3' : suzukiSElt a K b3.1 b3.2 * suzukiSElt a K c d = suzukiSElt a K z3.1 z3.2 := hz3
    rw [← hz1', ← hz3']
    simp only [mul_assoc]

end NikolovSegal.Quasisimple.LargeField.SR
