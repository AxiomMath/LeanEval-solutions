module

public import LeanEval.Ore.Sporadic.MLoc.X25.CertAlg
public import LeanEval.Ore.Sporadic.MLoc.X25.CertData

/-!
# X25, Step C: fast unrolled checkers (generated pattern, see `tools/x25/gen_cert.py` header for the data)

`kills K a₀…a₅` : `[a₀,…,a₅] K ≡ 0`; `qfast Q a₀…a₅` : `x Q xᵀ mod 5` (default `1` on ill-shaped input).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

namespace X25

open scoped Matrix

/-- `[a₀,…,a₅] K ≡ 0 (mod 5)` -/
@[expose] def kills (K : List (List ℕ)) (a0 a1 a2 a3 a4 a5 : ℕ) : Bool :=
  match K with
  | [[k00,k01,k02,k03,k04,k05],[k10,k11,k12,k13,k14,k15],[k20,k21,k22,k23,k24,k25],[k30,k31,k32,k33,k34,k35],[k40,k41,k42,k43,k44,k45],[k50,k51,k52,k53,k54,k55]] => ((a0 * k00 + a1 * k10 + a2 * k20 + a3 * k30 + a4 * k40 + a5 * k50) % 5 == 0) && ((a0 * k01 + a1 * k11 + a2 * k21 + a3 * k31 + a4 * k41 + a5 * k51) % 5 == 0) && ((a0 * k02 + a1 * k12 + a2 * k22 + a3 * k32 + a4 * k42 + a5 * k52) % 5 == 0) && ((a0 * k03 + a1 * k13 + a2 * k23 + a3 * k33 + a4 * k43 + a5 * k53) % 5 == 0) && ((a0 * k04 + a1 * k14 + a2 * k24 + a3 * k34 + a4 * k44 + a5 * k54) % 5 == 0) && ((a0 * k05 + a1 * k15 + a2 * k25 + a3 * k35 + a4 * k45 + a5 * k55) % 5 == 0)
  | _ => false

/-- `x Q xᵀ mod 5` -/
@[expose] def qfast (Q : List (List ℕ)) (a0 a1 a2 a3 a4 a5 : ℕ) : ℕ :=
  match Q with
  | [[k00,k01,k02,k03,k04,k05],[k10,k11,k12,k13,k14,k15],[k20,k21,k22,k23,k24,k25],[k30,k31,k32,k33,k34,k35],[k40,k41,k42,k43,k44,k45],[k50,k51,k52,k53,k54,k55]] => (a0 * a0 * k00 + a0 * a1 * k01 + a0 * a2 * k02 + a0 * a3 * k03 + a0 * a4 * k04 + a0 * a5 * k05 + a1 * a0 * k10 + a1 * a1 * k11 + a1 * a2 * k12 + a1 * a3 * k13 + a1 * a4 * k14 + a1 * a5 * k15 + a2 * a0 * k20 + a2 * a1 * k21 + a2 * a2 * k22 + a2 * a3 * k23 + a2 * a4 * k24 + a2 * a5 * k25 + a3 * a0 * k30 + a3 * a1 * k31 + a3 * a2 * k32 + a3 * a3 * k33 + a3 * a4 * k34 + a3 * a5 * k35 + a4 * a0 * k40 + a4 * a1 * k41 + a4 * a2 * k42 + a4 * a3 * k43 + a4 * a4 * k44 + a4 * a5 * k45 + a5 * a0 * k50 + a5 * a1 * k51 + a5 * a2 * k52 + a5 * a3 * k53 + a5 * a4 * k54 + a5 * a5 * k55) % 5
  | _ => 1

theorem kills_sound {K : List (List ℕ)} {a0 a1 a2 a3 a4 a5 : ℕ} (h : kills K a0 a1 a2 a3 a4 a5 = true) :
    Matrix.vecMul (zv [a0, a1, a2, a3, a4, a5]) (Mz K) = 0 := by
  unfold kills at h
  split at h
  · rename_i K0 k00 k01 k02 k03 k04 k05 k10 k11 k12 k13 k14 k15 k20 k21 k22 k23 k24 k25 k30 k31 k32 k33 k34 k35 k40 k41 k42 k43 k44 k45 k50 k51 k52 k53 k54 k55
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have z : ∀ n : ℕ, n % 5 = 0 → (n : ZMod 5) = 0 := fun n hn =>
      (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hn)
    have z0 := z _ h0
    have z1 := z _ h1
    have z2 := z _ h2
    have z3 := z _ h3
    have z4 := z _ h4
    have z5 := z _ h5
    push_cast at z0 z1 z2 z3 z4 z5
    funext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six, zv, vec, Mz, Amat]
    · linear_combination z0
    · linear_combination z1
    · linear_combination z2
    · linear_combination z3
    · linear_combination z4
    · linear_combination z5
  · simp at h

theorem qfast_sound {Q : List (List ℕ)} {a0 a1 a2 a3 a4 a5 : ℕ} (h : qfast Q a0 a1 a2 a3 a4 a5 = 0) :
    qf (Mz Q) (zv [a0, a1, a2, a3, a4, a5]) = 0 := by
  unfold qfast at h
  split at h
  · rename_i K0 k00 k01 k02 k03 k04 k05 k10 k11 k12 k13 k14 k15 k20 k21 k22 k23 k24 k25 k30 k31 k32 k33 k34 k35 k40 k41 k42 k43 k44 k45 k50 k51 k52 k53 k54 k55
    have z := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero h)
    push_cast at z
    rw [qf_eq]
    simp [Fin.sum_univ_six, zv, vec, Mz, Amat]
    linear_combination z
  · simp at h

end X25

end CFSG.LeanEval.Ore.M.C5B
