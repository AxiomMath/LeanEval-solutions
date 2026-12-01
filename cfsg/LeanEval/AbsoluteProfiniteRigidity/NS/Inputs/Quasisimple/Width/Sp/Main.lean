module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Bruhat
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Radical
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Sp.Levi

/-!
# Commutator width of `Sp_{2n}(K)`, `n ≥ 3`, `K` finite (node `wSp-main`)

`g = d(a) u(S₁) l(S₂) u(S₃)`: 22 + 1 + 1 + 1 = 25 commutators. Uniform in `n ≥ 3` and `K`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Sp

open Matrix CFSG.Open

variable {n : ℕ} {K : Type} [Field K]

theorem sp_isCommProd [Finite K] (hn : 3 ≤ n) (g : StatedSp n K) : IsCommProd 25 g := by
  obtain ⟨a, S₁, S₂, S₃, h₁, h₂, h₃, rfl⟩ := sp_bruhat g
  exact (((isCommProd_dSp hn a).mul (isCommProd_uSp (SingerOK.of_three hn) S₁ h₁)).mul (isCommProd_lSp (SingerOK.of_three hn) S₂ h₂)).mul
    (isCommProd_uSp (SingerOK.of_three hn) S₃ h₃)

theorem sp_commWidth [Finite K] (hn : 3 ≤ n) : CommWidthLE (StatedSp n K) 25 :=
  fun g => sp_isCommProd hn g

/-- The projective symplectic group (the corpus carrier). -/
theorem psp_commWidth [Finite K] (hn : 3 ≤ n) : CommWidthLE (StatedProj (StatedSp n K)) 25 := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact IsCommProd.map (QuotientGroup.mk' _) (sp_isCommProd hn g)

end NikolovSegal.Quasisimple.Width.Sp
