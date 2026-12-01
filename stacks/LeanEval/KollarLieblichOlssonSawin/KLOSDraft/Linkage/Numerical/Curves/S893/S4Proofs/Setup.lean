module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs

set_option maxSynthPendingDepth 3

/-!
# S4 (setup): the polynomial `q(f)` and the ideal-level characterisation of `Z(s_q)`

`ZeroIdealChar` is the interface between the construction of the homogenisation `s_q`
(`S4Proofs/Homog.lean`) and all geometric consequences (`S4Proofs/Consequences.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] (fC : C ⟶ Spec (.of k))
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

/-- The ring map `k[T] ⟶ Γ(C, U)`, `T ↦ f`. -/
def qfHom (P : Pencil L m₁) : k[X] →+* Γ(C, P.U) :=
  Polynomial.eval₂RingHom (@algebraMap k _ _ _ (algGamma fC P.U)) P.f

/-- The map `D_c ∩ U ⟶ C`. -/
def Pencil.Yι (P : Pencil L m₁) (c : C) : P.Y c ⟶ C :=
  ((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U).ι ≫
    (Stacks.Chow.integralComponentAt c).subschemeι

/-- `q(f) ∈ Γ(C, U)` for the ratio `f = s₀/s₁` of a pencil. -/
def qf (P : Pencil L m₁) (q : k[X]) : Γ(C, P.U) :=
  qfHom fC P q

/-- The zero scheme of a section `s` of `L^{m₁ d}` is, over `U`, the closed subscheme cut out by
`q(f)`, and `Z(s)` is contained in `U`. -/
def ZeroIdealChar (P : Pencil L m₁) (q : k[X])
    (s : Γ(pw L (m₁ * q.natDegree), ⊤)) : Prop :=
  ((Stacks.Chow.zeroSchemeOfSection C (pw L (m₁ * q.natDegree)) s).support : Set C) ⊆ P.U ∧
    ∀ (W : C.affineOpens) (hW : W.1 ≤ P.U),
      (Stacks.Chow.zeroSchemeOfSection C (pw L (m₁ * q.natDegree)) s).ideal W =
        Ideal.span {C.presheaf.map (homOfLE hW).op (qf fC P q)}

end KLOS.S893

end
