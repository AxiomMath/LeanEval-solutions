module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.ProductFamilyTwist.Basic

set_option maxSynthPendingDepth 3

/-!
# The degree-`d` Veronese subsystem `V₀(s, d) ⊆ Γ(X, L₀^d)`

For sections `s₀, …, s_N ∈ Γ(L₀)` the monomial sections of degree `d` (products
`s_{i₁} ⋯ s_{i_d} ∈ Γ(L₀^d)`) span `Veronese s d`, the image of `Γ(ℙᴺ, 𝒪(d)) → Γ(X, L₀^d)`.
Ji's Bertini lemmas 2.13 / 2.15 hold for every linear system `V ⊇ Veronese s d`
(see `Bertini/BertiniDecomp.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L₀ : X.Modules} [IsInvertibleModule X L₀] {N : ℕ}

/-- The product `u · v ∈ Γ(L₀^c)` of `u ∈ Γ(L₀^a)` and `v ∈ Γ(L₀^b)`, `a + b = c`. -/
def mulSec {a b c : ℤ} (h : a + b = c) (u : Γ(tensorPowModule X L₀ a, ⊤))
    (v : Γ(tensorPowModule X L₀ b, ⊤)) : Γ(tensorPowModule X L₀ c, ⊤) :=
  (Stacks.AmpleEventualGeneration.tensorPowAdd h).hom.app ⊤
    (Stacks.ProductFamilyTwist.prodSection u v)

/-- The monomials of degree `n` in the sections `s₀, …, s_N ∈ Γ(L₀)`, as sections of `L₀^n`. -/
inductive IsMonomial (s : Fin (N + 1) → Γ(L₀, ⊤)) :
    (n : ℕ) → Γ(tensorPowModule X L₀ (n : ℤ), ⊤) → Prop
  | base (i : Fin (N + 1)) :
      IsMonomial s 1 ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s i))
  | mul {n : ℕ} {t : Γ(tensorPowModule X L₀ (n : ℤ), ⊤)} (ht : IsMonomial s n t)
      (i : Fin (N + 1)) :
      IsMonomial s (n + 1) (mulSec (a := (n : ℤ)) (b := 1) (c := ((n + 1 : ℕ) : ℤ))
        (by push_cast; rfl) t ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s i)))

/-- `V₀(s, d)`: the span of the degree-`d` monomials in `s`, a subspace of `Γ(X, L₀^d)`. -/
def Veronese (f : X ⟶ Spec (.of k)) (s : Fin (N + 1) → Γ(L₀, ⊤)) (d : ℕ) :
    KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ)) :=
  Submodule.span k {t | ∃ u : Γ(tensorPowModule X L₀ (d : ℤ), ⊤), IsMonomial s d u ∧
    t = (show Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ)) from u)}

/-- `V ⊆ Γ(L₀^d)` contains the degree-`d` Veronese system of a closed embedding
`X ↪ ℙᴺ_k` given by sections of `L₀` (so `L₀` is very ample and `V ⊇ im Γ(ℙᴺ, 𝒪(d))`). -/
def ContainsVeronese (f : X ⟶ Spec (.of k)) (L₀ : X.Modules) [IsInvertibleModule X L₀] (d : ℕ)
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) : Prop :=
  ∃ (N : ℕ) (s : Fin (N + 1) → Γ(L₀, ⊤))
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks s),
    IsClosedImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f) ∧
      Veronese f s d ≤ V

theorem ContainsVeronese.veryAmple {d : ℕ} {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))}
    (h : ContainsVeronese f L₀ d V) : IsVeryAmpleModule f L₀ := by
  obtain ⟨N, s, hs, hci, -⟩ := h
  exact ⟨N, s, hs, hci⟩

theorem containsVeronese_top {d : ℕ} (hL₀ : IsVeryAmpleModule f L₀) :
    ContainsVeronese f L₀ d (⊤ : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) := by
  obtain ⟨N, s, hs, hci⟩ := hL₀
  exact ⟨N, s, hs, hci, le_top⟩

end KLOS.Ji

end
