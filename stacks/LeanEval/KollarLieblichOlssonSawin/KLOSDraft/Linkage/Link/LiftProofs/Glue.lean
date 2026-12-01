module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.GlueProofs.GlueUnion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Linked.Main

set_option maxSynthPendingDepth 3

/-!
# Gluing on `Z ∪ W` and Bertini with prescribed trace (H4, H6; book 8.7.2 `(⇐)`)

* `exists_glue` (H4): two sections `s_Z ∈ Γ(Z, L^m)`, `s_W ∈ Γ(W, L^m)` with the same restriction to the
  scheme-theoretic intersection `Z ∩ W` glue to a section of `L^m` on the scheme-theoretic union
  (the closed subscheme with ideal `I_Z ∩ I_W`; exact sequence
  `0 → O_{Z∪W} → O_Z ⊕ O_W → O_{Z∩W} → 0`), and by Serre surjectivity (`serre_surjective` for
  the closed immersion of the union) a power of the glued section lifts to a section `t` of
  `L^{m'}` on `X` whose zero set has the prescribed traces on `Z` and `W` (powers do not change
  nonvanishing loci).
* `exists_linked_of_section` (H6): Bertini II with prescribed trace: a section `t` with the right
  traces can be replaced by one with *irreducible* zero set.  (Raise `t` to a high power `b`; the
  system `U = V_Σ + k t^b`, `V_Σ` the sections vanishing on `Σ = Z ∪ W`, is base point free off
  `Σ ∩ Z(t)`, which has codimension `≥ 2` unless `Z = X` or `W = X`, hence is mobile with image of
  dimension `≥ 2` (`Stacks` 0FD5 `exists_bound_generatesOffSupport`); apply `bertini_irreducible`
  and `exists_affine_translate`.  If `Z = X` (resp. `W = X`) take `H = H_Z` (resp. `H_W`).)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

/-- **H4, gluing on the union and lifting** (EXTERNAL; Stacks 01XT-type gluing for the
Mayer–Vietoris sequence of the ideals `I_Z ∩ I_W`, `I_Z + I_W`, plus Serre surjectivity). -/
theorem exists_glue (h : NPVar X k f) (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L)
    (Z W : Set X) (hZ : IsClosed Z) (hW : IsClosed W) {m : ℕ} (hm : 0 < m)
    (sZ : SecAlong (redSubι Z) L m) (sW : SecAlong (redSubι W) L m)
    (hsZW : resZ L m Z W sZ = resW L m Z W sW) :
    ∃ m' : ℕ, 0 < m' ∧ ∃ t : Γ(tensorPowModule X L m', ⊤),
      (Stacks.Ample.nonvanishingLocus _ t)ᶜ ∩ Z = zeroAlong (redSubι Z) L m sZ ∧
      (Stacks.Ample.nonvanishingLocus _ t)ᶜ ∩ W = zeroAlong (redSubι W) L m sW := by
  obtain ⟨sU, hZ', hW'⟩ := exists_glue_union L Z W sZ sW hsZW
  obtain ⟨m₀, hm₀⟩ := serre_surjective h L hL (unionι Z W)
  obtain ⟨Pg, P, -, hpb, hres, hzero⟩ := exists_secPow L (a := m₀ + 1) (Nat.succ_pos _) m
  have hge : m₀ ≤ m * (m₀ + 1) := by nlinarith
  obtain ⟨t, ht⟩ := hm₀ (m * (m₀ + 1)) hge (P (unionι Z W) sU)
  have key : ∀ (T : Set X) (hT : IsClosed T) (jT : redSub T ⟶ unionSub Z W)
      (e : jT ≫ unionι Z W = redSubι T) (sT : SecAlong (redSubι T) L m)
      (hsT : (congrArg (fun ι => SecAlong ι L m) e).mp (resAlong (unionι Z W) jT L m sU) = sT),
      (Stacks.Ample.nonvanishingLocus _ t)ᶜ ∩ T = zeroAlong (redSubι T) L m sT := by
    intro T hT jT e sT hsT
    have h1 : pullbackGlobalSections (redSubι T) _ t =
        (congrArg (fun ι => SecAlong ι L (m * (m₀ + 1))) e).mp
          (resAlong (unionι Z W) jT L (m * (m₀ + 1)) (pullbackGlobalSections (unionι Z W) _ t)) := by
      rw [resAlong_pullbackGlobalSections, cast_pullbackGlobalSections e]
    have h2 : pullbackGlobalSections (redSubι T) _ t = P (redSubι T) sT := by
      rw [h1, ht, ← hres (unionι Z W) jT (redSubι T) e sU, hsT]
    have h3 := zeroAlong_pullbackGlobalSections (redSubι T) L (m * (m₀ + 1)) t
    rw [h2, hzero, range_redSubι hT] at h3
    rw [h3, Set.inter_comm]
  exact ⟨m * (m₀ + 1), Nat.mul_pos hm (Nat.succ_pos _), t,
    key Z hZ (unionJZ Z W) (unionJZ_ι Z W) sZ hZ',
    key W hW (unionJW Z W) (unionJW_ι Z W) sW hW'⟩

/-- **H6, Bertini II with prescribed trace** (EXTERNAL; see the module docstring). -/
theorem exists_linked_of_section {n r : ℕ} (h : Hr X k f n r) (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L) (Z W : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hW : IsClosed W ∧ IsIrreducible W) (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ))
    (HZ HW : CodimOne X) (hHZ : InQL L HZ) (hHW : InQL L HW) (hdZ : Disjoint (PD HZ) (Z ∩ W))
    (hdW : Disjoint (PD HW) (Z ∩ W)) {m : ℕ} (hm : 0 < m) (t : Γ(tensorPowModule X L m, ⊤))
    (htZ : (Stacks.Ample.nonvanishingLocus _ t)ᶜ ∩ Z = PD HZ ∩ Z)
    (htW : (Stacks.Ample.nonvanishingLocus _ t)ᶜ ∩ W = PD HW ∩ W) :
    ∃ H : CodimOne X, InQL L H ∧ PD H ∩ Z = PD HZ ∩ Z ∧ PD H ∩ W = PD HW ∩ W :=
  exists_linked_of_section' h L hL Z W hZ hW hdim HZ HW hHZ hHW hdZ hdW hm t htZ htW

end KLOS.Link.Lift

end
