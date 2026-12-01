module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.Rel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.Spec
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.FibreFlatLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.FibreFlatIdent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.FibreFlatCM

set_option maxSynthPendingDepth 3

/-!
# Leaf L4: not relatively bad ⇒ the fibre ring satisfies `(S₂)`

`D = k[x_ι]`, `T` a Noetherian `D`-algebra, `c : ι → k`, `φ : T → R` surjective with kernel `m_c T`,
`P` a prime of `R`, `Q = φ⁻¹ P` (so `Q ∩ D = m_c`).  If `T_Q` is flat over `D` and `Q` is not
relatively bad then `SkAt R 2 P`.

Proof: `R_P ≅ T_Q / m_c T_Q`.  For the flat local homomorphism `D_{m_c} → T_Q`:
`depth T_Q = depth D_{m_c} + depth R_P` and `dim T_Q = dim D_{m_c} + dim R_P`
(StacksDraft: `RingTheory/Depth/FlatLocalHom.lean`, `FlatBaseChangeLocalization.lean`,
`FlatLocalDimension.lean`), and `depth D_{m_c} = dim D_{m_c} < ∞` (polynomial ring: regular local
⇒ Cohen–Macaulay).  Cancel the finite number `dim D_{m_c}` from `min (N + 2, N + dim R_P) ≤ N + depth R_P`.
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.SmoothCI.S2

theorem skAt_two_of_not_relBad {k ι : Type*} [Field k] [Finite ι] {T R : Type*} [CommRing T]
    [CommRing R] [Algebra (MvPolynomial ι k) T] [IsNoetherianRing T] (φ : T →+* R)
    (hsurj : Function.Surjective φ) (c : ι → k)
    (hker : RingHom.ker φ =
      Ideal.map (algebraMap (MvPolynomial ι k) T) (RingHom.ker (MvPolynomial.eval c)))
    (P : Ideal R) [P.IsPrime]
    (hflat : Module.Flat (MvPolynomial ι k) (Localization.AtPrime (P.comap φ)))
    (hgood : ¬ RelBad (MvPolynomial ι k) T (P.comap φ)) : SkAt R 2 P := by
  classical
  set D := MvPolynomial ι k
  set Q : Ideal T := P.comap φ with hQdef
  set m : Ideal D := RingHom.ker (MvPolynomial.eval c) with hmdef
  haveI : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun a => ⟨MvPolynomial.C a, MvPolynomial.eval_C a⟩
  have hmp : m ≤ Q.under D := fun x hx => by
    have : algebraMap D T x ∈ RingHom.ker φ := by
      rw [hker]; exact Ideal.mem_map_of_mem _ hx
    exact (show φ (algebraMap D T x) ∈ P by rw [RingHom.mem_ker.mp this]; exact P.zero_mem)
  have hp : Q.under D = m := ((Ideal.IsMaximal.eq_of_le inferInstance
    (Ideal.IsPrime.ne_top inferInstance) hmp)).symm
  let A := Localization.AtPrime (Q.under D)
  let B := Localization.AtPrime Q
  letI : Algebra A B := (Localization.localRingHom (Q.under D) Q (algebraMap D T) rfl).toAlgebra
  haveI : IsScalarTower D A B := IsScalarTower.of_algebraMap_eq fun x => by
    show algebraMap D B x = Localization.localRingHom (Q.under D) Q (algebraMap D T) rfl
      (algebraMap D A x)
    rw [IsScalarTower.algebraMap_apply D T B]
    exact (Localization.localRingHom_to_map (Q.under D) Q (algebraMap D T) rfl x).symm
  haveI : IsLocalHom (algebraMap A B) := Localization.isLocalHom_localRingHom _ _ _ _
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing Q.primeCompl B inferInstance
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing (Q.under D).primeCompl A inferInstance
  haveI : Module.Flat A B := FibreFlatIdent.flat_of_localization (D := D) (T := T) (A := A) (B := B) Q
  have hCM : Module.IsMaximalCohenMacaulay A A :=
    FibreFlatCM.isMCM_mvPolynomial_localization (Q.under D) A
  have hfib : Stacks.FlatLocalDimension.closedFibreIdeal A B =
      Ideal.map (algebraMap T B) (RingHom.ker φ) := by
    unfold Stacks.FlatLocalDimension.closedFibreIdeal
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Q.under D) A, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq D A B, IsScalarTower.algebraMap_eq D T B, ← Ideal.map_map,
      hker, hp]
  obtain ⟨e⟩ := FibreFlatIdent.exists_ringEquiv_localization_quotient (B := B) φ hsurj P
  have e' : Localization.AtPrime P ≃+* B ⧸ Stacks.FlatLocalDimension.closedFibreIdeal A B :=
    e.trans (Ideal.quotEquivOfEq hfib.symm)
  have h := FibreFlatLocal.min_two_le_depth_fibre hCM _ e' hgood
  exact h

end KLOS.Bertini.SmoothCI.S2

end
