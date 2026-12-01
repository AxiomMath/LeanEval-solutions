module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Induction

set_option maxSynthPendingDepth 3

/-!
# Bertini for tuples of sections (book 10.1.16(1),(4) applied `c` times; Jouanolou 6.3)

EXTERNAL (to be proved in the Bertini cluster).  The single-step interfaces of `Section16.lean`
cannot be iterated: genericity must hold for the *tuple* `(s₁,…,s_c) ∈ V_m(P)^c` (a nonzero
polynomial on the product space) with `m₀` uniform, while the successive intersections depend on
the earlier members.  Route: Jouanolou-type irreducibility for the map `X ⇢ ℙ(V_m(P)^∨)` (an
immersion off `P` for `m ≫ 0`, Stacks 0FD5) and codimension-`c` linear sections, i.e. induct on `c`
with the *generic* tuple over the function field of the parameter space.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

/-- **Tuple Bertini** (book 10.1.16(1) applied `c` times).  `X` normal projective variety of
dimension `n`, `L` ample, `P` a finite set of closed points, `c < n`.  For `m ≫ 0` and *general*
`(s₁,…,s_c) ∈ V_m(P)^c`: every `Z(s_i)` is a prime divisor, and `W = ⋂ Z(s_i)` is irreducible of
dimension `n - c` and contains `P`. -/
theorem bertini_tuple_irreducible [CharZero k] [IsProper f] {n : ℕ} (hX : NPVar X k f)
    (hdim : topologicalKrullDim X = n) (hL : Scheme.Modules.IsAmple X L)
    (P : Set X) (hPf : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x}) (c : ℕ) (hc : c < n) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
      ∀ [FiniteDimensional k (vanishingSections k f
        (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m)],
      IsGeneral (k := k) (V := Fin c → vanishingSections k f
        (Scheme.IdealSheafData.vanishingIdeal ⟨closure P, isClosed_closure⟩) L m)
        (fun s => (∃ H : Fin c → CodimOne X,
            ∀ i, closure {(H i).1} = zeroLocus (tensorPowModule X L m) (sec (s i))) ∧
          P ⊆ ⋂ i, zeroLocus (tensorPowModule X L m) (sec (s i)) ∧
          IsIrreducible (⋂ i, zeroLocus (tensorPowModule X L m) (sec (s i))) ∧
          topologicalKrullDim (⋂ i, zeroLocus (tensorPowModule X L m) (sec (s i)) : Set X) =
            ((n - c : ℕ) : WithBot ℕ∞)) := by
  haveI : IsProper f := hX.isProper
  haveI : Infinite k := CharZero.infinite k
  have hdim' : topologicalKrullDim X = (n : WithBot ℕ∞) := hdim
  obtain ⟨m₀, hm₀⟩ := Tuple.exists_isGeneral_good hX hdim' hL P hPf hPc
  refine ⟨m₀, fun m hm _ => ?_⟩
  have hGc := hm₀ m hm c hc
  -- each member is a prime divisor
  have hdiv : ∀ i : Fin c, IsGeneral (k := k) (V := Fin c → Tuple.VS f L P m) (fun t =>
      ∃ H : CodimOne X, closure {H.1} = zeroLocus (tensorPowModule X L m) (sec (t i))) := by
    intro i
    have h1 : 1 < n := by have := Fin.pos i; omega
    have hπ := IsGeneral.comap_surj (k := k)
      (LinearMap.funLeft k (Tuple.VS f L P m) (fun _ : Fin 1 => i))
      (LinearMap.funLeft_surjective_of_injective k _ _ (fun a b _ => Subsingleton.elim a b))
      (hm₀ m hm 1 h1)
    refine hπ.mono fun t ht => ?_
    have hset : (⋂ j : Fin 1, zeroLocus (tensorPowModule X L m) (sec (t i))) =
        zeroLocus (tensorPowModule X L m) (sec (t i)) := Set.iInter_const _
    obtain ⟨hgi, hd⟩ := ht
    have hgi' : Tuple.GI f (Tuple.tupleIdeal (tensorPowModule X L m) fun _ : Fin 1 => sec (t i)) :=
      hgi
    have hd' : topologicalKrullDim (⋂ _ : Fin 1, zeroLocus (tensorPowModule X L m) (sec (t i)) :
        Set X) = ((n - 1 : ℕ) : WithBot ℕ∞) := hd
    rw [hset] at hd'
    have hirr := hgi'.isIrreducible
    have hsupp : ((Tuple.tupleIdeal (tensorPowModule X L m) fun _ : Fin 1 => sec (t i)).support :
        Set X) = zeroLocus (tensorPowModule X L m) (sec (t i)) := by
      rw [← Tuple.iInter_zeroLocus_eq_support]; exact hset
    have hcl : IsClosed (zeroLocus (tensorPowModule X L m) (sec (t i))) :=
      (zeroSchemeOfSection X (tensorPowModule X L m) (sec (t i))).support.isClosed
    rw [hsupp] at hirr
    exact Tuple.exists_codimOne_closure_eq hX hdim' (by omega) _ hcl hirr hd'
  have hall := IsGeneral.forall_finite hdiv
  refine (hGc.and hall).mono fun t ⟨hGood, hH⟩ => ?_
  choose H hH using hH
  refine ⟨⟨H, hH⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact Set.mem_iInter.mpr fun i => Tuple.Proved.mem_zeroLocus_of_mem_VS f L P m (t i) x hx
  · rw [Tuple.iInter_zeroLocus_eq_support]; exact hGood.1.isIrreducible
  · exact hGood.2


end KLOS.Bertini

end
