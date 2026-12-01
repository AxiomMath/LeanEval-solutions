module

public import LeanEval.FiveTransitive.HeisRad6
public import LeanEval.FiveTransitive.Heis2R

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open MulAction

attribute [local instance] commutatorElement

/-- **Root-datum Heisenberg radical, normal-`E` version.**  Same data as `radical_orbit_bound`, but
instead of the conjugate-counting hypothesis `hconj` we assume `E` normal in `K`, irreducibility
of `E/Z`, and that every proper overgroup of `E` has index `≥ Rr`; the conclusion is
`2 * Rr * q^(|I|/2) ≤ |orbit|`. -/
theorem radical2_orbit_bound {K Ω : Type} [Group K] [Finite K] [MulAction K Ω] [Finite Ω]
    {F : Type} [Field F] [Fintype F] {I : Type} [Fintype I] [DecidableEq I] (par : I → I)
    (hpar : ∀ i, par (par i) = i) (hpar_ne : ∀ i, par i ≠ i)
    (x : I → Multiplicative F →* K) (z : Multiplicative F →* K)
    (hz : Function.Injective z) (ε : I → F) (hε : ∀ i, ε i ≠ 0)
    (hcomm : ∀ i j (a b : F),
      x i (Multiplicative.ofAdd a) * x j (Multiplicative.ofAdd b) * (x i (Multiplicative.ofAdd a))⁻¹ *
        (x j (Multiplicative.ofAdd b))⁻¹ =
      if j = par i then z (Multiplicative.ofAdd (ε i * a * b)) else 1)
    (hzc : ∀ i a c, Commute (x i a) (z c))
    (E : Subgroup K) (hE : E = Subgroup.closure (Set.range z ∪ ⋃ i, Set.range (x i)))
    (hcard : Nat.card E = Fintype.card F ^ (Fintype.card I + 1))
    [(Subgroup.closure (Set.range z)).Normal] [E.Normal]
    (hfaith : ∀ g : K, (∀ y : Ω, g • y = y) → g = 1)
    (hI : 2 ≤ Fintype.card I)
    (hirr : ∀ A : Subgroup K, Subgroup.closure (Set.range z) ≤ A → A ≤ E → A.Normal →
      A = Subgroup.closure (Set.range z) ∨ A = E)
    (Rr : ℕ) (hR1 : 1 ≤ Rr) (hMR : Rr ≤ Fintype.card F ^ (Fintype.card I / 2))
    (hL : ∀ K' : Subgroup K, E ≤ K' → K' ≠ ⊤ → Rr ≤ K'.index) :
    ∃ y : Ω, 2 * Rr * Fintype.card F ^ (Fintype.card I / 2) ≤ (MulAction.orbit K y).ncard := by
  classical
  let D : HR K F I := ⟨par, hpar, x, z, hz, ε, hε, hcomm, hzc⟩
  have hZ : Subgroup.closure (Set.range z) = D.Z := by
    have : ((D.Z : Subgroup K) : Set K) = Set.range z := MonoidHom.coe_range z
    rw [← this, Subgroup.closure_eq]
  have hED : E = D.E := hE
  subst hED
  rw [hZ] at hirr
  haveI hN : D.Z.Normal := by rw [← hZ]; infer_instance
  haveI : FaithfulSMul K Ω := ⟨fun {g h} H => by
    have : g * h⁻¹ = 1 := hfaith _ (fun y => by
      rw [mul_smul, H, smul_inv_smul])
    exact mul_inv_eq_one.mp this⟩
  obtain ⟨t, ht⟩ := D.card_even hpar_ne
  have h2 : Fintype.card I / 2 = t := by omega
  have ht1 : 1 ≤ t := by omega
  have hq2 : 2 ≤ Fintype.card F := by
    have := Fintype.one_lt_card (α := F); omega
  rw [h2] at hMR ⊢
  refine heis2R_orbit_bound (Ω := Ω) D.E D.Z D.Z_le_E (Fintype.card F) (Fintype.card F ^ t)
    D.Z_card hq2 Rr hR1 hMR ?_ ?_ D.hEZ
    (fun e he c hc => by
      have := (D.central e he c hc).eq
      rw [this]; group)
    (fun Z0 hZ0 hZ0ne A hA hAc => by
      have := D.hiso_bound hcard hpar_ne Z0 A hZ0 hZ0ne hA hAc
      rwa [h2] at this)
    hirr hL
  · rw [hcard, ht, ← pow_succ', ← pow_add]
    congr 1; omega
  · exact Nat.le_self_pow (by omega) _

end CFSG.Applications.LeanEval.FiveTransitive
