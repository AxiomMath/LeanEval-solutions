module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeCovDefs
public import LeanEval.Ore.Lie.TwistedE6.G.Sl2Cov3
public import LeanEval.Ore.Lie.TwistedE6.G.Sl3Cov9K
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviTor3

/-!
# ²E₆(3), node 1: `ThreeCovR` from the matrix covers, `ω`, and the fpf of the two sources

`assemble_classProd`: for `x = (x₁, x₃)` covered as `x₁ = tw a (P₂ c₁ P₂⁻¹) · tw b (Q₂ c₁⁻¹ Q₂⁻¹)` and
`x₃ = P₃ c₃ P₃⁻¹ · Q₃ α(c₃⁻¹) Q₃⁻¹`, with `c = Π(c₁,c₃)` fixed-point-free on `NegRadN 1 1` and `ω` as in
`Node1Omega`, `Π x` is a class product.  The twist `tw` is realised by the torus element of `htor_of_cube`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- the Weyl element `ω = n_{w^P}`: acts trivially on `ρ(SL₂)`, as `alphaSL` on `ψ(SL₃)`, swaps the radicals -/
structure Node1Omega (ω : fixedGroup k θ) : Prop where
  rho_fix : ∀ M, ω * rho hθ j3 M * ω⁻¹ = rho hθ j3 M
  psi_act : ∀ g, ω * psiLevi θ hθ g * ω⁻¹ = psiLevi θ hθ (alphaSL θ g)
  rad : ∀ z ∈ RadN k θ (nf 1) 1, ω⁻¹ * z * ω ∈ NegRadN k θ (nf 1) 1

theorem G1N_le_G1node1 : G1N k θ (nf 1) ≤ G1node1 hθ := by
  refine iSup₂_le fun β hβ => ?_
  have hroot := (mem_roots_iff k θ).1 hβ.1
  rcases lt_or_gt_of_ne (f4_ht_ne_zero β hroot) with hlt | hgt
  · exact le_trans (le_iSup₂_of_le (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧
      wtN (nf 1) β = 0 ∧ ht β < 0}) => twistedRootGroup k θ β) β ⟨hβ.1, hβ.2, hlt⟩ le_rfl) (negLN_node1_le hθ)
  · exact le_trans (le_iSup₂_of_le (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧
      wtN (nf 1) β = 0 ∧ 0 < ht β}) => twistedRootGroup k θ β) β ⟨hβ.1, hβ.2, hgt⟩ le_rfl) (posLN_node1_le hθ)

theorem mem_leviN_Pi (x : Node1M θ) : Node1Pi hθ x ∈ LeviN k θ (nf 1) hθ :=
  G1node1_le_leviN hθ ⟨x, rfl⟩

theorem assemble_classProd
    (ht : ∃ t ∈ LeviN k θ (nf 1) hθ,
      (∀ M, t * rho hθ j3 M * t⁻¹ = rho hθ j3 (conjD (-1 : (Apar θ j3)ˣ) M)) ∧
        ∀ g, Commute t (psiLevi θ hθ g))
    {ω : fixedGroup k θ} (hω : Node1Omega hθ ω)
    (c1 : SL(2, Apar θ j3)) (c3 : SL(3, k))
    (hfpf : ∀ z ∈ NegRadN k θ (nf 1) 1, Node1Pi hθ (c1, c3) * z = z * Node1Pi hθ (c1, c3) → z = 1)
    (x : Node1M θ) (a b : Bool) (P2 Q2 : SL(2, Apar θ j3)) (P3 Q3 : SL(3, k))
    (h1 : x.1 = tw a (P2 * c1 * P2⁻¹) * tw b (Q2 * c1⁻¹ * Q2⁻¹))
    (h3 : x.2 = P3 * c3 * P3⁻¹ * (Q3 * alphaSL θ c3⁻¹ * Q3⁻¹)) :
    ClassProd hθ (Node1Pi hθ x) := by
  obtain ⟨t, htL, ht1, ht2⟩ := ht
  let tp : Bool → fixedGroup k θ := fun a => if a then t else 1
  have tp_mem : ∀ a, tp a ∈ LeviN k θ (nf 1) hθ := fun a => by
    cases a
    · exact one_mem _
    · exact htL
  have key : ∀ (a : Bool) (M : Node1M θ),
      tp a * Node1Pi hθ M * (tp a)⁻¹ = Node1Pi hθ (tw a M.1, M.2) := by
    intro a M
    cases a
    · simp [tp, tw]
    · simp only [tp, tw, if_true, Node1Pi_apply]
      have e1 : t * (rho hθ j3 M.1 * psiLevi θ hθ M.2) * t⁻¹ =
          (t * rho hθ j3 M.1 * t⁻¹) * (t * psiLevi θ hθ M.2 * t⁻¹) := by group
      rw [e1, ht1, (ht2 M.2).eq]
      simp
  have hωe : ω * (Node1Pi hθ (c1, c3))⁻¹ * ω⁻¹ = Node1Pi hθ (c1⁻¹, alphaSL θ c3⁻¹) := by
    rw [← map_inv, Node1Pi_apply, Node1Pi_apply]
    have e1 : ω * (rho hθ j3 (c1, c3)⁻¹.1 * psiLevi θ hθ (c1, c3)⁻¹.2) * ω⁻¹ =
        (ω * rho hθ j3 (c1, c3)⁻¹.1 * ω⁻¹) * (ω * psiLevi θ hθ (c1, c3)⁻¹.2 * ω⁻¹) := by group
    rw [e1, hω.rho_fix, hω.psi_act]
    simp only [Prod.fst_inv, Prod.snd_inv]
  refine ⟨Node1Pi hθ (c1, c3), mem_leviN_Pi hθ _, Node1Pi hθ (c1⁻¹, alphaSL θ c3⁻¹),
    mem_leviN_Pi hθ _, ω, tp a * Node1Pi hθ (P2, P3), mul_mem (tp_mem a) (mem_leviN_Pi hθ _),
    tp b * Node1Pi hθ (Q2, Q3), mul_mem (tp_mem b) (mem_leviN_Pi hθ _), ?_, hωe, hfpf, ?_⟩
  · have conjPi : ∀ (a : Bool) (m c : Node1M θ),
        (tp a * Node1Pi hθ m) * Node1Pi hθ c * (tp a * Node1Pi hθ m)⁻¹ =
          Node1Pi hθ (tw a (m * c * m⁻¹).1, (m * c * m⁻¹).2) := by
      intro a m c
      have : (tp a * Node1Pi hθ m) * Node1Pi hθ c * (tp a * Node1Pi hθ m)⁻¹ =
          tp a * Node1Pi hθ (m * c * m⁻¹) * (tp a)⁻¹ := by
        rw [map_mul, map_mul, map_inv]; group
      rw [this, key]
    have hP := conjPi a (P2, P3) (c1, c3)
    have hQ := conjPi b (Q2, Q3) (c1⁻¹, alphaSL θ c3⁻¹)
    simp only [Prod.mk_mul_mk, Prod.inv_mk] at hP hQ
    rw [hP, hQ, ← map_mul]
    congr 1
    exact Prod.ext h1 h3
  · intro z hz hcomm
    set c := Node1Pi hθ (c1, c3) with hc
    have h' : c⁻¹ * (ω⁻¹ * z * ω) = (ω⁻¹ * z * ω) * c⁻¹ := by
      have := hcomm
      rw [← hωe] at this
      calc c⁻¹ * (ω⁻¹ * z * ω) = ω⁻¹ * (ω * c⁻¹ * ω⁻¹ * z) * ω := by group
        _ = ω⁻¹ * (z * (ω * c⁻¹ * ω⁻¹)) * ω := by rw [this]
        _ = (ω⁻¹ * z * ω) * c⁻¹ := by group
    have h'' : c * (ω⁻¹ * z * ω) = (ω⁻¹ * z * ω) * c :=
      (Commute.inv_left (show Commute c⁻¹ (ω⁻¹ * z * ω) from h')).eq.symm ▸ by
        simpa using (Commute.inv_left (show Commute c⁻¹ (ω⁻¹ * z * ω) from h')).eq
    have h1' := hfpf _ (hω.rad z hz) h''
    calc z = ω * (ω⁻¹ * z * ω) * ω⁻¹ := by group
      _ = 1 := by rw [h1']; group

end CFSG.LeanEval.Ore.TwistedE6Core
