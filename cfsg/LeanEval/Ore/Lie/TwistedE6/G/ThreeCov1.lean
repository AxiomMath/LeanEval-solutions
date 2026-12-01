module

public import LeanEval.Ore.Lie.TwistedE6.G.Node1CovR
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeCov1M
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeCovDefs

/-!
# ²E₆(3), node 1: `ThreeCov1` — the pure-`A₁` cores `ℓ ∈ ρ(SL₂(3))` are class products

`ℓ = ρ(M)`; by `cov1_cover`, `M = tw a (P c₁ d₁ P⁻¹)` for one of seven pairs, and `d₁ = tw s (g c₁⁻¹ g⁻¹)`
(`cov1_partner`).  With `c = Π(c₁, c₃)`, `e = Π(d₁, c₃⁻¹)` (the `ψ`-parts cancel), `P = Q = t^a Π(P, 1)` and
`ω = t^s Π(g, 1)` (with `t` the outer torus element of `htor_of_cube`, acting on `ρ` by `conjD(-1)` and
commuting with `ψ`), `ℓ = P c P⁻¹ · Q e Q⁻¹` and `ω c⁻¹ ω⁻¹ = e`.  The fixed-point-freeness of `c` on
`NegRadN 1 1` and of `e` on `RadN 1 1` are hypotheses (`Cov1Fpf`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule
open Matrix
open scoped MatrixGroups

section Transport

variable {F : Type*} [Field F] [Finite F]

theorem cov1_bij (hF : Nat.card F = 3) (f : ZMod 3 →+* F) : Function.Bijective f :=
  f.injective.bijective_of_nat_card_le (by rw [hF, Nat.card_zmod])

theorem cov1_cover_F (hF : Nat.card F = 3) (f : ZMod 3 →+* F) (M : SL(2, F)) :
    ∃ i : Fin 7, ∃ a : Bool, ∃ P : SL(2, F),
      M = tw a (P * (cov1F f (cov1C i) * cov1F f (cov1D i)) * P⁻¹) := by
  let e : ZMod 3 ≃+* F := RingEquiv.ofBijective f (cov1_bij hF f)
  obtain ⟨i, a, P, h⟩ := cov1_cover (SpecialLinearGroup.map e.symm.toRingHom M)
  refine ⟨i, a, SpecialLinearGroup.map e.toRingHom P, ?_⟩
  have h' := congrArg (SpecialLinearGroup.map e.toRingHom) h
  have e1 : SpecialLinearGroup.map e.toRingHom (SpecialLinearGroup.map e.symm.toRingHom M) = M :=
    map_symm_map e.symm M
  rw [e1] at h'
  rw [h']
  simp only [map_mul, map_inv, map_tw]
  rfl

theorem cov1_partner_F (hF : Nat.card F = 3) (f : ZMod 3 →+* F) (i : Fin 7) :
    ∃ s : Bool, ∃ g : SL(2, F), cov1F f (cov1D i) = tw s (g * (cov1F f (cov1C i))⁻¹ * g⁻¹) := by
  obtain ⟨s, g, h⟩ := cov1_partner i
  refine ⟨s, SpecialLinearGroup.map f g, ?_⟩
  have h' := congrArg (SpecialLinearGroup.map f) h
  change SpecialLinearGroup.map f (cov1D i) = _
  rw [h']
  simp only [map_mul, map_inv, map_tw]

end Transport

theorem tw_mul' {F : Type*} [Field F] (a : Bool) (X Y : SL(2, F)) :
    tw a (X * Y) = tw a X * tw a Y := by
  cases a
  · rfl
  · simp only [tw, if_true, map_mul]

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- conjugation by `t^a` on the Levi group `Π(M)` -/
theorem tp_key {t : fixedGroup k θ}
    (ht1 : ∀ M, t * rho hθ j3 M * t⁻¹ = rho hθ j3 (conjD (-1 : (Apar θ j3)ˣ) M))
    (ht2 : ∀ g, Commute t (psiLevi θ hθ g)) (a : Bool) (M : Node1M θ) :
    (if a then t else 1) * Node1Pi hθ M * (if a then t else 1)⁻¹ = Node1Pi hθ (tw a M.1, M.2) := by
  cases a
  · simp [tw]
  · simp only [tw, if_true, Node1Pi_apply]
    have e1 : t * (rho hθ j3 M.1 * psiLevi θ hθ M.2) * t⁻¹ =
        (t * rho hθ j3 M.1 * t⁻¹) * (t * psiLevi θ hθ M.2 * t⁻¹) := by group
    rw [e1, ht1, (ht2 M.2).eq]
    simp

/-- the two fixed-point-freeness inputs for the seven source pairs (proved by 224d8883, `Cov1Fpf.lean`) -/
@[expose] def Cov1Fpf (hθ : ∀ c, θ (θ c) = c) (f : ZMod 3 →+* Apar θ j3) (c₃ : SL(3, k)) : Prop :=
  (∀ i : Fin 7, ∀ z ∈ NegRadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f (cov1C i), c₃) * z = z * Node1Pi hθ (cov1F f (cov1C i), c₃) → z = 1) ∧
  (∀ i : Fin 7, ∀ z ∈ RadN k θ (nf 1) 1,
    Node1Pi hθ (cov1F f (cov1D i), c₃⁻¹) * z = z * Node1Pi hθ (cov1F f (cov1D i), c₃⁻¹) → z = 1)

/-- **`ThreeCov1`** from the two fixed-point-freeness inputs. -/
theorem threeCov1_of (hk : Nat.card k = 9) (hfix : Nat.card (Apar θ j3) = 3)
    (f : ZMod 3 →+* Apar θ j3) (c₃ : SL(3, k))
    (hfpf : Cov1Fpf hθ f c₃) : ThreeCov1 hθ := by
  obtain ⟨fpfC, fpfD⟩ := hfpf
  rintro _ ⟨M, rfl⟩
  obtain ⟨t, htL, ht1, ht2⟩ := htor_of_cube hθ (cube_of_card9 hk) (-1 : (Apar θ j3)ˣ)
  let tp : Bool → fixedGroup k θ := fun a => if a then t else 1
  have tp_mem : ∀ a, tp a ∈ LeviN k θ (nf 1) hθ := fun a => by
    cases a
    · exact one_mem _
    · exact htL
  have key := tp_key hθ ht1 ht2
  obtain ⟨i, a, P, hM⟩ := cov1_cover_F hfix f M
  obtain ⟨s, g, hd⟩ := cov1_partner_F hfix f i
  have fC := fpfC i
  have fD := fpfD i
  generalize cov1F f (cov1C i) = c1 at hM hd fC
  generalize cov1F f (cov1D i) = d1 at hM hd fD
  have hρ : ∀ X : SL(2, Apar θ j3), rho hθ j3 X = Node1Pi hθ (X, 1) := fun X => by
    rw [Node1Pi_apply, map_one, mul_one]
  refine ⟨Node1Pi hθ (c1, c₃), mem_leviN_Pi hθ _, Node1Pi hθ (d1, c₃⁻¹), mem_leviN_Pi hθ _,
    tp s * Node1Pi hθ (g, 1), tp a * Node1Pi hθ (P, 1), mul_mem (tp_mem a) (mem_leviN_Pi hθ _),
    tp a * Node1Pi hθ (P, 1), mul_mem (tp_mem a) (mem_leviN_Pi hθ _), ?_, ?_, fC, fD⟩
  · have conjPi : ∀ (x1 : SL(2, Apar θ j3)) (x2 : SL(3, k)),
        (tp a * Node1Pi hθ (P, 1)) * Node1Pi hθ (x1, x2) * (tp a * Node1Pi hθ (P, 1))⁻¹ =
          Node1Pi hθ (tw a (P * x1 * P⁻¹), x2) := by
      intro x1 x2
      have hPm : ((P, 1) * (x1, x2) * (P, 1)⁻¹ : Node1M θ) = (P * x1 * P⁻¹, x2) := by simp
      have h1 : (tp a * Node1Pi hθ (P, 1)) * Node1Pi hθ (x1, x2) * (tp a * Node1Pi hθ (P, 1))⁻¹ =
          tp a * Node1Pi hθ ((P, 1) * (x1, x2) * (P, 1)⁻¹) * (tp a)⁻¹ := by
        rw [map_mul, map_mul, map_inv]; group
      rw [h1, hPm]
      exact key a (P * x1 * P⁻¹, x2)
    rw [conjPi c1 c₃, conjPi d1 c₃⁻¹, ← map_mul, hρ, hM]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul]
      rw [← tw_mul']; congr 1; group
    · simp
  · have e1 : (Node1Pi hθ (c1, c₃))⁻¹ = Node1Pi hθ (c1⁻¹, c₃⁻¹) := by rw [← map_inv]; simp
    rw [e1]
    have := key s ((g, 1) * (c1⁻¹, c₃⁻¹) * (g, 1)⁻¹)
    have h2 : (tp s * Node1Pi hθ (g, 1)) * Node1Pi hθ (c1⁻¹, c₃⁻¹) * (tp s * Node1Pi hθ (g, 1))⁻¹ =
        tp s * Node1Pi hθ ((g, 1) * (c1⁻¹, c₃⁻¹) * (g, 1)⁻¹) * (tp s)⁻¹ := by
      rw [map_mul, map_mul, map_inv]; group
    rw [h2, this]
    simp only [Prod.mk_mul_mk, Prod.inv_mk, one_mul, mul_one, inv_one]
    rw [hd]

end CFSG.LeanEval.Ore.TwistedE6Core
