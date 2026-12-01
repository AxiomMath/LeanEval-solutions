module

public import LeanEval.FiveTransitive.KRadLie5
public import LeanEval.FiveTransitive.HeisRad2Abs

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

attribute [local instance] commutatorElement

namespace KRadData

variable {τ : Tag} (KD : KRadData τ) {F : Type} [Field F] [Fintype F]

/-- **Orbit bound for `K = E · L`.**  Every faithful action of the adjoint group has an orbit of
size at least `2 q^(n'/2+1) q^(n/2)`. -/
theorem full_orbit_ge {Ω : Type} [Finite Ω] [MulAction (adjointGroup τ F) Ω]
    (hfaith : ∀ g : adjointGroup τ F, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, 2 * Fintype.card F ^ (KD.D'.n / 2 + 1) * Fintype.card F ^ (KD.D.n / 2) ≤
      (MulAction.orbit (adjointGroup τ F) y).ncard := by
  classical
  haveI : Finite (adjointGroup τ F) := by
    haveI : Finite (Module.End F (RootModule τ F)) := Module.finite_of_finite F
    infer_instance
  have hq : 0 < Fintype.card F := Fintype.card_pos
  obtain ⟨y, hy⟩ := radical2_orbit_bound (K := KD.K0 F) (Ω := Ω) (F := F) (I := Fin KD.D.n)
    KD.D.par KD.D.par_involutive KD.D.par_ne (KD.hrK (F := F)).x (KD.hrK (F := F)).z
    (KD.hrK (F := F)).hz (KD.hrK (F := F)).ε (KD.hrK (F := F)).hε
    (fun i j a b => by
      have := (KD.hrK (F := F)).hcomm i j a b
      rwa [commutatorElement_def] at this)
    (KD.hrK (F := F)).hzc (KD.hrK (F := F)).E rfl (card_hrK_E KD)
    (fun g hg => Subtype.ext (hfaith g hg))
    (by rw [Fintype.card_fin]; exact KD.hn2)
    (fun A h1 h2 h3 => hirr_K A h1 h2 h3)
    (Fintype.card F ^ (KD.D'.n / 2 + 1)) (Nat.one_le_pow _ _ hq)
    (by
      rw [Fintype.card_fin]
      exact Nat.pow_le_pow_right hq KD.hn)
    (fun K' hE hK' => hL_K K' hE hK')
  rw [Fintype.card_fin] at hy
  refine ⟨y, hy.trans ?_⟩
  exact Set.ncard_le_ncard (by rintro _ ⟨k, rfl⟩; exact ⟨(k : adjointGroup τ F), rfl⟩)
    (Set.toFinite _)

end KRadData

end CFSG.Applications.LeanEval.FiveTransitive
