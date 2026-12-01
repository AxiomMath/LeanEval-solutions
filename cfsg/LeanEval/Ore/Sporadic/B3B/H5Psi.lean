module

public import LeanEval.Ore.Sporadic.B3B.H5Def

/-!
# H5a: the map `Ψ̄ : C' → Mod = C/⟨t⟩`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

/-- the two generators of `S` -/
@[expose] def genS : Fin 2 → S := ![gL0, gL1]

/-- the concrete equations about the centraliser `C = C_G(t)` (H4 data, first part) -/
structure ConjData (G : Type*) [Group G] where
  φ : Heis frmA →* G
  φinj : Function.Injective φ
  t : G
  ht : φ (Heis.cen 1) = t
  n : Fin 2 → G
  v : Fin 2 → V
  ncomm : ∀ i, n i * t = t * n i
  nacts : ∀ i y, n i * φ y * (n i)⁻¹ = φ (iota ⟨v i, genS i⟩ y)

variable {G : Type*} [Group G] (D : ConjData G)

namespace ConjData

/-- `c` acts on `φ(Heis)` as `X ∈ Mod` -/
@[expose] def Acts (c : G) (X : Mod) : Prop := ∀ y, c * D.φ y * c⁻¹ = D.φ (iota X y)

theorem acts_one : D.Acts 1 1 := by intro y; simp

theorem Acts.mul {D : ConjData G} {c d : G} {X Y : Mod} (hc : D.Acts c X) (hd : D.Acts d Y) : D.Acts (c * d) (X * Y) := by
  intro y
  have e : c * d * D.φ y * (c * d)⁻¹ = c * (d * D.φ y * d⁻¹) * c⁻¹ := by group
  rw [e, hd, hc, map_mul, MulAut.mul_apply]

theorem Acts.inv {D : ConjData G} {c : G} {X : Mod} (hc : D.Acts c X) : D.Acts c⁻¹ X⁻¹ := by
  intro y
  have hz : iota X (iota X⁻¹ y) = y := by
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have h := hc (iota X⁻¹ y)
  rw [hz] at h
  rw [inv_inv, ← h]; group

theorem Acts.unique {D : ConjData G} {c : G} {X Y : Mod} (hX : D.Acts c X) (hY : D.Acts c Y) : X = Y := by
  apply iota_injective
  ext y : 1
  exact D.φinj ((hX y).symm.trans (hY y))

theorem acts_phi (x : Heis frmA) : D.Acts (D.φ x) ⟨x.v, 1⟩ := by
  intro y
  have e : D.φ x * D.φ y * (D.φ x)⁻¹ = D.φ (x * y * x⁻¹) := by simp [map_mul, map_inv]
  rw [e, Heis.conj_apply]
  congr 1
  refine Heis.ext ?_ ?_
  · simp [iota_apply, act_one]
  · simp [iota_apply, act_one, frmA_B]

theorem acts_n (i : Fin 2) : D.Acts (D.n i) ⟨D.v i, genS i⟩ := D.nacts i

end ConjData

end CFSG.LeanEval.Ore.B3B
