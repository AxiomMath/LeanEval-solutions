module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfLspan
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Torus
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePGen

/-!
# ²E₆(4) node 0 fpf: the Levi of node 0 preserves the `α₂`-grading exactly
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwistedE6G

section abs

variable {K : Type*} [Field K] {n : ℕ}

theorem exists_mid {X Y : Module.End K (Fin n →₀ K)} {a b : Fin n}
    (hne : (Y * X) (Finsupp.single a 1) b ≠ 0) :
    ∃ m, X (Finsupp.single a 1) m ≠ 0 ∧ Y (Finsupp.single m 1) b ≠ 0 := by
  have e : (Y * X) (Finsupp.single a 1) =
      (X (Finsupp.single a 1)).sum fun m c => c • Y (Finsupp.single m 1) := by
    rw [Module.End.mul_apply]
    generalize X (Finsupp.single a 1) = v
    conv_lhs => rw [← Finsupp.sum_single v]
    rw [Finsupp.sum, map_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finsupp.smul_single_one, map_smul]
  rw [e, Finsupp.sum, Finsupp.finset_sum_apply] at hne
  obtain ⟨m, hm, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.smul_apply, smul_eq_mul] at hne'
  exact ⟨m, left_ne_zero_of_mul hne', right_ne_zero_of_mul hne'⟩

theorem Pres.mul {G : Fin n → ℤ} {X Y : Module.End K (Fin n →₀ K)} (hX : Pres G X)
    (hY : Pres G Y) : Pres G (Y * X) := by
  intro a b hne
  obtain ⟨m, h1, h2⟩ := exists_mid hne
  rw [hY m b h2, hX a m h1]

theorem Pres.one (G : Fin n → ℤ) : Pres G (1 : Module.End K (Fin n →₀ K)) := by
  intro a b hne
  by_cases h : a = b
  · rw [h]
  · exact absurd (by simp [Finsupp.single_apply, h]) hne

theorem pres_iff_ex {G : Fin n → ℤ} {X : Module.End K (Fin n →₀ K)} : Pres G X ↔ Ex G 0 X := by
  unfold Pres Ex; simp

theorem Pres.add {G : Fin n → ℤ} {X Y : Module.End K (Fin n →₀ K)} (hX : Pres G X)
    (hY : Pres G Y) : Pres G (X + Y) :=
  pres_iff_ex.2 ((pres_iff_ex.1 hX).add (pres_iff_ex.1 hY))

theorem Pres.smul {G : Fin n → ℤ} {X : Module.End K (Fin n →₀ K)} (hX : Pres G X) (c : K) :
    Pres G (c • X) := pres_iff_ex.2 ((pres_iff_ex.1 hX).smul c)

end abs

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- the elements of `minGroup` preserving the grading `G2` exactly, together with their inverses -/
@[expose] def H0 (k : Type) [Field k] : Subgroup (e6Data_valid.minGroup k) where
  carrier := {g | Pres G2 (e6Data_valid.endo k g) ∧ Pres G2 (e6Data_valid.endo k g⁻¹)}
  one_mem' := by simp only [Set.mem_setOf_eq, inv_one, e6Data_valid.endo_one]; exact ⟨Pres.one _, Pres.one _⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨?_, ?_⟩
    · rw [e6Data_valid.endo_mul]; exact Pres.mul hh hg
    · rw [mul_inv_rev, e6Data_valid.endo_mul]; exact Pres.mul hg' hh'
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    exact ⟨by simpa using hg', by simpa using hg⟩

theorem pres_rootOp {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) (h0 : γ (nd 1) = 0) :
    Pres G2 (e6Data.rootOp k γ) := by
  have := ex_rootOp (k := k) hγ
  rw [h0] at this
  exact pres_iff_ex.2 (by simpa using this)

theorem xm_mem_H0 {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) (h0 : γ (nd 1) = 0) (c : k) :
    e6Data_valid.xm k γ c ∈ H0 k := by
  have hp := pres_rootOp (k := k) hγ h0
  have key : ∀ c : k, Pres G2 (e6Data_valid.endo k (e6Data_valid.xm k γ c)) := fun c => by
    rw [e6Data_valid.endo_xm]; exact (Pres.one _).add (hp.smul c)
  refine ⟨key c, ?_⟩
  rw [e6Data_valid.xm_neg]; exact key _

theorem rootGroup_le_H0 {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) (h0 : γ (nd 1) = 0) :
    e6Data_valid.rootGroup k γ ≤ H0 k := by
  intro g hg
  obtain ⟨c, rfl⟩ := (e6Data_valid.mem_rootGroup k).1 hg
  exact xm_mem_H0 hγ h0 c

theorem torus_mem_H0 {x : e6Data_valid.minGroup k} (hx : x ∈ ⨆ a, e6Data_valid.torus k a) :
    x ∈ H0 k := by
  have key : ∀ y : e6Data_valid.minGroup k, y ∈ ⨆ a, e6Data_valid.torus k a →
      Pres G2 (e6Data_valid.endo k y) := by
    intro y hy
    obtain ⟨μ, hμ⟩ := e6Data_valid.exists_diagOp_of_mem_iSup_torus k hy
    rw [hμ]
    intro a b hne
    rw [diagOp_single] at hne
    by_cases h : a = b
    · rw [h]
    · exact absurd (by simp [Finsupp.single_apply, h]) hne
  exact ⟨key x hx, key _ (inv_mem hx)⟩

theorem twistedRootGroup_le_H0 {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β)
    (h0 : β (nf 0) = 0) (g : fixedGroup k θ) (hg : g ∈ twistedRootGroup k θ β) :
    (g : e6Data_valid.minGroup k) ∈ H0 k := by
  obtain ⟨hr, hp⟩ := liftRoot_spec hβ
  rw [mem_twistedRootGroup_iff θ hr hp] at hg
  have l0 : liftRoot β (nd 1) = 0 := by
    have := TwistedE6G.proj_nf0 (liftRoot β)
    rw [hp, h0] at this
    exact this.symm
  have l1 : TwistedE6.rho (liftRoot β) (nd 1) = 0 := by
    have := TwistedE6G.proj_nf0 (TwistedE6.rho (liftRoot β))
    rw [TwistedE6.proj_rho, hp, h0] at this
    exact this.symm
  exact (sup_le (rootGroup_le_H0 hr l0) (rootGroup_le_H0 (TwistedE6.isRoot_rho hr) l1)) hg

theorem levi_pres (hθ : ∀ c, θ (θ c) = c) {g : fixedGroup k θ} (hg : g ∈ LeviN k θ (nf 0) hθ) :
    Pres G2 (e6Data_valid.endo k (g : e6Data_valid.minGroup k)) ∧
      Pres G2 (e6Data_valid.endo k (g : e6Data_valid.minGroup k)⁻¹) := by
  have : LeviN k θ (nf 0) hθ ≤ (H0 k).comap (fixedGroup k θ).subtype := by
    refine sup_le (iSup₂_le fun β hβ => ?_) (iSup_le fun j x hx => ?_)
    · intro x hx
      exact twistedRootGroup_le_H0 (isRoot_of_mem_twistedDatum_roots θ hβ.1) hβ.2 x hx
    · exact torus_mem_H0 (hHat_le_torus (Subgroup.mem_iSup_of_mem j hx))
  exact this hg

end CFSG.LeanEval.Ore.TwistedE6Core
