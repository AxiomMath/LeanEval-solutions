module

public import LeanEval.FiveTransitive.HRc9
public import LeanEval.FiveTransitive.LieBXIso

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

namespace HRc

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] (D : HRc K F I)
  [Fintype I] [Fintype F] [Finite K]

/-- If `g` acts on the generators of `E` compatibly with an additive map `T` on `f`-coordinates,
it does so on all of `E`. -/
theorem conj_closure (g : K) (T : (I → F) →+ (I → F))
    (hgen : ∀ j a, g * D.X j a * g⁻¹ ∈ D.E ∧ D.f (g * D.X j a * g⁻¹) = T (D.f (D.X j a)))
    (hz : ∀ c, g * D.Zc c * g⁻¹ ∈ D.E ∧ D.f (g * D.Zc c * g⁻¹) = T (D.f (D.Zc c))) :
    ∀ e ∈ D.E, g * e * g⁻¹ ∈ D.E ∧ D.f (g * e * g⁻¹) = T (D.f e) := by
  intro e he
  refine Subgroup.closure_induction (p := fun e _ => g * e * g⁻¹ ∈ D.E ∧
    D.f (g * e * g⁻¹) = T (D.f e)) ?_ ?_ ?_ ?_ he
  · intro s hs
    rcases hs with ⟨d, rfl⟩ | hs
    · exact hz (Multiplicative.toAdd d)
    · obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.1 hs |>.imp fun i h => h
      exact hgen i (Multiplicative.toAdd a)
  · refine ⟨by simpa using D.E.one_mem, ?_⟩
    simp only [mul_one, mul_inv_cancel]
    rw [show D.f 1 = 0 from funext D.f_one, map_zero]
  · intro a b ha hb ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    have e : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
    rw [e]
    refine ⟨D.E.mul_mem ha1 hb1, ?_⟩
    have h1 : D.f ((g * a * g⁻¹) * (g * b * g⁻¹)) = D.f (g * a * g⁻¹) + D.f (g * b * g⁻¹) :=
      funext (D.f_mul ha1 hb1)
    have h2 : D.f (a * b) = D.f a + D.f b := funext (D.f_mul ha hb)
    rw [h1, ha2, hb2, h2, map_add]
  · intro a ha ⟨ha1, ha2⟩
    have e : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
    rw [e]
    refine ⟨D.E.inv_mem ha1, ?_⟩
    have h1 : D.f (g * a * g⁻¹)⁻¹ = - D.f (g * a * g⁻¹) := funext (D.f_inv ha1)
    have h2 : D.f a⁻¹ = - D.f a := funext (D.f_inv ha)
    rw [h1, ha2, h2, map_neg]

theorem exists_functional {p : ℕ} [Fact p.Prime] [CharP F p] (Z0 : Subgroup K) (hZ0 : Z0 ≤ D.Z)
    (hZ0ne : Z0 ≠ D.Z) :
    ∃ l : F →+ ZMod p, (∃ u, l u ≠ 0) ∧ ∀ c : F, D.Zc c ∈ Z0 → l c = 0 := by
  let Z0' : AddSubgroup F :=
    { carrier := {c | D.Zc c ∈ Z0}
      zero_mem' := by show D.Zc 0 ∈ Z0; rw [D.Zc_zero]; exact Z0.one_mem
      add_mem' := by
        intro a b ha hb
        show D.Zc (a + b) ∈ Z0
        rw [D.Zc_add]; exact Z0.mul_mem ha hb
      neg_mem' := by
        intro a ha
        show D.Zc (-a) ∈ Z0
        rw [D.Zc_neg]; exact Z0.inv_mem ha }
  have hZ0' : Z0' ≠ ⊤ := by
    intro h
    apply hZ0ne
    refine le_antisymm hZ0 ?_
    intro g hg
    obtain ⟨c, rfl⟩ := D.mem_Z_iff.1 hg
    have : c ∈ Z0' := by rw [h]; trivial
    exact this
  obtain ⟨l, hl, hker⟩ := BX.exists_functional_K (p := p) Z0' hZ0'
  exact ⟨l, hl, fun c hc => hker c hc⟩

end HRc

end CFSG.Applications.LeanEval.FiveTransitive
