module

public import LeanEval.Ore.Lie.TwistedE6.G.Centr
public import CFSG.LieType.Steinberg.TwistedE6.Weyl

/-!
# ²E₆: action of a product of `hm`'s on root elements, and fixed points on twisted root groups

`HL l = ∏ hm_a(t)` acts on `x_γ(c)` by the scalar `∏ t^{⟨γ, a⟩}`.  If the scalar is `≠ 1` on every
`E₆` root then `HL l` fixes no nontrivial element of a twisted root group `X_β` (`0 < η ht β`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6G

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits
open scoped commutatorElement

variable {k : Type} [Field k] {θ : k →+* k}

/-- product of the torus elements `hm_a(t)`, `(a,t) ∈ l` -/
@[expose] def HL (l : List (Fin (Tag.rank .E6) × kˣ)) : e6Data_valid.minGroup k :=
  (l.map fun p => e6Data_valid.hm k p.1 p.2).prod

/-- the scalar by which `HL l` acts on `x_γ` -/
@[expose] def HLchar (l : List (Fin (Tag.rank .E6) × kˣ)) (γ : Fin (Tag.rank .E6) → ℤ) : kˣ :=
  (l.map fun p => p.2 ^ MinData.toWeight γ p.1).prod

theorem HL_conj {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) :
    ∀ (l : List (Fin (Tag.rank .E6) × kˣ)) (c : k),
      HL l * e6Data_valid.xm k γ c * (HL l)⁻¹ = e6Data_valid.xm k γ ((HLchar l γ : k) * c)
  | [], c => by simp [HL, HLchar]
  | p :: l, c => by
    have e : HL (p :: l) = e6Data_valid.hm k p.1 p.2 * HL l := by simp [HL]
    have e2 : HLchar (p :: l) γ = p.2 ^ MinData.toWeight γ p.1 * HLchar l γ := by simp [HLchar]
    rw [e, e2, show e6Data_valid.hm k p.1 p.2 * HL l * e6Data_valid.xm k γ c *
        (e6Data_valid.hm k p.1 p.2 * HL l)⁻¹ =
      e6Data_valid.hm k p.1 p.2 * (HL l * e6Data_valid.xm k γ c * (HL l)⁻¹) *
        (e6Data_valid.hm k p.1 p.2)⁻¹ by group, HL_conj hγ l c, e6Data_valid.hm_conj_xm k hγ]
    simp [mul_assoc]

/-- A torus element with nontrivial character fixes no nontrivial root element. -/
theorem root_fixed_trivial {l : List (Fin (Tag.rank .E6) × kˣ)} (h : fixedGroup k θ)
    (hh : (h : e6Data_valid.minGroup k) = HL l)
    {η : ℤ}
    {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β)
    (hchar : ∀ α ∈ fibreList β, HLchar l α ≠ 1) (hη : 0 < η * ht β)
    {x : fixedGroup k θ} (hx : x ∈ twistedRootGroup k θ β) (hc : h * x = x * h) : x = 1 := by
  obtain ⟨φ, hφ, hyeq⟩ := exists_decomp_fibreList θ hβ hx
  obtain ⟨hA, hAdef⟩ : ∃ hA : e6Data_valid.minGroup k, (h : e6Data_valid.minGroup k) = hA := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : e6Data_valid.minGroup k, (x : e6Data_valid.minGroup k) = y := ⟨_, rfl⟩
  rw [hydef] at hyeq
  rw [hAdef] at hh
  have hcA : hA * y = y * hA := by
    have := congrArg Subtype.val hc
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, hAdef, hydef] at this
  have hyy : hA * y * hA⁻¹ = y := by rw [hcA]; group
  have hmem : ∀ α ∈ fibreList β, IsRoot .E6 α ∧ proj α = β := fun α hα => mem_fibreList hβ hα
  have hφ' : ∀ α ∈ fibreList β, hA * φ α * hA⁻¹ ∈ e6Data_valid.rootGroup k α := by
    intro α hα
    obtain ⟨c, hcα⟩ := (e6Data_valid.mem_rootGroup k).1 (hφ α hα)
    rw [← hcα, hh, HL_conj (hmem α hα).1]
    exact e6Data_valid.xm_mem_rootGroup k _ _
  have hprod : ((fibreList β).map fun α => hA * φ α * hA⁻¹).prod = hA * y * hA⁻¹ := by
    have := map_list_prod (MulAut.conj hA).toMonoidHom ((fibreList β).map φ)
    rw [hyeq]
    simpa [List.map_map, Function.comp_def] using this.symm
  have hht : ∀ α ∈ fibreList β, ht α = ht β := fun α hα => by
    rw [← ht_proj, (hmem α hα).2]
  have hL : ∀ α ∈ fibreList β, IsRoot .E6 α ∧ 0 < η * ht α := fun α hα =>
    ⟨(hmem α hα).1, by rw [hht α hα]; exact hη⟩
  have hsort : (fibreList β).Pairwise fun α δ => η * ht α ≤ η * ht δ :=
    (nodup_fibreList β).imp_of_mem fun {α δ} hα hδ _ => by
      rw [hht α hα, hht δ hδ]
  have hinj : ProdInjectiveFor (e6Data_valid.rootGroup k) (fibreList β) :=
    e6Data_valid.prodInjective posDef_cartan_E6 η (fibreList β) (nodup_fibreList β) hL hsort
  have hall := hinj φ (fun α => hA * φ α * hA⁻¹) hφ hφ' (by rw [hprod, hyy, hyeq])
  have hone : ∀ α ∈ fibreList β, φ α = 1 := by
    intro α hα
    obtain ⟨c, hcα⟩ := (e6Data_valid.mem_rootGroup k).1 (hφ α hα)
    have e1 := hall α hα
    rw [← hcα, hh, HL_conj (hmem α hα).1] at e1
    have e2 := e6Data_valid.xm_injective k (hmem α hα).1 e1
    have e3 : (((HLchar l α : kˣ) : k) - 1) * c = 0 := by
      have : ((HLchar l α : kˣ) : k) * c = c := e2.symm
      linear_combination this
    have hne : ((HLchar l α : kˣ) : k) - 1 ≠ 0 := by
      intro h0
      apply hchar α hα
      exact Units.ext (by simpa [sub_eq_zero] using h0)
    have hc0 : c = 0 := (mul_eq_zero.1 e3).resolve_left (by simpa using hne)
    rw [← hcα, hc0, e6Data_valid.xm_zero]
  have : y = 1 := by
    rw [hyeq]
    exact List.prod_eq_one (by simpa using fun α hα => hone α hα)
  exact Subtype.ext (hydef.trans this)

end CFSG.LeanEval.Ore.TwistedE6G
