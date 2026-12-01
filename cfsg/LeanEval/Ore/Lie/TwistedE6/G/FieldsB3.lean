module

public import LeanEval.Ore.Lie.TwistedE6.G.FieldsB2

/-!
# ²E₆ `GaussCore` fields, part B3: `tor_conj`

A torus element `T = torusHom u` scales the `E₆` root element `x_γ(c)` by `χ = ∏ u_b ^ ⟨γ, b⟩`
(`exc3_torusHom_conj_xm`).  Since `T` and `x_j(c)` lie in the fixed group, `χ` is `θ`-fixed
(fixed root) resp. `θ χ = χ'` (pair).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal
  CFSG.ClassicalInvolution.Q3
open MinData.Valid

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

namespace B

/-- `Tor` normalises every twisted root group -/
theorem tor_conj_mem {T : fixedGroup k θ} (hT : T ∈ Tor hθ) {β : Fin (Tag.rank .F4) → ℤ}
    (hβ : IsRoot .F4 β) {x : fixedGroup k θ} (hx : x ∈ twistedRootGroup k θ β) :
    T * x * T⁻¹ ∈ twistedRootGroup k θ β := by
  have hβ' : β ∈ (twistedDatum k θ).roots := by rw [twistedDatum_roots]; exact hβ
  exact (Subgroup.mem_normalizer_iff.mp (CFSG.LieType.Steinberg.iSup_le_normalizer_rootGroup
    (twistedDatum_isCTGroupDatum θ hθ (iSup_twistedDatum_rootGroup θ hθ)) hβ'
    (A.tor_le_hHat hθ hT)) x).mp hx

theorem fix_conj {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) (hfix : TwistedE6.rho γ = γ)
    {T : fixedGroup k θ} (hT : T ∈ Tor hθ) {u : Fin (Tag.rank .E6) → kˣ}
    (hu : torusHom k u = (T : e6Data_valid.minGroup k)) :
    ∃ ε : (fixedFieldE6 θ)ˣ, ∀ c : k, (T : e6Data_valid.minGroup k) * e6Data_valid.xm k γ c *
      (T : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k γ ((ε : k) * c) := by
  set χ : kˣ := ∏ b, u b ^ MinData.toWeight γ b with hχ
  have h1 : ∀ c : k, (T : e6Data_valid.minGroup k) * e6Data_valid.xm k γ c *
      (T : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k γ ((χ : k) * c) := fun c => by
    rw [← hu]; exact exc3_torusHom_conj_xm u hγ c
  have hmem := tor_conj_mem hθ hT (isRoot_proj hγ) (xFixed_mem θ hγ hfix 1 (map_one θ))
  obtain ⟨d, hd, hdv⟩ := (mem_twistedRootGroup_iff_of_fixed θ hγ rfl hfix _).1 hmem
  have e : ((T * xFixed θ hγ hfix 1 (map_one θ) * T⁻¹ : fixedGroup k θ) :
      e6Data_valid.minGroup k) = e6Data_valid.xm k γ ((χ : k) * 1) := h1 1
  rw [e] at hdv
  have hdχ : (χ : k) * 1 = d := e6Data_valid.xm_injective k hγ hdv
  have hfχ : θ (χ : k) = χ := by rw [mul_one] at hdχ; rw [hdχ]; exact hd
  refine ⟨Units.mk0 ⟨(χ : k), hfχ⟩ (fun h => χ.ne_zero (congrArg Subtype.val h)), fun c => ?_⟩
  exact h1 c

theorem pair_conj {γ γ' : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) (hρ : TwistedE6.rho γ = γ')
    (hne : γ' ≠ γ) (hts : twistSign γ = 1)
    {T : fixedGroup k θ} (hT : T ∈ Tor hθ) {u : Fin (Tag.rank .E6) → kˣ}
    (hu : torusHom k u = (T : e6Data_valid.minGroup k)) :
    ∃ ε : kˣ, ∀ c : k, (T : e6Data_valid.minGroup k) *
      (e6Data_valid.xm k γ c * e6Data_valid.xm k γ' (θ c)) * (T : e6Data_valid.minGroup k)⁻¹ =
      e6Data_valid.xm k γ ((ε : k) * c) * e6Data_valid.xm k γ' (θ ((ε : k) * c)) := by
  subst hρ
  set χ : kˣ := ∏ b, u b ^ MinData.toWeight γ b with hχ
  set χ' : kˣ := ∏ b, u b ^ MinData.toWeight (TwistedE6.rho γ) b with hχ'
  have h1 : ∀ c : k, (T : e6Data_valid.minGroup k) * e6Data_valid.xm k γ c *
      (T : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k γ ((χ : k) * c) := fun c => by
    rw [← hu]; exact exc3_torusHom_conj_xm u hγ c
  have h2 : ∀ c : k, (T : e6Data_valid.minGroup k) * e6Data_valid.xm k (TwistedE6.rho γ) c *
      (T : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k (TwistedE6.rho γ) ((χ' : k) * c) :=
    fun c => by rw [← hu]; exact exc3_torusHom_conj_xm u (isRoot_rho hγ) c
  have hprod : ∀ c d : k, (T : e6Data_valid.minGroup k) *
      (e6Data_valid.xm k γ c * e6Data_valid.xm k (TwistedE6.rho γ) d) *
        (T : e6Data_valid.minGroup k)⁻¹ =
      e6Data_valid.xm k γ ((χ : k) * c) * e6Data_valid.xm k (TwistedE6.rho γ) ((χ' : k) * d) :=
    fun c d => by
      rw [← h1, ← h2]; group
  have hmem := tor_conj_mem hθ hT (isRoot_proj hγ) (xPair_mem θ hθ hγ hne 1)
  obtain ⟨d, hdv⟩ := (mem_twistedRootGroup_iff_of_pair θ hγ rfl hne _).1 hmem
  have e : ((T * xPair θ hθ hγ hne 1 * T⁻¹ : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k γ ((χ : k) * 1) *
        e6Data_valid.xm k (TwistedE6.rho γ) ((χ' : k) * ((twistSign γ : k) * θ 1)) :=
    (hprod 1 _)
  rw [e] at hdv
  obtain ⟨hd1, hd2⟩ := xm_mul_xm_rho_inj hγ hne hdv
  refine ⟨χ, fun c => ?_⟩
  rw [hprod]
  congr 2
  rw [hts] at hd2
  simp only [Int.cast_one, one_mul, map_one, mul_one] at hd1 hd2
  rw [map_mul, hd2, ← hd1]

end B

end CFSG.LeanEval.Ore.TwistedE6Core
