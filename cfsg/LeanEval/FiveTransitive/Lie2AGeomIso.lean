module

public import LeanEval.FiveTransitive.Lie2AGeomForm

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {K : Type*} [Field K] {σ : K ≃+* K} {n : ℕ} {e : Fin n → K}

/-- Nondegeneracy of the pairing on a complement `q` of `Ke` in `e^⊥`, with values detected
by a functional `f` that is nonzero on trace-zero elements. -/
theorem kap_nondeg (hσ : IsUnitaryInvolution σ) (he : herm σ e e = 0) {v0 : Fin n → K}
    (hv0 : herm σ e v0 = 1) (q : Submodule K (perp σ e)) (hq : IsCompl q (lineP σ e))
    {p : ℕ} (f : K →+ ZMod p) (hf : ∃ c, c + σ c = 0 ∧ f c ≠ 0) (u : q)
    (hu : ∀ u' : q, f (kap σ ((u : perp σ e) : Fin n → K) ((u' : perp σ e) : Fin n → K)) = 0) :
    u = 0 := by
  obtain ⟨c, hc, hfc⟩ := hf
  have hperp : ∀ u' : q, herm σ ((u : perp σ e) : Fin n → K) ((u' : perp σ e) : Fin n → K) = 0 := by
    intro u'
    by_contra ht
    obtain ⟨r, hr⟩ := hσ.exists_sub_eq hc
    have h1 := hu ((r / herm σ ((u : perp σ e) : Fin n → K) ((u' : perp σ e) : Fin n → K)) • u')
    have h2 : kap σ ((u : perp σ e) : Fin n → K)
        ((((r / herm σ ((u : perp σ e) : Fin n → K) ((u' : perp σ e) : Fin n → K)) • u' : q) :
          perp σ e) : Fin n → K) = c := by
      simp only [kap, Submodule.coe_smul, herm_smul_right, herm_smul_left]
      rw [herm_conj σ hσ.invol ((u : perp σ e) : Fin n → K) ((u' : perp σ e) : Fin n → K)]
      have hst : (r / herm σ ((u : perp σ e) : Fin n → K) ((u' : perp σ e) : Fin n → K)) *
          herm σ ((u : perp σ e) : Fin n → K) ((u' : perp σ e) : Fin n → K) = r :=
        div_mul_cancel₀ r ht
      rw [← map_mul σ, hst]
      exact hr
    rw [h2] at h1
    exact hfc h1
  have hall : ∀ v ∈ perp σ e, herm σ ((u : perp σ e) : Fin n → K) v = 0 := by
    intro v hv
    have hx : (⟨v, hv⟩ : perp σ e) ∈ q ⊔ lineP σ e := by rw [hq.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    have hv' : v = (a : Fin n → K) + (b : Fin n → K) := by
      have := congrArg Subtype.val hab
      simpa using this.symm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (show (b : Fin n → K) ∈
      Submodule.span K {e} from hb)
    have hue : herm σ ((u : perp σ e) : Fin n → K) e = 0 :=
      herm_eq_zero_comm σ hσ.invol (mem_perp.mp (u : perp σ e).2)
    rw [hv', herm_add_right, ← hr, herm_smul_right, hue, mul_zero, add_zero]
    exact hperp ⟨a, ha⟩
  obtain ⟨a, ha⟩ := exists_eq_smul_of_perp hσ.invol hv0 hall
  have hl : (u : perp σ e) ∈ lineP σ e :=
    Submodule.mem_span_singleton.mpr ⟨a, ha.symm⟩
  have h0 : (u : perp σ e) ∈ q ⊓ lineP σ e := ⟨u.2, hl⟩
  rw [hq.inf_eq_bot] at h0
  exact Subtype.ext h0

/-- `x ∈ e^⊥` is its `Y`-component plus a multiple of `e`. -/
theorem proj_decomp (q : Submodule K (perp σ e)) (hq : IsCompl q (lineP σ e)) (x : perp σ e) :
    ∃ a : K, (x : Fin n → K) =
      (((q.projectionOnto (lineP σ e) hq x : q) : perp σ e) : Fin n → K) + a • e := by
  have h1 : q.projectionOnto (lineP σ e) hq ((q.projectionOnto (lineP σ e) hq x : q) : perp σ e) =
      q.projectionOnto (lineP σ e) hq x := Submodule.linearProjOfIsCompl_apply_left hq _
  have h2 : x - ((q.projectionOnto (lineP σ e) hq x : q) : perp σ e) ∈ lineP σ e := by
    have h3 : x - ((q.projectionOnto (lineP σ e) hq x : q) : perp σ e) ∈
        LinearMap.ker (q.projectionOnto (lineP σ e) hq) := by
      rw [LinearMap.mem_ker, map_sub, h1, sub_self]
    rwa [Submodule.linearProjOfIsCompl_ker hq] at h3
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (show ((x - ((q.projectionOnto (lineP σ e) hq x
    : q) : perp σ e) : perp σ e) : Fin n → K) ∈ Submodule.span K {e} from h2)
  refine ⟨a, ?_⟩
  have : (x : Fin n → K) - (((q.projectionOnto (lineP σ e) hq x : q) : perp σ e) : Fin n → K) =
      a • e := by simpa using ha.symm
  rw [← this]; abel

/-- **(hiso)**: an `A ≤ E` with commutators in a proper subgroup `Z0` of the root group has
`|A| ≤ Q^(n-2) · |A ∩ Z|`. -/
theorem hiso_geom {p : ℕ} [Fact p.Prime] [CharP K p] [Finite K] (hσ : IsUnitaryInvolution σ)
    (he : herm σ e e = 0) (he0 : e ≠ 0) {Z0 A : Subgroup (SUid σ n)} (hZ0 : Z0 ≤ Zg σ e he)
    (hne : Z0 ≠ Zg σ e he) (hA : A ≤ Eg σ e)
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) :
    Nat.card A ≤ fixCard σ ^ (n - 2) * Nat.card ↥(A ⊓ Zg σ e he) := by
  classical
  obtain ⟨v0, -, hv0⟩ := exists_partner hσ he0 he
  obtain ⟨q, hq, hqd⟩ := exists_isCompl_lineP he he0 ⟨v0, hv0⟩
  obtain ⟨f, hf, hfZ0⟩ := exists_functional hσ.invol he hZ0 hne
  haveI hMq : Module (ZMod p) q := AddCommGroup.zmodModule (n := p) (G := q) (fun x => by
    rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul])
  let inner : q → (q →+ ZMod p) := fun u => AddMonoidHom.mk'
      (fun u' : q => f (kap σ ((u : perp σ e) : Fin n → K) ((u' : perp σ e) : Fin n → K)))
      (fun a b : q => by simp only [Submodule.coe_add, kap_add_right, map_add])
  have hinner : ∀ u u' : q, inner u u' =
      f (kap σ ((u : perp σ e) : Fin n → K) ((u' : perp σ e) : Fin n → K)) := fun u u' => rfl
  let β : q →+ q →+ ZMod p :=
    { toFun := inner
      map_zero' := by
        ext c
        simp [hinner, kap]
      map_add' := fun a b => by
        ext c
        simp only [hinner, AddMonoidHom.add_apply, Submodule.coe_add, kap_add_left, map_add] }
  have hβ : ∀ u u' : q, β u u' =
      f (kap σ ((u : perp σ e) : Fin n → K) ((u' : perp σ e) : Fin n → K)) := fun u u' => rfl
  have hnd : ∀ u : q, (∀ w, β u w = 0) → u = 0 := fun u hu =>
    kap_nondeg hσ he hv0 q hq f hf u (fun u' => by rw [← hβ]; exact hu u')
  have hrefl : ∀ u w : q, β u w = 0 → β w u = 0 := by
    intro u w h
    rw [hβ] at h ⊢
    rw [kap_neg hσ.invol, map_neg, h]
    exact neg_zero
  -- the image subgroup of `A` in `q`
  let θ := thetaHom hσ.invol he v0 q hq
  let φ : A →* Multiplicative q := θ.comp (Subgroup.inclusion hA)
  let R : Subgroup (Multiplicative q) := φ.range
  let Kr : Subgroup A := φ.ker
  let S : AddSubgroup q :=
    { carrier := {u : q | Multiplicative.ofAdd u ∈ R}
      zero_mem' := by
        show Multiplicative.ofAdd (0 : q) ∈ R
        exact R.one_mem
      add_mem' := fun {a b} ha hb => by
        show Multiplicative.ofAdd (a + b) ∈ R
        exact R.mul_mem ha hb
      neg_mem' := fun {a} ha => by
        show Multiplicative.ofAdd (-a) ∈ R
        exact R.inv_mem ha }
  have hiso : ∀ s ∈ S, ∀ s' ∈ S, β s s' = 0 := by
    intro s hs s' hs'
    have hs1 : Multiplicative.ofAdd s ∈ φ.range := hs
    have hs2 : Multiplicative.ofAdd s' ∈ φ.range := hs'
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp hs1
    obtain ⟨h, hh⟩ := MonoidHom.mem_range.mp hs2
    have hgE : g.1 ∈ Eg σ e := hA g.2
    have hhE : h.1 ∈ Eg σ e := hA h.2
    have hsg : s = q.projectionOnto (lineP σ e) hq (ygP hσ.invol v0 ⟨g.1, hgE⟩) := by
      have := congrArg Multiplicative.toAdd hg
      exact this.symm
    have hsh : s' = q.projectionOnto (lineP σ e) hq (ygP hσ.invol v0 ⟨h.1, hhE⟩) := by
      have := congrArg Multiplicative.toAdd hh
      exact this.symm
    obtain ⟨a, ha⟩ := proj_decomp q hq (ygP hσ.invol v0 ⟨g.1, hgE⟩)
    obtain ⟨b, hb⟩ := proj_decomp q hq (ygP hσ.invol v0 ⟨h.1, hhE⟩)
    have hkap : kap σ ((s : perp σ e) : Fin n → K) ((s' : perp σ e) : Fin n → K) =
        kap σ (g.1.1 • v0 - v0) (h.1.1 • v0 - v0) := by
      have h1 : (ygP hσ.invol v0 ⟨g.1, hgE⟩ : Fin n → K) = g.1.1 • v0 - v0 := rfl
      have h2 : (ygP hσ.invol v0 ⟨h.1, hhE⟩ : Fin n → K) = h.1.1 • v0 - v0 := rfl
      rw [← h1, ← h2, ha, hb, hsg, hsh]
      exact (kap_shift hσ.invol he (mem_perp.mp (_ : perp σ e).2) (mem_perp.mp (_ : perp σ e).2)
        a b).symm
    rw [hβ, hkap]
    apply hfZ0
    have hz := comm_eq_tv hσ he hv0 hgE hhE
    exact ⟨kap_trace hσ.invol _ _, _, hcomm g.1 g.2 h.1 h.2, hz⟩
  have hbound : Nat.card S * Nat.card S ≤ Nat.card q := iso_card_bound β hnd hrefl S hiso
  have hq' : Nat.card q = (fixCard σ ^ (n - 2)) * (fixCard σ ^ (n - 2)) := by
    rw [Module.natCard_eq_pow_finrank (K := K), card_eq_fixCard_sq hσ,
      show Module.finrank K q = n - 2 by omega, ← mul_pow, ← pow_two]
  have hS : Nat.card S ≤ fixCard σ ^ (n - 2) := by
    rw [hq'] at hbound
    exact Nat.mul_self_le_mul_self_iff.mp hbound
  have hrange : Nat.card S = Nat.card R :=
    Nat.card_congr (Equiv.subtypeEquiv Multiplicative.ofAdd (fun _ => Iff.rfl))
  have hker : Nat.card Kr ≤ Nat.card ↥(A ⊓ Zg σ e he) := by
    refine Nat.card_le_card_of_injective
      (fun g : Kr => (⟨g.1.1, g.1.2, ?_⟩ : ↥(A ⊓ Zg σ e he))) ?_
    · have h1 : φ g.1 = 1 := g.2
      exact (thetaHom_eq_one_iff hσ he he0 hv0 q hq ⟨g.1.1, hA g.1.2⟩).mp h1
    · intro g g' h
      have := congrArg (fun x : ↥(A ⊓ Zg σ e he) => (x : SUid σ n)) h
      exact Subtype.ext (Subtype.ext this)
  have hcard : Nat.card A = Nat.card R * Nat.card Kr := by
    have h := Subgroup.card_mul_index (G := A) φ.ker
    have h2 := Subgroup.index_ker (G := A) (G' := Multiplicative q) φ
    rw [h2] at h
    exact (h.symm.trans (mul_comm _ _))
  rw [hcard]
  calc Nat.card R * Nat.card Kr ≤ fixCard σ ^ (n - 2) * Nat.card ↥(A ⊓ Zg σ e he) :=
        Nat.mul_le_mul (hrange ▸ hS) hker

end CFSG.Applications.LeanEval.FiveTransitive
