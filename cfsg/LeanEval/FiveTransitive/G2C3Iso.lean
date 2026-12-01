module

public import LeanEval.FiveTransitive.G2C3Pr
public import LeanEval.FiveTransitive.Lie2AIsoBound
public import LeanEval.FiveTransitive.LieBXIso

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

namespace HD

variable {K F : Type} [Group K] [Field F] {D : HD K F}

theorem mem_Zz_iff {x : K} : x ∈ D.Zz ↔ ∃ c : F, D.Zc c = x :=
  ⟨fun ⟨c, hc⟩ => ⟨Multiplicative.toAdd c, hc⟩, fun ⟨c, hc⟩ => ⟨Multiplicative.ofAdd c, hc⟩⟩

/-- The skew form on `F × F` attached to a functional `f`. -/
@[expose] def betaF {p : ℕ} (f : F →+ ZMod p) (κ : F) : F × F →+ F × F →+ ZMod p :=
  AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun w => f (κ * (v.2 * w.1 - w.2 * v.1)))
    (fun a b => by
      rw [← map_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring))
    (fun a b => by
      refine AddMonoidHom.ext fun w => ?_
      simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply, ← map_add]
      congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring)

theorem betaF_apply {p : ℕ} (f : F →+ ZMod p) (κ : F) (v w : F × F) :
    betaF f κ v w = f (κ * (v.2 * w.1 - w.2 * v.1)) := rfl

theorem betaF_nd {p : ℕ} (f : F →+ ZMod p) (hf : ∃ c, f c ≠ 0) {κ : F} (hκ : κ ≠ 0) (v : F × F)
    (h : ∀ w, betaF f κ v w = 0) : v = 0 := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨a, b⟩ := v
  have hb : b = 0 := by
    by_contra hb
    have := h (c / (κ * b), 0)
    rw [betaF_apply] at this
    apply hc
    convert this using 2
    simp only
    field_simp
    ring
  have ha : a = 0 := by
    by_contra ha
    have := h (0, -c / (κ * a))
    rw [betaF_apply] at this
    apply hc
    convert this using 2
    simp only
    field_simp
    ring
  rw [ha, hb]; rfl

theorem betaF_refl {p : ℕ} (f : F →+ ZMod p) (κ : F) (v w : F × F)
    (h : betaF f κ v w = 0) : betaF f κ w v = 0 := by
  rw [betaF_apply] at h ⊢
  have : κ * (w.2 * v.1 - v.2 * w.1) = -(κ * (v.2 * w.1 - w.2 * v.1)) := by ring
  rw [this, map_neg, h, neg_zero]

variable [Fintype F] [Finite K]

theorem X0_mem (a : F) : D.X 0 a ∈ D.Ez := ⟨(⟨a, 0, 0⟩, 1), by
  rw [ι_apply]; simp [ιH, ιR, X_zero, Zc_zero]⟩

theorem X3_mem (a : F) : D.X 3 a ∈ D.Ez := ⟨(⟨0, a, 0⟩, 1), by
  rw [ι_apply]; simp [ιH, ιR, X_zero, Zc_zero]⟩

theorem X1_mem (a : F) : D.X 1 a ∈ D.Az := ⟨(1, Multiplicative.ofAdd (a, 0)), by
  show D.projP _ = 1; rfl, by
  rw [ι_apply]; simp [ιH, ιR, X_zero, Zc_zero]⟩

theorem X2_mem (a : F) : D.X 2 a ∈ D.Az := ⟨(1, Multiplicative.ofAdd (0, a)), by
  show D.projP _ = 1; rfl, by
  rw [ι_apply]; simp [ιH, ιR, X_zero, Zc_zero]⟩

theorem hiso (hinj : Function.Injective D.ι) (Z0 : Subgroup K) (hZ0 : Z0 ≤ D.Zz) (hne : Z0 ≠ D.Zz)
    (S : Subgroup K) (hS : S ≤ D.Ez)
    (hc : ∀ s ∈ S, ∀ s' ∈ S, s * s' * s⁻¹ * s'⁻¹ ∈ Z0) :
    Nat.card S ≤ Fintype.card F * Nat.card ↥(S ⊓ D.Az) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists F
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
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
    apply hne
    refine le_antisymm hZ0 ?_
    intro g hg
    obtain ⟨c, rfl⟩ := mem_Zz_iff.1 hg
    have : c ∈ Z0' := by rw [h]; trivial
    exact this
  obtain ⟨f, hf, hfZ⟩ := BX.exists_functional_K (p := p) Z0' hZ0'
  haveI hMV : Module (ZMod p) (F × F) := AddCommGroup.zmodModule (n := p) (G := F × F) (fun x => by
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul])
  let Sb : AddSubgroup (F × F) :=
    { carrier := {v | ∃ s ∈ S, D.prf s = v}
      zero_mem' := ⟨1, S.one_mem, prf_one hinj⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, S.mul_mem ha hb, prf_mul hinj (hS ha) (hS hb)⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, S.inv_mem ha, prf_inv hinj (hS ha)⟩ }
  have hSb : ∀ s ∈ Sb, ∀ s' ∈ Sb, betaF f (-D.ε) s s' = 0 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨pa, rfl⟩ := hS ha
    obtain ⟨pb, rfl⟩ := hS hb
    have h1 := hc _ ha _ hb
    rw [D.ι_comm] at h1
    rw [prf_ι hinj, prf_ι hinj, betaF_apply]
    exact hfZ _ h1
  have hiso := iso_card_bound (betaF f (-D.ε)) (fun v hv => betaF_nd f hf (neg_ne_zero.2 D.hε) v hv)
    (fun v w h => betaF_refl f _ v w h) Sb hSb
  have hV : Nat.card (F × F) = Fintype.card F * Fintype.card F := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card]
  rw [hV] at hiso
  have hSb_le : Nat.card Sb ≤ Fintype.card F := Nat.mul_self_le_mul_self_iff.1 hiso
  let ψ : S →* Multiplicative (F × F) :=
    { toFun := fun s => Multiplicative.ofAdd (D.prf s.1)
      map_one' := by simp [prf_one hinj]
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (D.prf (a.1 * b.1)) = _
        rw [prf_mul hinj (hS a.2) (hS b.2)]; rfl }
  have hψ : ∀ s : S, ψ s = Multiplicative.ofAdd (D.prf s.1) := fun s => rfl
  have hcardA := Subgroup.card_ker_mul_card_range ψ
  have hker : Nat.card ψ.ker = Nat.card ↥(S ⊓ D.Az) := by
    have : ψ.ker = (S ⊓ D.Az).subgroupOf S := by
      ext a
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hψ, ofAdd_eq_one,
        prf_eq_zero_iff hinj (hS a.2)]
      exact ⟨fun h => ⟨a.2, h⟩, fun h => h.2⟩
    rw [this]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  have hrange : Nat.card ψ.range = Nat.card Sb := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Multiplicative.toAdd : Multiplicative (F × F) ≃ _) ?_)
    intro v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨a, ha, h⟩
      exact ⟨⟨a, ha⟩, by rw [hψ]; exact congrArg Multiplicative.ofAdd h⟩
  rw [hker, hrange] at hcardA
  rw [← hcardA, mul_comm]
  exact Nat.mul_le_mul_right _ hSb_le

end HD

end CFSG.Applications.LeanEval.FiveTransitive
