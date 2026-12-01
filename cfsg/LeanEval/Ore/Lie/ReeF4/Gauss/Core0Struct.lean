module

public import LeanEval.Ore.Lie.ReeF4.Gauss.Core0

/-!
# ²F₄, orbit 0: the radical `Rad₀ = UplusFixed (blockGen 0)` and its normalisers
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeInvolution CFSG.LeanEval.Ore.Ree4
  CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- The unipotent radical of the orbit-0 minimal parabolic. -/
@[expose] def rad0 (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    Subgroup (reeFixed ReeTag.F4 K m) :=
  UplusFixed ReeTag.F4 K m (blockGen 0 : WeylGroup ReeTag.F4.tag)

theorem mem_rad0_iff (g : reeFixed ReeTag.F4 K m) :
    g ∈ rad0 m K ↔ reeFixedEmb K m g ∈
      ReeTag.F4.reeFixedOrbitComplementUnipotent K m ⟨0, by decide⟩ := by
  rw [← map_UplusFixed (K := K) (a := m) ⟨0, by decide⟩]
  exact (Subgroup.mem_map_iff_mem (reeFixedEmb_injective (K := K) (a := m))).symm

theorem rad0_le_unip : rad0 m K ≤ reeUnipPart ReeTag.F4 K m :=
  UplusFixed_le_reeUnipPart _

theorem rad0_conj_unip {u q : reeFixed ReeTag.F4 K m} (hu : u ∈ reeUnipPart ReeTag.F4 K m)
    (hq : q ∈ rad0 m K) : u * q * u⁻¹ ∈ rad0 m K := by
  rw [mem_rad0_iff] at hq ⊢
  have hEu : reeFixedEmb K m u ∈ ReeTag.F4.reeFixedPosUnipotent K m := by
    rw [← map_reeUnipPart]; exact ⟨u, hu, rfl⟩
  have := reeFixedPosUnipotent_le_normalizer (K := K) (a := m) ⟨0, by decide⟩ hEu
  rw [Subgroup.mem_normalizer_iff] at this
  rw [map_mul, map_mul, map_inv]
  exact (this _).1 hq

/-- The orbit-0 Weyl representative `n₀`. -/
@[expose] def n0 (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    reeFixed ReeTag.F4 K m := relNrepHom K m (blockGen 0)

theorem n0_mul_self : n0 m K * n0 m K = 1 := relNrepHom_blockGen_mul_self 0

theorem n0_inv : (n0 m K)⁻¹ = n0 m K := inv_eq_of_mul_eq_one_right n0_mul_self

theorem n0_conj_rad0 {q : reeFixed ReeTag.F4 K m} (hq : q ∈ rad0 m K) :
    n0 m K * q * (n0 m K)⁻¹ ∈ rad0 m K :=
  relNrepHom_blockGen_conj_mem_UplusFixed 0 hq

theorem n0_inv_conj_rad0 {q : reeFixed ReeTag.F4 K m} (hq : q ∈ rad0 m K) :
    (n0 m K)⁻¹ * q * n0 m K ∈ rad0 m K := by
  rw [n0_inv]
  have := n0_conj_rad0 hq
  rwa [n0_inv] at this

theorem torus_conj_rad0 (hK : Nat.card K = 2 ^ (2 * m + 1)) {t q : reeFixed ReeTag.F4 K m}
    (ht : t ∈ reeTorusPart ReeTag.F4 K m) (hq : q ∈ rad0 m K) : t * q * t⁻¹ ∈ rad0 m K := by
  rw [mem_rad0_iff] at hq ⊢
  have hEt : reeFixedEmb K m t ∈ ReeTag.F4.reeFixedTorus K m := by
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · obtain ⟨u, v, huv⟩ := exists_eq_reeTorus_mul hK ht t.2
      change ((t : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) ∈ _
      have huv' : (t : adjointGroup ReeTag.F4.tag K) = _ := huv
      rw [huv']
      simp only [Subgroup.coe_mul, ReeTag.reeTorus]
      refine mul_mem (mul_mem ?_ ?_) (mul_mem ?_ ?_) <;> exact torusElt_mem_torusGroup _ _
    · rw [← map_reeFixed_eq_reeGamma (K := K) (a := m)]
      exact ⟨t, t.2, rfl⟩
  have := reeFixedTorus_le_normalizer_complement (K := K) (a := m) ⟨0, by decide⟩ hEt
  rw [Subgroup.mem_normalizer_iff] at this
  rw [map_mul, map_mul, map_inv]
  exact (this _).1 hq

theorem n0_val :
    (((n0 m K : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)
      = largeReeA1Hom K m WSL := by
  rw [largeReeA1Hom_WSL]
  have h1 : ((blockGen 0 : ReeTag.F4.relWeylRee) : WeylGroup ReeTag.F4.tag) =
      ReeTag.F4.fixedOrbitElement ⟨0, by decide⟩ := coe_blockGen_eq ⟨0, by decide⟩
  change (canonicalRep (coxeterSystem ReeTag.F4.tag) K
    ((blockGen 0 : ReeTag.F4.relWeylRee) : WeylGroup ReeTag.F4.tag) : ModGL ReeTag.F4.tag K) = _
  rw [h1]
  exact canonicalRep_F4_fixedOrbitElement_zero

theorem sigma_neg (a : K) : largeReeSigma m (-a) = -largeReeSigma m a := by
  simp only [← sigmaHom_apply, map_neg]

theorem y0_eq_conj (hK : Nat.card K = 2 ^ (2 * m + 1)) (c : K) :
    y0 hK c = n0 m K * x0 hK (-c) * (n0 m K)⁻¹ := by
  apply reeFixedEmb_injective (K := K) (a := m)
  change (((y0 hK c : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) =
    (((n0 m K * x0 hK (-c) * (n0 m K)⁻¹ : reeFixed ReeTag.F4 K m) :
      adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, y0, reeF4Y_val hK, x0_val hK, n0_val, sigma_neg]
  rw [← map_inv, ← map_mul, ← map_mul, ← vSL_eq]

theorem x0_mem_unip (hK : Nat.card K = 2 ^ (2 * m + 1)) (a : K) :
    x0 hK a ∈ reeUnipPart ReeTag.F4 K m := ucElt_mem_unip hK _

theorem x0_conj_rad0 (hK : Nat.card K = 2 ^ (2 * m + 1)) (a : K) {q : reeFixed ReeTag.F4 K m}
    (hq : q ∈ rad0 m K) : x0 hK a * q * (x0 hK a)⁻¹ ∈ rad0 m K :=
  rad0_conj_unip (x0_mem_unip hK a) hq

theorem y0_conj_rad0 (hK : Nat.card K = 2 ^ (2 * m + 1)) (c : K) {q : reeFixed ReeTag.F4 K m}
    (hq : q ∈ rad0 m K) : y0 hK c * q * (y0 hK c)⁻¹ ∈ rad0 m K := by
  have e : y0 hK c * q * (y0 hK c)⁻¹ =
      n0 m K * (x0 hK (-c) * ((n0 m K)⁻¹ * q * n0 m K) * (x0 hK (-c))⁻¹) * (n0 m K)⁻¹ := by
    rw [y0_eq_conj hK c]; group
  rw [e]
  exact n0_conj_rad0 (x0_conj_rad0 hK _ (n0_inv_conj_rad0 hq))

/-- Finite groups: if conjugation by `g` maps `S` into `S`, then `g` normalises `S`. -/
theorem mem_normalizer_of_conj_le {G : Type*} [Group G] [Finite G] (S : Subgroup G) (g : G)
    (h : ∀ s ∈ S, g * s * g⁻¹ ∈ S) : g ∈ Subgroup.normalizer (S : Set G) := by
  have hle : S.map (MulAut.conj g).toMonoidHom ≤ S := by
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  have heq : S.map (MulAut.conj g).toMonoidHom = S :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [Subgroup.card_map_of_injective (MulAut.conj g).injective])
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨h x, fun hx => ?_⟩
  rw [← heq] at hx
  obtain ⟨s, hs, hsx⟩ := hx
  have : s = x := by
    have := (MulAut.conj g).injective hsx
    exact this
  exact this ▸ hs

/-- Finite groups: if conjugation by `g` maps `S` into `S`, so does conjugation by `g⁻¹`. -/
theorem inv_conj_mem_of_conj_le {G : Type*} [Group G] [Finite G] (S : Subgroup G) (g : G)
    (h : ∀ s ∈ S, g * s * g⁻¹ ∈ S) : ∀ s ∈ S, g⁻¹ * s * g ∈ S := by
  intro s hs
  have hn := (mem_normalizer_of_conj_le S g h)
  have := (Subgroup.mem_normalizer_iff.1 (inv_mem hn) s).1 hs
  simpa using this

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem w0_conj_torusPart {t : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m) :
    reeLongRep ReeTag.F4 K m * t * (reeLongRep ReeTag.F4 K m)⁻¹ ∈ reeTorusPart ReeTag.F4 K m :=
  nrep_conj_mem_H (K := K) (t := ReeTag.F4) _ ht

theorem w0_inv_conj_torusPart {t : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m) :
    (reeLongRep ReeTag.F4 K m)⁻¹ * t * reeLongRep ReeTag.F4 K m ∈ reeTorusPart ReeTag.F4 K m :=
  inv_conj_mem_of_conj_le (reeTorusPart ReeTag.F4 K m) _ (fun s hs => w0_conj_torusPart hK hs) t ht

theorem w0_inv_conj_xUnit (i : Fin ReeTag.F4.tag.rank) (d : K) :
    ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)⁻¹ * xUnit ReeTag.F4.tag K i d *
      ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) = yUnit ReeTag.F4.tag K i d := by
  have h := w0_conj_pinnedX (K := K) (-(Pi.single i 1 : Fin ReeTag.F4.tag.rank → ℤ))
    (isRoot_neg_single _ i) d
  rw [pinnedX_neg_single, neg_neg, pinnedX_single] at h
  rw [← h]
  group

theorem w0_inv_conj_x0 (a : K) :
    (reeLongRep ReeTag.F4 K m)⁻¹ * x0 hK a * reeLongRep ReeTag.F4 K m = y0 hK a := by
  apply reeFixedEmb_injective (K := K) (a := m)
  change ((((reeLongRep ReeTag.F4 K m)⁻¹ * x0 hK a * reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) :
    adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) =
    (((y0 hK a : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)
  have hsyl : sylowVec m K (Pi.single 0 a) = xUnit ReeTag.F4.tag K largeReeI4 a *
      xUnit ReeTag.F4.tag K largeReeI1 (largeReeSigma m a) := by
    rw [sylowVec_single_zero, sylowA, sylowX, sylowX, orbitCertRoot_24, orbitCertRoot_33,
      pinnedX_single, pinnedX_single]
  have hy : (((y0 hK a : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) =
      yUnit ReeTag.F4.tag K largeReeI4 a * yUnit ReeTag.F4.tag K largeReeI1 (largeReeSigma m a) := by
    rw [y0, reeF4Y_val hK, largeReeA1Hom_vSL, sigma_pow hK]
    exact (largeRee_commute_yy _ _).eq
  refine Eq.trans ?_ hy.symm
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, x0, ucElt_val hK, hsyl]
  have hmul : ∀ (w a b : ModGL ReeTag.F4.tag K), w⁻¹ * (a * b) * w = (w⁻¹ * a * w) * (w⁻¹ * b * w) := by
    intro w a b; group
  rw [hmul, w0_inv_conj_xUnit hK, w0_inv_conj_xUnit hK]

end CFSG.LeanEval.Ore
