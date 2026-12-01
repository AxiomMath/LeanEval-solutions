module

public import LeanEval.Ore.Lie.ReeF4.Gauss.Core0Struct
public import LeanEval.Ore.Lie.ReeF4.Gauss.H1Defs
public import LeanEval.Ore.Lie.ReeF4.Gauss.SzTorus
public import LeanEval.Ore.Lie.ReeF4.Gauss.RankOneSL2

/-!
# ²F₄ H1, orbit 1 step: radical bookkeeping around `sz_torus_gauss`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeInvolution CFSG.LeanEval.Ore.Ree4
  CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

omit [Finite K] in
theorem nrep_conj_pinnedX (w : WeylGroup ReeTag.F4.tag) (β : Fin ReeTag.F4.tag.rank → ℤ)
    (hβ : IsRoot ReeTag.F4.tag β) (c : K) :
    ((nrep ReeTag.F4.tag K w : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) *
        pinnedX ReeTag.F4.tag K β c *
      ((nrep ReeTag.F4.tag K w : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)⁻¹ =
      pinnedX ReeTag.F4.tag K (w • (⟨β, hβ⟩ : Root ReeTag.F4.tag)).1 c := by
  haveI : CharP K 2 := ‹CharP K ReeTag.F4.prime›
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h := nrep_conj_eltElement_charTwo (K := K) w ⟨β, hβ⟩ c
  have h' := congrArg (fun g : adjointGroup ReeTag.F4.tag K => (g : ModGL ReeTag.F4.tag K)) h
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, (rootOperatorFamily ReeTag.F4.tag).coe_eltElement]
    at h'
  rw [pinnedX_eq_eltUnit_two h2 hβ]
  exact h'.trans (pinnedX_eq_eltUnit_two h2 (w • (⟨β, hβ⟩ : Root ReeTag.F4.tag)).2 c).symm

/-- The unipotent radical of the orbit-1 minimal parabolic. -/
@[expose] def rad1 (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    Subgroup (reeFixed ReeTag.F4 K m) :=
  UplusFixed ReeTag.F4 K m (blockGen 1 : WeylGroup ReeTag.F4.tag)

theorem mem_rad1_iff (g : reeFixed ReeTag.F4 K m) :
    g ∈ rad1 m K ↔ reeFixedEmb K m g ∈
      ReeTag.F4.reeFixedOrbitComplementUnipotent K m ⟨1, by decide⟩ := by
  rw [← map_UplusFixed (K := K) (a := m) ⟨1, by decide⟩]
  exact (Subgroup.mem_map_iff_mem (reeFixedEmb_injective (K := K) (a := m))).symm

theorem rad1_le_unip : rad1 m K ≤ reeUnipPart ReeTag.F4 K m :=
  UplusFixed_le_reeUnipPart _

theorem rad1_conj_unip {u q : reeFixed ReeTag.F4 K m} (hu : u ∈ reeUnipPart ReeTag.F4 K m)
    (hq : q ∈ rad1 m K) : u * q * u⁻¹ ∈ rad1 m K := by
  rw [mem_rad1_iff] at hq ⊢
  have hEu : reeFixedEmb K m u ∈ ReeTag.F4.reeFixedPosUnipotent K m := by
    rw [← map_reeUnipPart]; exact ⟨u, hu, rfl⟩
  have := reeFixedPosUnipotent_le_normalizer (K := K) (a := m) ⟨1, by decide⟩ hEu
  rw [Subgroup.mem_normalizer_iff] at this
  rw [map_mul, map_mul, map_inv]
  exact (this _).1 hq

/-- The orbit-1 Weyl representative `n₁`. -/
@[expose] def n1 (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    reeFixed ReeTag.F4 K m := relNrepHom K m (blockGen 1)

theorem n1_mul_self : n1 m K * n1 m K = 1 := relNrepHom_blockGen_mul_self 1

theorem n1_inv : (n1 m K)⁻¹ = n1 m K := inv_eq_of_mul_eq_one_right n1_mul_self

theorem n1_conj_rad1 {q : reeFixed ReeTag.F4 K m} (hq : q ∈ rad1 m K) :
    n1 m K * q * (n1 m K)⁻¹ ∈ rad1 m K :=
  relNrepHom_blockGen_conj_mem_UplusFixed 1 hq

theorem n1_inv_conj_rad1 {q : reeFixed ReeTag.F4 K m} (hq : q ∈ rad1 m K) :
    (n1 m K)⁻¹ * q * n1 m K ∈ rad1 m K := by
  rw [n1_inv]
  have := n1_conj_rad1 hq
  rwa [n1_inv] at this

theorem torus_conj_rad1 (hK : Nat.card K = 2 ^ (2 * m + 1)) {t q : reeFixed ReeTag.F4 K m}
    (ht : t ∈ reeTorusPart ReeTag.F4 K m) (hq : q ∈ rad1 m K) : t * q * t⁻¹ ∈ rad1 m K := by
  rw [mem_rad1_iff] at hq ⊢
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
  have := reeFixedTorus_le_normalizer_complement (K := K) (a := m) ⟨1, by decide⟩ hEt
  rw [Subgroup.mem_normalizer_iff] at this
  rw [map_mul, map_mul, map_inv]
  exact (this _).1 hq

/-- `Y₁` conjugates `Rad₁` into itself. -/
theorem szY_conj_rad1 {y q : reeFixed ReeTag.F4 K m} (hy : y ∈ szY m K) (hq : q ∈ rad1 m K) :
    y * q * y⁻¹ ∈ rad1 m K := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hxU : x ∈ reeUnipPart ReeTag.F4 K m := UminusFixed_le_reeUnipPart _ hx
  have e : (MulAut.conj (relNrepHom K m (blockGen 1))).toMonoidHom x * q *
      ((MulAut.conj (relNrepHom K m (blockGen 1))).toMonoidHom x)⁻¹ =
      n1 m K * (x * ((n1 m K)⁻¹ * q * n1 m K) * x⁻¹) * (n1 m K)⁻¹ := by
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, n1]
    group
  rw [e]
  exact n1_conj_rad1 (rad1_conj_unip hxU (n1_inv_conj_rad1 hq))

omit [Field K] [Finite K] [CharP K ReeTag.F4.prime] in
theorem fixedOrbit1_smul {α : Fin ReeTag.F4.tag.rank → ℤ}
    (hα : α ∈ ReeTag.F4.fixedOrbitRoots ⟨1, by decide⟩) :
    ReeTag.F4.fixedOrbitElement ⟨1, by decide⟩ • α = -α := by
  rw [fixedOrbitRoots_eq_list] at hα
  have key : ∀ β ∈ ReeTag.F4.fixedOrbitRootList ⟨1, by decide⟩,
      (ReeTag.F4.fixedOrbitWord ⟨1, by decide⟩).foldr (reflect ReeTag.F4.tag) β = -β := by
    decide +kernel
  rw [fixedOrbitElement_smul]
  exact key α hα

section Conj

/-- A group element `g ∈ ModGL` lies in the `eqLocus` of two conjugations iff they agree on it. -/
private theorem rootSpan_conj_eq (S : Set (Fin ReeTag.F4.tag.rank → ℤ))
    (K' : Type) [Field K']
    (f g : MulAut (ModGL ReeTag.F4.tag K'))
    (h : ∀ α ∈ S, ∀ c : K', f (pinnedX ReeTag.F4.tag K' α c) = g (pinnedX ReeTag.F4.tag K' α c)) :
    ∀ y ∈ rootSpan ReeTag.F4.tag K' S, f y = g y := by
  intro y hy
  have : rootSpan ReeTag.F4.tag K' S ≤ f.toMonoidHom.eqLocus g.toMonoidHom := by
    refine iSup₂_le fun α hα => ?_
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨c, rfl⟩
    exact h α hα c
  exact this hy

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem blockX1_mem_rootSpan {x : reeFixed ReeTag.F4 K m}
    (hx : x ∈ blockX (K := K) m 1) :
    reeFixedEmb K m x ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitRoots ⟨1, by decide⟩) := by
  have h1 : reeFixedEmb K m x ∈ ReeTag.F4.reeFixedOrbitUnipotent K m ⟨1, by decide⟩ := by
    rw [← map_UminusFixed (K := K) (a := m) ⟨1, by decide⟩]
    exact ⟨x, hx, rfl⟩
  exact (Subgroup.mem_inf.1 h1).1

omit hK in
theorem n1_val :
    (((n1 m K : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) =
      ((nrep ReeTag.F4.tag K (ReeTag.F4.fixedOrbitElement ⟨1, by decide⟩) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) := by
  have h1 : ((blockGen 1 : ReeTag.F4.relWeylRee) : WeylGroup ReeTag.F4.tag) =
      ReeTag.F4.fixedOrbitElement ⟨1, by decide⟩ := coe_blockGen_eq ⟨1, by decide⟩
  change ((nrep ReeTag.F4.tag K ((blockGen 1 : ReeTag.F4.relWeylRee) : WeylGroup ReeTag.F4.tag) :
    adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) = _
  rw [h1]

omit hK in
theorem w0_val :
    (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
      ModGL ReeTag.F4.tag K) =
      ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) := rfl

omit hK in
theorem conj_agree_rootSpan {y : ModGL ReeTag.F4.tag K}
    (hy : y ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitRoots ⟨1, by decide⟩)) :
    (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K) * y *
      (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K)⁻¹ =
    (((n1 m K : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) *
      y * (((n1 m K : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K)⁻¹ ∧
    (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K)⁻¹ * y *
      (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K) =
    (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K) * y *
      (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K)⁻¹ := by
  have hw0 : ∀ α ∈ ReeTag.F4.fixedOrbitRoots ⟨1, by decide⟩, ∀ c : K,
      (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K) * pinnedX ReeTag.F4.tag K α c *
      (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K)⁻¹ = pinnedX ReeTag.F4.tag K (-α) c := fun α hα c =>
    w0_conj_pinnedX (K := K) α (mem_fixedOrbitRoots_iff.1 hα).1 c
  have hn1 : ∀ α ∈ ReeTag.F4.fixedOrbitRoots ⟨1, by decide⟩, ∀ c : K,
      (((n1 m K : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) *
        pinnedX ReeTag.F4.tag K α c *
      (((n1 m K : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K)⁻¹ = pinnedX ReeTag.F4.tag K (-α) c := by
    intro α hα c
    rw [n1_val]
    have := nrep_conj_pinnedX (K := K) (ReeTag.F4.fixedOrbitElement ⟨1, by decide⟩) α
      (mem_fixedOrbitRoots_iff.1 hα).1 c
    rw [this]
    have e : (ReeTag.F4.fixedOrbitElement ⟨1, by decide⟩ •
        (⟨α, (mem_fixedOrbitRoots_iff.1 hα).1⟩ : Root ReeTag.F4.tag)).1 = -α :=
      (fixedOrbit1_smul hα)
    rw [e]
  have hinv : ∀ α ∈ ReeTag.F4.fixedOrbitRoots ⟨1, by decide⟩, ∀ c : K,
      (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K)⁻¹ * pinnedX ReeTag.F4.tag K α c *
      (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K) = pinnedX ReeTag.F4.tag K (-α) c := by
    intro α hα c
    have hr := (mem_fixedOrbitRoots_iff.1 hα).1
    have := w0_conj_pinnedX (K := K) (-α) (-(⟨α, hr⟩ : Root ReeTag.F4.tag)).2 c
    rw [neg_neg] at this
    rw [← this]
    group
  refine ⟨?_, ?_⟩
  · have := rootSpan_conj_eq (ReeTag.F4.fixedOrbitRoots ⟨1, by decide⟩) K
      (MulAut.conj (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K))
      (MulAut.conj (((n1 m K : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
        ModGL ReeTag.F4.tag K))
      (fun α hα c => by simp only [MulAut.conj_apply]; rw [hw0 α hα c, hn1 α hα c]) y hy
    simpa [MulAut.conj_apply] using this
  · have := rootSpan_conj_eq (ReeTag.F4.fixedOrbitRoots ⟨1, by decide⟩) K
      (MulAut.conj (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)⁻¹)
      (MulAut.conj (((reeLongRep ReeTag.F4 K m : reeFixed ReeTag.F4 K m) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K))
      (fun α hα c => by simp only [MulAut.conj_apply, inv_inv]; rw [hinv α hα c, hw0 α hα c]) y hy
    simpa [MulAut.conj_apply] using this

theorem w0_conj_eq_n1_conj {x : reeFixed ReeTag.F4 K m} (hx : x ∈ blockX (K := K) m 1) :
    reeLongRep ReeTag.F4 K m * x * (reeLongRep ReeTag.F4 K m)⁻¹ = n1 m K * x * (n1 m K)⁻¹ := by
  apply reeFixedEmb_injective (K := K) (a := m)
  simp only [map_mul, map_inv]
  exact (conj_agree_rootSpan (m := m) (blockX1_mem_rootSpan hK hx)).1

theorem w0_inv_conj_eq {x : reeFixed ReeTag.F4 K m} (hx : x ∈ blockX (K := K) m 1) :
    (reeLongRep ReeTag.F4 K m)⁻¹ * x * reeLongRep ReeTag.F4 K m =
      reeLongRep ReeTag.F4 K m * x * (reeLongRep ReeTag.F4 K m)⁻¹ := by
  apply reeFixedEmb_injective (K := K) (a := m)
  simp only [map_mul, map_inv]
  exact (conj_agree_rootSpan (m := m) (blockX1_mem_rootSpan hK hx)).2

/-- `Y₁ = w₀ X₁ w₀⁻¹`. -/
theorem szY_eq : szY m K = (blockX (K := K) m 1).map
    (MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
    exact (w0_conj_eq_n1_conj hK hx)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
    exact (w0_conj_eq_n1_conj hK hx).symm

/-- `NegRad₁ = w₀ Rad₁ w₀⁻¹`. -/
@[expose] def negRad1 (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    Subgroup (reeFixed ReeTag.F4 K m) :=
  (rad1 m K).map (MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom

omit hK in
theorem negRad1_le_V : negRad1 m K ≤ reeF4V m K := Subgroup.map_mono rad1_le_unip

theorem szY_le_V : szY m K ≤ reeF4V m K := by
  rw [szY_eq hK]
  exact Subgroup.map_mono (UminusFixed_le_reeUnipPart _)

/-- `L₁ = X₁ ⊔ Y₁`. -/
theorem L1_le_normalizer_rad1 :
    blockX (K := K) m 1 ⊔ szY m K ≤ Subgroup.normalizer (rad1 m K : Set (reeFixed ReeTag.F4 K m)) := by
  refine sup_le (fun g hg => ?_) (fun g hg => ?_)
  · exact mem_normalizer_of_conj_le _ _ (fun s hs => rad1_conj_unip (UminusFixed_le_reeUnipPart _ hg) hs)
  · exact mem_normalizer_of_conj_le _ _ (fun s hs => szY_conj_rad1 hg hs)

theorem L1_le_normalizer_negRad1 :
    blockX (K := K) m 1 ⊔ szY m K ≤
      Subgroup.normalizer (negRad1 m K : Set (reeFixed ReeTag.F4 K m)) := by
  have key : ∀ g : reeFixed ReeTag.F4 K m,
      (∀ r ∈ rad1 m K, (reeLongRep ReeTag.F4 K m)⁻¹ * g * reeLongRep ReeTag.F4 K m * r *
        ((reeLongRep ReeTag.F4 K m)⁻¹ * g * reeLongRep ReeTag.F4 K m)⁻¹ ∈ rad1 m K) →
      g ∈ Subgroup.normalizer (negRad1 m K : Set (reeFixed ReeTag.F4 K m)) := by
    intro g hg
    refine mem_normalizer_of_conj_le _ _ ?_
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨_, hg r hr, ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
    group
  refine sup_le (fun g hg => ?_) (fun g hg => ?_)
  · refine key g (fun r hr => ?_)
    rw [w0_inv_conj_eq hK hg]
    refine szY_conj_rad1 ?_ hr
    rw [szY_eq hK]
    exact ⟨g, hg, rfl⟩
  · refine key g (fun r hr => ?_)
    rw [szY_eq hK] at hg
    obtain ⟨x, hx, rfl⟩ := hg
    have e : (reeLongRep ReeTag.F4 K m)⁻¹ *
        ((MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom x) * reeLongRep ReeTag.F4 K m = x := by
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]; group
    rw [e]
    exact rad1_conj_unip (UminusFixed_le_reeUnipPart _ hx) hr

theorem torus_le_normalizer_negRad1 {T : reeFixed ReeTag.F4 K m}
    (hT : T ∈ reeTorusPart ReeTag.F4 K m) :
    T ∈ Subgroup.normalizer (negRad1 m K : Set (reeFixed ReeTag.F4 K m)) := by
  refine mem_normalizer_of_conj_le _ _ ?_
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨_, torus_conj_rad1 hK (w0_inv_conj_torusPart hK hT) hr, ?_⟩
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
  group

theorem decomp_V1 {v : reeFixed ReeTag.F4 K m} (hv : v ∈ reeF4V m K) :
    ∃ y ∈ szY m K, ∃ n ∈ negRad1 m K, v = y * n := by
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨q, hq, x, hx, rfl⟩ :=
    exists_mem_UplusFixed_blockGen_mem_UminusFixed (K := K) (a := m) 1 hu
  set W := reeLongRep ReeTag.F4 K m with hW
  have hy : W * x * W⁻¹ ∈ szY m K := by
    rw [szY_eq hK]; exact ⟨x, hx, rfl⟩
  refine ⟨W * x * W⁻¹, hy, W * (x⁻¹ * q * x) * W⁻¹, ⟨_, ?_, rfl⟩, ?_⟩
  · have := rad1_conj_unip (u := x⁻¹) (inv_mem (UminusFixed_le_reeUnipPart _ hx)) hq
    simpa [mul_assoc] using this
  · simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, map_mul]
    group

theorem ree4_h1_step1_proof (hm : 2 ≤ m)
    {V T U : reeFixed ReeTag.F4 K m} (hV : V ∈ reeF4V m K)
    (hT : T ∈ reeTor1 hK) (hU : U ∈ reeUnipPart ReeTag.F4 K m) :
    ∃ kk V' U' : reeFixed ReeTag.F4 K m, V' ∈ reeF4V m K ∧ U' ∈ reeUnipPart ReeTag.F4 K m ∧
      kk * (V * T * U) * kk⁻¹ = V' * U' := by
  obtain ⟨y, hy, n', hn', rfl⟩ := decomp_V1 hK hV
  obtain ⟨q, hq, x, hx, rfl⟩ :=
    exists_mem_UplusFixed_blockGen_mem_UminusFixed (K := K) (a := m) 1 hU
  have hTt : T ∈ reeTorusPart ReeTag.F4 K m :=
    reeTorusSub_le_reeTorusPart hK fi_one_mem_longSet hT
  have hNeg := L1_le_normalizer_negRad1 hK
  have hRad := L1_le_normalizer_rad1 hK
  have hxL : x ∈ blockX (K := K) m 1 ⊔ szY m K := Subgroup.mem_sup_left hx
  have hn3 : x⁻¹ * (T⁻¹ * n' * T) * x ∈ negRad1 m K := by
    have h1 := (Subgroup.mem_normalizer_iff.1 (inv_mem (torus_le_normalizer_negRad1 hK hTt)) n').1 hn'
    simp only [inv_inv] at h1
    have h2 := (Subgroup.mem_normalizer_iff.1 (inv_mem (hNeg hxL)) _).1 h1
    simpa using h2
  have hq3 : x⁻¹ * q * x ∈ rad1 m K := by
    have h2 := (Subgroup.mem_normalizer_iff.1 (inv_mem (hRad hxL)) q).1 hq
    simpa using h2
  obtain ⟨g, hg, y'', hy'', x'', hx'', hgyTx⟩ := sz_torus_gauss_core (m := m) (by omega) hK hx hy hT
  have hn4 : g * (x⁻¹ * (T⁻¹ * n' * T) * x) * g⁻¹ ∈ negRad1 m K :=
    (Subgroup.mem_normalizer_iff.1 (hNeg hg) _).1 hn3
  have hq4 : g * (x⁻¹ * q * x) * g⁻¹ ∈ rad1 m K :=
    (Subgroup.mem_normalizer_iff.1 (hRad hg) _).1 hq3
  have hx''L : x'' ∈ blockX (K := K) m 1 ⊔ szY m K := Subgroup.mem_sup_left hx''
  have hn5 : x'' * (g * (x⁻¹ * (T⁻¹ * n' * T) * x) * g⁻¹) * x''⁻¹ ∈ negRad1 m K :=
    (Subgroup.mem_normalizer_iff.1 (hNeg hx''L) _).1 hn4
  refine ⟨g, y'' * (x'' * (g * (x⁻¹ * (T⁻¹ * n' * T) * x) * g⁻¹) * x''⁻¹),
    x'' * (g * (x⁻¹ * q * x) * g⁻¹), mul_mem (szY_le_V hK hy'') (negRad1_le_V hn5),
    mul_mem (UminusFixed_le_reeUnipPart _ hx'') (rad1_le_unip hq4), ?_⟩
  have e1 : y * n' * T * (q * x) =
      (y * T * x) * (x⁻¹ * (T⁻¹ * n' * T) * x) * (x⁻¹ * q * x) := by group
  calc g * (y * n' * T * (q * x)) * g⁻¹
      = (g * (y * T * x) * g⁻¹) * (g * (x⁻¹ * (T⁻¹ * n' * T) * x) * g⁻¹) *
          (g * (x⁻¹ * q * x) * g⁻¹) := by rw [e1]; group
    _ = _ := by rw [hgyTx]; group

end Conj

end CFSG.LeanEval.Ore
