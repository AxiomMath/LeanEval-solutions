module

public import Mathlib

/-!
# `p`-local engine: the ascending `L`-fixed series

For a group `G` acting linearly on `V` (`R : G →* Module.End K V`) and a subgroup `L`, the series
`V₀ = 0`, `V_{k+1} = {v | ∀ l ∈ L, l v - v ∈ V_k}`.  Canonical: any additive `ψ` permuting `L`
under conjugation preserves each `V_k`.  If `L` is a `p`-group (`p = char K`) the series reaches
`V`; if `G` is simple non-abelian, `R` is injective and `L ≠ 1`, some `V_k` is not `G`-invariant.
-/

@[expose] public section

namespace NikolovSegal.MS.LieC

variable {G : Type*} [Group G] {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The ascending `L`-fixed series. -/
def fixSeries (R : G →* Module.End K V) (L : Subgroup G) : ℕ → Submodule K V
  | 0 => ⊥
  | k + 1 =>
    { carrier := {v | ∀ l ∈ L, R l v - v ∈ fixSeries R L k}
      add_mem' := fun {a b} ha hb l hl => by
        have := add_mem (ha l hl) (hb l hl)
        simpa [map_add, add_sub_add_comm] using this
      zero_mem' := fun l _ => by simp
      smul_mem' := fun c v hv l hl => by
        have := Submodule.smul_mem _ c (hv l hl)
        simpa [map_smul, smul_sub] using this }

variable (R : G →* Module.End K V) (L : Subgroup G)

theorem mem_fixSeries_succ {k : ℕ} {v : V} :
    v ∈ fixSeries R L (k + 1) ↔ ∀ l ∈ L, R l v - v ∈ fixSeries R L k := Iff.rfl

theorem fixSeries_mono : Monotone (fixSeries R L) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => simp [fixSeries]
  | succ k ih =>
    intro v hv l hl
    exact ih (hv l hl)

/-- Additive maps conjugating `L` into itself preserve the fixed series. -/
theorem fixSeries_stable (ψ : V →+ V)
    (hψ : ∀ l ∈ L, ∃ l' ∈ L, ∀ v, R l (ψ v) = ψ (R l' v)) (k : ℕ) :
    ∀ v ∈ fixSeries R L k, ψ v ∈ fixSeries R L k := by
  induction k with
  | zero =>
    intro v hv
    have : v = 0 := by simpa [fixSeries] using hv
    simp [this]
  | succ k ih =>
    intro v hv l hl
    obtain ⟨l', hl', h⟩ := hψ l hl
    have := ih _ (hv l' hl')
    rw [h, ← map_sub]
    simpa using this

/-- Elements of `L` itself preserve the fixed series. -/
theorem fixSeries_stable_self {l : G} (hl : l ∈ L) (k : ℕ) {v : V} (hv : v ∈ fixSeries R L k) :
    R l v ∈ fixSeries R L k := by
  refine fixSeries_stable R L (R l).toAddMonoidHom ?_ k v hv
  intro l₁ hl₁
  refine ⟨l⁻¹ * l₁ * l, L.mul_mem (L.mul_mem (L.inv_mem hl) hl₁) hl, fun v => ?_⟩
  have e : l * (l⁻¹ * l₁ * l) = l₁ * l := by group
  simp [← Module.End.mul_apply, ← map_mul, e]

/-- A `p`-group acting on a nonzero finite `K`-space, `p ∣ |K|`, acting on the quotient by an
invariant proper subspace, fixes a nonzero vector. -/
theorem exists_mem_fixed_mod {p : ℕ} [Fact p.Prime] [Finite V] (hK : p ∣ Nat.card K)
    {H : Type*} [Group H] (hH : IsPGroup p H) (ρ : H →* Module.End K V) (U : Submodule K V)
    (hU : ∀ h v, v ∈ U → ρ h v ∈ U) (hne : U ≠ ⊤) :
    ∃ v ∉ U, ∀ h, ρ h v - v ∈ U := by
  classical
  let φ : H →* Module.End K (V ⧸ U) :=
    { toFun := fun h => U.mapQ U (ρ h) (fun v hv => hU h v hv)
      map_one' := by
        refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun v => ?_
        simp
      map_mul' := fun h h' => by
        refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun v => ?_
        simp }
  letI : MulAction H (V ⧸ U) := MulAction.compHom _ φ
  haveI : Module.Finite K V := Module.Finite.of_finite
  haveI : Nontrivial (V ⧸ U) := Submodule.Quotient.nontrivial_iff.2 hne
  haveI : Finite (V ⧸ U) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective U)
  have hcard : p ∣ Nat.card (V ⧸ U) := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := V ⧸ U)]
    refine hK.trans (dvd_pow_self _ ?_)
    intro h0
    have := Module.finrank_zero_iff.1 h0
    exact (not_subsingleton _) this
  have h0 : (0 : V ⧸ U) ∈ MulAction.fixedPoints H (V ⧸ U) := by
    rw [MulAction.mem_fixedPoints]
    intro h
    show φ h 0 = 0
    simp
  obtain ⟨b, hb, hb0⟩ := hH.exists_fixed_point_of_prime_dvd_card_of_fixed_point (V ⧸ U) hcard h0
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U b
  refine ⟨v, fun hv => hb0 ?_, fun h => ?_⟩
  · exact ((Submodule.Quotient.mk_eq_zero U).2 hv).symm
  · have := (MulAction.mem_fixedPoints.1 hb) h
    have h2 : φ h (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := this
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Submodule.mapQ_apply] at h2
    exact (Submodule.Quotient.eq U).1 h2

/-- For a `p`-group `L`, `p ∣ |K|`, the fixed series reaches `V`. -/
theorem exists_fixSeries_eq_top {p : ℕ} [Fact p.Prime] [Finite V] (hK : p ∣ Nat.card K)
    (hL : IsPGroup p L) : ∃ n, fixSeries R L n = ⊤ := by
  haveI : Module.Finite K V := Module.Finite.of_finite
  haveI : IsNoetherian K V := inferInstance
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.2 inferInstance)
    (⟨fixSeries R L, fixSeries_mono R L⟩ : ℕ →o Submodule K V)
  refine ⟨n, ?_⟩
  by_contra hne
  obtain ⟨v, hv, hfix⟩ := exists_mem_fixed_mod hK (H := L) hL (R.comp L.subtype)
    (fixSeries R L n) (fun h v hv => fixSeries_stable_self R L h.2 n hv) hne
  apply hv
  have h1 : v ∈ fixSeries R L (n + 1) := fun l hl => hfix ⟨l, hl⟩
  have h2 := hn (n + 1) (Nat.le_succ n)
  simp only [OrderHom.coe_mk] at h2
  rw [h2]
  exact h1

/-- If `G` is finite simple non-abelian, acts faithfully on the finite space `V` of characteristic
`p`, and `1 ≠ L` is a `p`-group, then some term of the fixed series of `L` is not `G`-invariant. -/
theorem exists_fixSeries_not_stable {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype K] [Finite V]
    [Nontrivial V]
    [Finite G] [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G)
    (hinj : Function.Injective R) (hL1 : L ≠ ⊥) (hL : IsPGroup p L) :
    ∃ k g v, v ∈ fixSeries R L k ∧ R g v ∉ fixSeries R L k := by
  by_contra hall
  push Not at hall
  have hK : p ∣ Nat.card K := by
    obtain ⟨n, -, hq⟩ := FiniteField.card K p
    rw [Nat.card_eq_fintype_card, hq]
    exact dvd_pow_self p (PNat.ne_zero n)
  obtain ⟨n, hn⟩ := exists_fixSeries_eq_top R L hK hL
  let H : Subgroup G :=
    { carrier := {s | ∀ k, ∀ v ∈ fixSeries R L (k + 1), R s v - v ∈ fixSeries R L k}
      one_mem' := fun k v _ => by simp
      mul_mem' := fun {s t} hs ht k v hv => by
        have h1 := hall k s _ (ht k v hv)
        have h2 := add_mem h1 (hs k v hv)
        have e : R (s * t) v - v = R s (R t v - v) + (R s v - v) := by
          simp [map_mul]
        rw [e]; exact h2
      inv_mem' := fun {s} hs k v hv => by
        have h1 := hall k s⁻¹ _ (hs k v hv)
        have e : R s⁻¹ v - v = -(R s⁻¹ (R s v - v)) := by
          simp [← Module.End.mul_apply, ← map_mul]
        rw [e]; exact neg_mem h1 }
  have hHn : H.Normal := ⟨fun n hn g k v hv => by
    have h1 := hall (k + 1) g⁻¹ v hv
    have h2 := hall k g _ (hn k _ h1)
    have e : R (g * n * g⁻¹) v - v = R g (R n (R g⁻¹ v) - R g⁻¹ v) := by
      simp [← Module.End.mul_apply, ← map_mul, mul_assoc]
    rw [e]; exact h2⟩
  have hLH : L ≤ H := fun l hl k v hv => hv l hl
  have hHtop : H = ⊤ := by
    rcases @IsSimpleGroup.eq_bot_or_eq_top_of_normal G _ _ H hHn with h | h
    · exact absurd (le_bot_iff.1 (h ▸ hLH)) hL1
    · exact h
  have hnil : ∀ s : G, ∀ k, ∀ v ∈ fixSeries R L k, ((R s - 1) ^ k) v = 0 := by
    intro s k
    induction k with
    | zero => intro v hv; simpa [fixSeries] using hv
    | succ k ih =>
      intro v hv
      have hs : s ∈ H := hHtop ▸ Subgroup.mem_top s
      rw [pow_succ, Module.End.mul_apply]
      exact ih _ (by simpa using hs k v hv)
  haveI : Nontrivial (Module.End K V) := inferInstance
  haveI : CharP (Module.End K V) p :=
    charP_of_injective_algebraMap (algebraMap K (Module.End K V)).injective p
  have hpg : IsPGroup p G := by
    intro s
    refine ⟨n, hinj ?_⟩
    have h0 : (R s - 1) ^ n = 0 := by
      refine LinearMap.ext fun v => ?_
      exact hnil s n v (hn ▸ Submodule.mem_top)
    have h1 : (R s - 1) ^ (p ^ n) = 0 := by
      have : p ^ n = n + (p ^ n - n) := by
        have := Nat.lt_pow_self (Fact.out (p := p.Prime)).one_lt (n := n)
        omega
      rw [this, pow_add, h0, zero_mul]
    have h2 : (R s) ^ (p ^ n) = 1 := by
      have := add_pow_char_pow_of_commute (R := Module.End K V) (p := p) (n := n)
        (Commute.one_right (R s - 1))
      rw [sub_add_cancel, h1, one_pow, zero_add] at this
      exact this
    rw [map_pow, h2, map_one]
  haveI := hpg.center_nontrivial
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h | h
  · exact (Subgroup.nontrivial_iff_ne_bot _ |>.1 inferInstance) h
  · refine hnc ⟨⟨fun a b => ?_⟩⟩
    have hb : b ∈ Subgroup.center G := h ▸ Subgroup.mem_top b
    exact (Subgroup.mem_center_iff.1 hb a)

/-- The stabiliser of a subspace under a linear action. -/
def stabS (R : G →* Module.End K V) (W : Submodule K V) : Subgroup G where
  carrier := {s | ∀ w, R s w ∈ W ↔ w ∈ W}
  one_mem' := by simp
  mul_mem' := fun {s t} hs ht w => by
    rw [map_mul, Module.End.mul_apply, hs, ht]
  inv_mem' := fun {s} hs w => by
    have := hs (R s⁻¹ w)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at this
    exact this.symm

theorem mem_stabS {R : G →* Module.End K V} {W : Submodule K V} {s : G} :
    s ∈ stabS R W ↔ ∀ w, R s w ∈ W ↔ w ∈ W := Iff.rfl

theorem le_stabS_fixSeries (k : ℕ) : L ≤ stabS R (fixSeries R L k) := by
  intro l hl w
  refine ⟨fun h => ?_, fun h => fixSeries_stable_self R L hl k h⟩
  have := fixSeries_stable_self R L (L.inv_mem hl) k h
  simpa [← Module.End.mul_apply, ← map_mul] using this

/-- A semilinear-type compatibility `R (β s) ∘ ψ = ψ ∘ R s` with `β` an automorphism preserving
`L` maps the stabiliser of each `V_k` into itself. -/
theorem map_mem_stabS_fixSeries (β : G → G) (ψ : V ≃+ V)
    (hrel : ∀ s v, R (β s) (ψ v) = ψ (R s v))
    (hL1 : ∀ l ∈ L, β l ∈ L) (hL2 : ∀ l ∈ L, ∃ l' ∈ L, β l' = l) (k : ℕ) {s : G}
    (hs : s ∈ stabS R (fixSeries R L k)) : β s ∈ stabS R (fixSeries R L k) := by
  have h1 : ∀ v, v ∈ fixSeries R L k → ψ v ∈ fixSeries R L k := by
    intro v hv
    refine fixSeries_stable R L ψ.toAddMonoidHom ?_ k v hv
    intro l hl
    obtain ⟨l', hl', hb⟩ := hL2 l hl
    exact ⟨l', hl', fun v => by simpa [hb] using hrel l' v⟩
  have h2 : ∀ v, v ∈ fixSeries R L k → ψ.symm v ∈ fixSeries R L k := by
    intro v hv
    refine fixSeries_stable R L ψ.symm.toAddMonoidHom ?_ k v hv
    intro l hl
    refine ⟨β l, hL1 l hl, fun v => ?_⟩
    apply ψ.injective
    have := hrel l (ψ.symm v)
    rw [AddEquiv.apply_symm_apply] at this
    simp only [AddMonoidHom.coe_coe, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
    exact this.symm
  have hiff : ∀ v, ψ v ∈ fixSeries R L k ↔ v ∈ fixSeries R L k := fun v =>
    ⟨fun h => by simpa using h2 _ h, h1 v⟩
  intro w
  obtain ⟨x, rfl⟩ := ψ.surjective w
  rw [hrel, hiff, hs, hiff]

/-- Main existence: some stabiliser `stabS R (V_k)` is a proper subgroup. -/
theorem exists_stabS_ne_top {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype K] [Finite V]
    [Nontrivial V] [Finite G] [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G)
    (hinj : Function.Injective R) (hL1 : L ≠ ⊥) (hL : IsPGroup p L) :
    ∃ k, stabS R (fixSeries R L k) ≠ ⊤ := by
  obtain ⟨k, g, v, hv, hg⟩ := exists_fixSeries_not_stable R L hnc hinj hL1 hL
  refine ⟨k, fun h => hg ?_⟩
  exact ((mem_stabS.1 (h ▸ Subgroup.mem_top g)) v).2 hv

end NikolovSegal.MS.LieC
