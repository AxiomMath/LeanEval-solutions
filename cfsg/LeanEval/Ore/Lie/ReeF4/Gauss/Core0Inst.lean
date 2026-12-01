module

public import LeanEval.Ore.Lie.ReeF4.Gauss.Core0Struct
public import LeanEval.Ore.Lie.ReeF4.Gauss.TorusAct
public import LeanEval.Ore.Lie.GaussAbstract.Single

/-!
# ²F₄, orbit 0: the `GaussCore` instance
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeInvolution CFSG.LeanEval.Ore.Ree4
  CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]
variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem sigma_surj (c : K) : ∃ b : K, largeReeSigma m b = c := by
  have h : Function.Surjective (sigmaHom m K) :=
    Finite.surjective_of_injective (sigmaHom m K).injective
  obtain ⟨b, hb⟩ := h c
  exact ⟨b, by rw [← sigmaHom_apply]; exact hb⟩

theorem exists_x0_of_mem_blockX0 {x : reeFixed ReeTag.F4 K m}
    (hx : x ∈ UminusFixed ReeTag.F4 K m (blockGen 0 : WeylGroup ReeTag.F4.tag)) :
    ∃ b, x = x0 hK b := by
  have h1 : reeFixedEmb K m x ∈ ReeTag.F4.reeFixedOrbitUnipotent K m ⟨0, by decide⟩ := by
    rw [← map_UminusFixed (K := K) (a := m) ⟨0, by decide⟩]
    exact ⟨x, hx, rfl⟩
  have h2 := coe_reeFixedOrbitUnipotent_zero (K := K) (a := m) hK
  rw [← SetLike.mem_coe, h2] at h1
  obtain ⟨c, hc⟩ := h1
  obtain ⟨b, hb⟩ := sigma_surj hK c
  refine ⟨b, reeFixedEmb_injective (K := K) (a := m) ?_⟩
  change (((x : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) =
    (((x0 hK b : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)
  rw [x0_val hK, hb, largeReeA1Hom_uSL]
  exact hc.symm

theorem pos_decomp0 {u : reeFixed ReeTag.F4 K m} (hu : u ∈ reeUnipPart ReeTag.F4 K m) :
    ∃ q ∈ rad0 m K, ∃ b, u = q * x0 hK b := by
  obtain ⟨v, hv, x, hx, rfl⟩ := exists_mem_UplusFixed_blockGen_mem_UminusFixed (K := K) (a := m) 0 hu
  obtain ⟨b, rfl⟩ := exists_x0_of_mem_blockX0 hK hx
  exact ⟨v, hv, b, rfl⟩

/-- `NegRad₀ = w₀ Rad₀ w₀⁻¹`. -/
@[expose] def negRad0 (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    Subgroup (reeFixed ReeTag.F4 K m) :=
  (rad0 m K).map (MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom

theorem negRad0_le_V : negRad0 m K ≤ reeF4V m K :=
  Subgroup.map_mono rad0_le_unip

theorem y0_mem_V (c : K) : y0 hK c ∈ reeF4V m K := reeF4Y_mem hK c

theorem neg_decomp0 {v : reeFixed ReeTag.F4 K m} (hv : v ∈ reeF4V m K) :
    ∃ c, ∃ n ∈ negRad0 m K, v = y0 hK c * n := by
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨q, hq, b, rfl⟩ := pos_decomp0 hK hu
  refine ⟨b, (y0 hK b)⁻¹ * ((MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom q) * y0 hK b, ?_, ?_⟩
  · refine ⟨(x0 hK b)⁻¹ * q * x0 hK b, ?_, ?_⟩
    · have := rad0_conj_unip (u := (x0 hK b)⁻¹) (inv_mem (x0_mem_unip hK b)) hq
      simpa [mul_assoc] using this
    · simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, y0, reeF4Y, x0]
      group
  · simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, y0, reeF4Y, x0, map_mul]
    group

/-- The orbit-0 Levi subgroup `⟨X₀, Y₀, H⟩`. -/
@[expose] def levi0 : Subgroup (reeFixed ReeTag.F4 K m) :=
  Subgroup.closure ((Set.range (x0 hK)) ∪ Set.range (y0 hK) ∪
    (reeTorusPart ReeTag.F4 K m : Set (reeFixed ReeTag.F4 K m)))

theorem x0_mem_levi (a : K) : x0 hK a ∈ levi0 hK :=
  Subgroup.subset_closure (Or.inl (Or.inl ⟨a, rfl⟩))

theorem y0_mem_levi (a : K) : y0 hK a ∈ levi0 hK :=
  Subgroup.subset_closure (Or.inl (Or.inr ⟨a, rfl⟩))

theorem tor_mem_levi {t : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m) :
    t ∈ levi0 hK := Subgroup.subset_closure (Or.inr ht)

theorem levi0_le_normalizer_rad0 :
    levi0 hK ≤ Subgroup.normalizer (rad0 m K : Set (reeFixed ReeTag.F4 K m)) := by
  refine (Subgroup.closure_le _).2 ?_
  rintro g (⟨⟨a, rfl⟩ | ⟨a, rfl⟩⟩ | hg)
  · exact mem_normalizer_of_conj_le _ _ (fun s hs => x0_conj_rad0 hK a hs)
  · exact mem_normalizer_of_conj_le _ _ (fun s hs => y0_conj_rad0 hK a hs)
  · exact mem_normalizer_of_conj_le _ _ (fun s hs => torus_conj_rad0 hK hg hs)

theorem conj_rad0 {u q : reeFixed ReeTag.F4 K m} (hu : u ∈ levi0 hK) (hq : q ∈ rad0 m K) :
    u * q * u⁻¹ ∈ rad0 m K :=
  (Subgroup.mem_normalizer_iff.1 (levi0_le_normalizer_rad0 hK hu) q).1 hq

theorem w0_inv_conj_y0 (c : K) :
    (reeLongRep ReeTag.F4 K m)⁻¹ * y0 hK c * reeLongRep ReeTag.F4 K m = x0 hK c := by
  simp only [y0, reeF4Y, x0]; group

theorem levi0_le_normalizer_negRad0 :
    levi0 hK ≤ Subgroup.normalizer (negRad0 m K : Set (reeFixed ReeTag.F4 K m)) := by
  have key : ∀ g : reeFixed ReeTag.F4 K m,
      (∀ r ∈ rad0 m K, (reeLongRep ReeTag.F4 K m)⁻¹ * g * reeLongRep ReeTag.F4 K m * r *
        ((reeLongRep ReeTag.F4 K m)⁻¹ * g * reeLongRep ReeTag.F4 K m)⁻¹ ∈ rad0 m K) →
      g ∈ Subgroup.normalizer (negRad0 m K : Set (reeFixed ReeTag.F4 K m)) := by
    intro g hg
    refine mem_normalizer_of_conj_le _ _ ?_
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨_, hg r hr, ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
    group
  refine (Subgroup.closure_le _).2 ?_
  rintro g (⟨⟨a, rfl⟩ | ⟨a, rfl⟩⟩ | hg)
  · refine key _ (fun r hr => ?_)
    rw [w0_inv_conj_x0 hK]
    exact y0_conj_rad0 hK a hr
  · refine key _ (fun r hr => ?_)
    rw [w0_inv_conj_y0 hK]
    exact x0_conj_rad0 hK a hr
  · refine key _ (fun r hr => ?_)
    exact torus_conj_rad0 hK (w0_inv_conj_torusPart hK hg) hr

theorem conj_negRad0 {u q : reeFixed ReeTag.F4 K m} (hu : u ∈ levi0 hK) (hq : q ∈ negRad0 m K) :
    u * q * u⁻¹ ∈ negRad0 m K :=
  (Subgroup.mem_normalizer_iff.1 (levi0_le_normalizer_negRad0 hK hu) q).1 hq

theorem tor_conj_x0 {T : reeFixed ReeTag.F4 K m} (hT : T ∈ reeTorusPart ReeTag.F4 K m) :
    ∃ ε : Kˣ, ∀ c, T * x0 hK c * T⁻¹ = x0 hK ((ε : K) * c) := by
  obtain ⟨e, h1, -⟩ := uc_conj_torus (K := K) (m := m) hK
  obtain ⟨u, v, hh⟩ := h1 T hT
  refine ⟨Units.mk0 ((u : K) ^ (e 0).1 * (v : K) ^ (e 0).2)
    (mul_ne_zero (pow_ne_zero _ u.ne_zero) (pow_ne_zero _ v.ne_zero)), fun c => ?_⟩
  have := hh (Pi.single 0 c)
  unfold x0
  rw [this]
  congr 1
  funext k
  by_cases hk : k = 0
  · subst hk; simp [mul_assoc]
  · simp [Pi.single_apply, hk]

theorem tor_conj_y0 {T : reeFixed ReeTag.F4 K m} (hT : T ∈ reeTorusPart ReeTag.F4 K m) :
    ∃ ε : Kˣ, ∀ c, T * y0 hK c * T⁻¹ = y0 hK ((ε : K) * c) := by
  obtain ⟨ε, hε⟩ := tor_conj_x0 hK (w0_inv_conj_torusPart hK hT)
  refine ⟨ε, fun c => ?_⟩
  have e : T * y0 hK c * T⁻¹ =
      reeLongRep ReeTag.F4 K m * (((reeLongRep ReeTag.F4 K m)⁻¹ * T * reeLongRep ReeTag.F4 K m) *
        x0 hK c * ((reeLongRep ReeTag.F4 K m)⁻¹ * T * reeLongRep ReeTag.F4 K m)⁻¹) *
        (reeLongRep ReeTag.F4 K m)⁻¹ := by
    simp only [y0, reeF4Y, x0]; group
  rw [e, hε]
  simp only [y0, reeF4Y, x0]

theorem tor0_mem_range_hge (u : Kˣ) : tor0 hK u ∈ (tor0 hK).range := ⟨u, rfl⟩

/-- The `GaussCore` for the SL₂-type orbit `{α₁,α₄}` of `²F₄`. -/
@[expose] def core0 : GaussAbstract.GaussCore (reeFixed ReeTag.F4 K m) 1 (fun _ => K) where
  Pos := reeUnipPart ReeTag.F4 K m
  Neg := reeF4V m K
  Tor := reeTorusPart ReeTag.F4 K m
  Adj := ⊤
  Levi := fun _ => levi0 hK
  Rad := fun _ => rad0 m K
  NegRad := fun _ => negRad0 m K
  Hge := fun k => if k = 0 then (tor0 hK).range else ⊥
  x := fun _ a => x0 hK a
  y := fun _ c => y0 hK c
  tor := fun _ u => tor0 hK u
  bad := fun _ _ => 0
  x_add := fun _ a b => x0_add hK a b
  y_add := fun _ a b => y0_add hK a b
  x_zero := fun _ => x0_zero hK
  y_zero := fun _ => y0_zero hK
  tor_mul := fun _ a b => map_mul (tor0 hK) a b
  tor_one := fun _ => map_one (tor0 hK)
  x_mem_pos := fun _ a => x0_mem_unip hK a
  y_mem_neg := fun _ a => y0_mem_V hK a
  x_mem_levi := fun _ a => x0_mem_levi hK a
  y_mem_levi := fun _ a => y0_mem_levi hK a
  tor_mem_tor := fun _ u => tor0_mem hK u
  tor_mem_hge := fun j u => by
    have : j.val = 0 := by omega
    simp [this]
  tor_le_levi := fun _ T hT => tor_mem_levi hK hT
  x_mem_adj := fun _ _ => Subgroup.mem_top _
  y_mem_adj := fun _ _ => Subgroup.mem_top _
  rank_one := fun _ b c h => rank_one0 hK b c h
  rad_le_pos := fun _ => rad0_le_unip
  negrad_le_neg := fun _ => negRad0_le_V hK
  conj_rad := fun _ _ _ hu hq => conj_rad0 hK hu hq
  conj_negrad := fun _ _ _ hu hq => conj_negRad0 hK hu hq
  x_mem_rad := fun {j k} hkj _ => absurd (Subsingleton.elim k j) hkj
  pos_decomp := fun _ _ hU => pos_decomp0 hK hU
  neg_decomp := fun _ _ hV => neg_decomp0 hK hV
  tor_comm := fun {a b} ha hb => (commute_of_mem_reeTorusPart ha hb).eq
  tor_conj := fun _ _ hT => ⟨tor_conj_x0 hK hT, tor_conj_y0 hK hT⟩
  hge_le_tor := fun k => by
    by_cases hk : k = 0
    · simp only [hk, if_true]
      rintro _ ⟨u, rfl⟩
      exact tor0_mem hK u
    · simp [hk]
  hge_anti := fun {a b} hab => by
    by_cases hb : b = 0
    · have : a = 0 := by omega
      simp [hb, this]
    · by_cases ha : a = 0
      · simp [ha, hb]
      · simp [ha, hb]
  hge_top := by simp
  hge_decomp := fun j {t} ht => by
    have hj : j.val = 0 := by omega
    simp only [hj, if_true] at ht
    obtain ⟨u, rfl⟩ := ht
    exact ⟨u, 1, by simp, by simp⟩

omit hK in
theorem complCoeff : ∀ r : Fin 48, 25 ≤ (r : ℕ) → (r : ℕ) ≠ 33 →
    ∃ i : Fin ReeTag.F4.tag.rank, i.val ≠ 0 ∧ i.val ≠ 3 ∧
      RootOps.orbitCertRoot ReeTag.F4.tag r i ≠ 0 := by
  decide +kernel

omit hK in
theorem orbitCertRoot_mem_compl (r : ℕ) (h1 : 25 ≤ r) (h2 : r ≤ 47) (h3 : r ≠ 33) :
    RootOps.orbitCertRoot ReeTag.F4.tag r ∈ ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩ := by
  rw [mem_fixedOrbitComplementRoots_iff]
  have hr := (isRoot_pos_iff_f4 (RootOps.orbitCertRoot Tag.F4 r)).2 ⟨r, by omega, h2, rfl⟩
  refine ⟨hr.1, hr.2, ?_⟩
  obtain ⟨i, hi0, hi3, hi⟩ := complCoeff ⟨r, by omega⟩ h1 h3
  refine ⟨i, ?_, hi⟩
  simp only [ReeTag.fixedOrbitIndex]
  have hnot : ¬ (i.val = 0 ∨ i.val = 3) := fun h => h.elim hi0 hi3
  change (if i.val = 0 ∨ i.val = 3 then (0 : Fin 2) else 1) ≠ (0 : Fin 2)
  rw [if_neg hnot]
  decide

omit hK in
theorem sylowX_mem_compl (r : ℕ) (c : K) (h1 : 25 ≤ r) (h2 : r ≤ 47) (h3 : r ≠ 33) :
    sylowX K r c ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) :=
  pinnedX_mem_rootSpan (orbitCertRoot_mem_compl r h1 h2 h3) c

omit hK in
theorem sylowVec_zero_mem_compl (x : Fin 12 → K) (hx : x 0 = 0) :
    sylowVec m K x ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := by
  have hA : sylowA m K (x 0) = 1 := by
    rw [hx, sylowA, sylowX, sylowX, pinnedX_zero]
    have : largeReeSigma m (0 : K) = 0 := by simp [largeReeSigma, zero_pow]
    rw [this, pinnedX_zero, mul_one]
  have hX : ∀ r c, 25 ≤ r → r ≤ 47 → r ≠ 33 → sylowX K r c ∈
      rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) :=
    fun r c h1 h2 h3 => sylowX_mem_compl r c h1 h2 h3
  have h4 : ∀ a b c d : ModGL ReeTag.F4.tag K,
      a ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) →
      b ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) →
      c ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) →
      d ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) →
      a * b * c * d ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) :=
    fun a b c d ha hb hc hd => mul_mem (mul_mem (mul_mem ha hb) hc) hd
  have hB : sylowB m K (x 1) (x 2) ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := by
    unfold sylowB
    exact h4 _ _ _ _ (hX 25 _ (by norm_num) (by norm_num) (by norm_num)) (hX 27 _ (by norm_num) (by norm_num) (by norm_num)) (hX 28 _ (by norm_num) (by norm_num) (by norm_num)) (hX 30 _ (by norm_num) (by norm_num) (by norm_num))
  have hD : sylowD m K (x 3) (x 4) ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := by
    unfold sylowD
    exact h4 _ _ _ _ (hX 26 _ (by norm_num) (by norm_num) (by norm_num)) (hX 34 _ (by norm_num) (by norm_num) (by norm_num)) (hX 36 _ (by norm_num) (by norm_num) (by norm_num)) (hX 39 _ (by norm_num) (by norm_num) (by norm_num))
  have hF : sylowF m K (x 5) (x 6) ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := by
    unfold sylowF
    exact h4 _ _ _ _ (hX 29 _ (by norm_num) (by norm_num) (by norm_num)) (hX 37 _ (by norm_num) (by norm_num) (by norm_num)) (hX 43 _ (by norm_num) (by norm_num) (by norm_num)) (hX 46 _ (by norm_num) (by norm_num) (by norm_num))
  have hH : sylowH m K (x 7) (x 8) ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := by
    unfold sylowH
    exact h4 _ _ _ _ (hX 35 _ (by norm_num) (by norm_num) (by norm_num)) (hX 32 _ (by norm_num) (by norm_num) (by norm_num)) (hX 44 _ (by norm_num) (by norm_num) (by norm_num)) (hX 47 _ (by norm_num) (by norm_num) (by norm_num))
  have hJ : sylowJ m K (x 9) ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := by
    unfold sylowJ
    exact mul_mem (hX 31 _ (by norm_num) (by norm_num) (by norm_num)) (hX 40 _ (by norm_num) (by norm_num) (by norm_num))
  have hK' : sylowK m K (x 10) ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := by
    unfold sylowK
    exact mul_mem (hX 38 _ (by norm_num) (by norm_num) (by norm_num)) (hX 42 _ (by norm_num) (by norm_num) (by norm_num))
  have hL : sylowL m K (x 11) ∈ rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := by
    unfold sylowL
    exact mul_mem (hX 41 _ (by norm_num) (by norm_num) (by norm_num)) (hX 45 _ (by norm_num) (by norm_num) (by norm_num))
  rw [sylowVec, sylowV, hA, one_mul]
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem hB hD) hF) hH) hJ) hK') hL

theorem ucElt_mem_rad0 (x : Fin 12 → K) (hx : x 0 = 0) : ucElt hK x ∈ rad0 m K := by
  rw [mem_rad0_iff]
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · have h := sylowVec_zero_mem_compl (m := m) x hx
    have e : reeFixedEmb K m (ucElt hK x) = sylowVec m K x := ucElt_val hK x
    rw [e]
    exact h
  · rw [← map_reeFixed_eq_reeGamma (K := K) (a := m)]
    exact ⟨ucElt hK x, (ucElt hK x).2, rfl⟩

theorem x0_injective : Function.Injective (x0 hK (m := m)) := by
  intro a b h
  have := ucElt_injective hK h
  have h0 := congrFun this 0
  simpa using h0

theorem x0_mem_blockX0 (a : K) :
    x0 hK a ∈ UminusFixed ReeTag.F4 K m (blockGen 0 : WeylGroup ReeTag.F4.tag) := by
  have h2 := coe_reeFixedOrbitUnipotent_zero (K := K) (a := m) hK
  have : reeFixedEmb K m (x0 hK a) ∈ ReeTag.F4.reeFixedOrbitUnipotent K m ⟨0, by decide⟩ := by
    rw [← SetLike.mem_coe, h2]
    refine ⟨largeReeSigma m a, ?_⟩
    change _ = (((x0 hK a : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)
    rw [x0_val hK, largeReeA1Hom_uSL]
  rw [← map_UminusFixed (K := K) (a := m) ⟨0, by decide⟩] at this
  obtain ⟨y, hy, hyx⟩ := this
  have := reeFixedEmb_injective (K := K) (a := m) hyx
  exact this ▸ hy

theorem ucElt_not_mem_rad0 (x : Fin 12 → K) (hx : x 0 ≠ 0) : ucElt hK x ∉ rad0 m K := by
  intro hmem
  set a := x 0 with ha
  have hq : ucElt hK x * x0 hK (-a) ∈ rad0 m K := by
    have e : ucElt hK x * x0 hK (-a) = ucElt hK (mulCoord m x (Pi.single 0 (-a))) := by
      show ucElt hK x * ucElt hK (Pi.single 0 (-a)) = _
      rw [ucElt_mul hK]
    rw [e]
    apply ucElt_mem_rad0 hK
    rw [mulCoord_ht0 hK 0 (by decide)]
    simp [ha]
  have h1 : x0 hK (-a) ∈ rad0 m K := by
    have := mul_mem (inv_mem hmem) hq
    simpa using this
  have h2 : x0 hK (-a) ∈ UplusFixed ReeTag.F4 K m (blockGen 0 : WeylGroup ReeTag.F4.tag) ⊓
      UminusFixed ReeTag.F4 K m (blockGen 0 : WeylGroup ReeTag.F4.tag) := ⟨h1, x0_mem_blockX0 hK _⟩
  rw [UplusFixed_inf_UminusFixed, Subgroup.mem_bot, ← x0_zero hK] at h2
  have := x0_injective hK h2
  exact hx (by simpa using this)

end CFSG.LeanEval.Ore
