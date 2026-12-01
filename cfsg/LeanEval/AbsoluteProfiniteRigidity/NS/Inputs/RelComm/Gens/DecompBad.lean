module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DecompDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DecompBadIso
public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs

/-! # GENS: the semisimple zone `D/E` (NS12 Remarks (vi)–(vii))

`D = K ∩ G^{(ℓ)}G₁` and `E = K ∩ G₁` give a *bad product* `D/E` in `G/E`.

Sketch (`Ḡ = G/G₁`, `P̄ = G^{(ℓ)}G₁/G₁`).  `Ḡ` acts faithfully on `⊕ M_i` over the bad chief factors
`M_i = S_i^{k_i}` (`k_i ≤ 2`), the kernel of the action on `M_i` being `C_G(M_i)`.  By `OutDerivedBound`
(applied to `Aut(S) ≀ C₂`, with `ℓ` replaced by `ℓ + 1` if necessary), `G^{(ℓ)}` acts on each `M_i`
through `Inn(M_i) ≅ M_i`, and in fact onto it (`M_i` is perfect).  Hence every minimal normal
subgroup `N̄ ≤ P̄` of `Ḡ` is non-abelian and (being isomorphic as a `G`-group to some `M_i`, as
`N̄ ∩ C̄_i` is normal) bad; and `P̄ = N̄ × C_{P̄}(N̄)` by induction on `|P̄|`, so `P̄` is a product of
distinct bad minimal normal subgroups; so is every normal `X ≤ P̄` (the minimal normal subgroups it
contains).  Finally `K/E ≅ KG₁/G₁` as `G`-groups, so minimal normal subgroups of `G/E` inside `D/E`
are the same as those of `Ḡ` inside `D̄ = (KG₁/G₁) ∩ P̄`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u


section InnAux

variable (T : Type u) [Group T]

theorem center_eq_bot_of_simple [IsSimpleGroup T] (h : ¬ IsMulCommutative T) :
    Subgroup.center T = ⊥ := by
  rcases (inferInstance : (Subgroup.center T).Normal).eq_bot_or_eq_top with h1 | h1
  · exact h1
  · exact absurd ⟨⟨fun a b => by
      have := (Subgroup.mem_center_iff.1 (h1 ▸ Subgroup.mem_top b : b ∈ Subgroup.center T)) a
      exact this⟩⟩ h

theorem conj_injective_of_center_bot (hc : Subgroup.center T = ⊥) :
    Function.Injective (MulAut.conj : T →* MulAut T) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  have : a ∈ Subgroup.center T := by
    rw [Subgroup.mem_center_iff]
    intro b
    have := congrArg (fun φ : MulAut T => φ b) ha
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    calc b * a = (a * b * a⁻¹) * a := by rw [this]
      _ = a * b := by group
  rw [hc] at this
  simpa using this

theorem inn_normal : ((MulAut.conj : T →* MulAut T).range).Normal := by
  refine ⟨fun x ⟨a, ha⟩ φ => ⟨φ a, ?_⟩⟩
  rw [← ha]
  ext b
  simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply]
  simp [map_mul]

theorem inn_centralizer_bot (hc : Subgroup.center T = ⊥) :
    Subgroup.centralizer (((MulAut.conj : T →* MulAut T).range : Subgroup (MulAut T)) :
      Set (MulAut T)) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Subgroup.mem_bot]
  ext t
  rw [Subgroup.mem_centralizer_iff] at hφ
  have key : ∀ c : T, φ t * c * (φ t)⁻¹ = t * c * t⁻¹ := by
    intro c
    obtain ⟨b, rfl⟩ := φ.surjective c
    have := congrArg (fun ψ : MulAut T => ψ b) (hφ (MulAut.conj t) ⟨t, rfl⟩)
    simpa [MulAut.conj_apply] using this.symm
  have hmem : t⁻¹ * φ t ∈ Subgroup.center T := by
    rw [Subgroup.mem_center_iff]
    intro c
    have := key (c)
    have h2 : φ t * c = t * c * t⁻¹ * φ t := by
      rw [← this]; group
    calc c * (t⁻¹ * φ t) = t⁻¹ * (t * c * t⁻¹ * φ t) := by group
      _ = t⁻¹ * (φ t * c) := by rw [h2]
      _ = t⁻¹ * φ t * c := by group
  rw [hc, Subgroup.mem_bot] at hmem
  have h := inv_mul_eq_one.1 hmem
  first | simpa using h | simpa using h.symm

/-- `Inn(T) ≤ Aut(T)` satisfies the hypotheses of `OutDerivedBound` for `T` simple non-abelian. -/
theorem inn_data [Finite T] [IsSimpleGroup T] (h : ¬ IsMulCommutative T) :
    ((MulAut.conj : T →* MulAut T).range).Normal ∧
      IsSimpleGroup ((MulAut.conj : T →* MulAut T).range) ∧
      ¬ IsMulCommutative ((MulAut.conj : T →* MulAut T).range) ∧
      Subgroup.centralizer (((MulAut.conj : T →* MulAut T).range : Subgroup (MulAut T)) :
        Set (MulAut T)) = ⊥ := by
  have hc := center_eq_bot_of_simple T h
  have e := MonoidHom.ofInjective (conj_injective_of_center_bot T hc)
  refine ⟨inn_normal T, e.symm.isSimpleGroup, ?_, inn_centralizer_bot T hc⟩
  intro hcomm
  apply h
  refine ⟨⟨fun a b => ?_⟩⟩
  have := hcomm.1.comm (e a) (e b)
  exact e.injective (by simpa using this)

end InnAux

/-- For a simple non-abelian normalised subgroup `T`, a group `H` acting on `T` through `f`: the
`ℓ`-th derived subgroup acts innerly (uses `OutDerivedBound`). -/
theorem factor_inner (hO : NikolovSegal.OutDerivedBound.{u}) :
    ∃ ℓ : ℕ, ∀ (Q : Type u) [Group Q] [Finite Q] (T : Subgroup Q) [IsSimpleGroup T]
      (_ : ¬ IsMulCommutative T) (H : Type u) [Group H] (f : H →* Q),
      (∀ h : H, ∀ t ∈ T, f h * t * (f h)⁻¹ ∈ T) →
      ∀ h ∈ derivedSeries H ℓ, ∃ m ∈ T, ∀ x ∈ T, f h * x * (f h)⁻¹ = m * x * m⁻¹ := by
  obtain ⟨ℓ, hℓ⟩ := hO
  refine ⟨ℓ, fun Q _ _ T _ hT H _ f hf h hh => ?_⟩
  obtain ⟨hn, hs, hnc, hcen⟩ := inn_data T hT
  have hle := hℓ (MulAut T) _ hn hs hnc hcen
  let ρ : H →* MulAut T :=
    { toFun := fun h => 
        { toFun := fun a => ⟨f h * a * (f h)⁻¹, hf h a a.2⟩
          invFun := fun a => ⟨f h⁻¹ * a * (f h⁻¹)⁻¹, hf h⁻¹ a a.2⟩
          left_inv := fun a => by ext; simp [mul_assoc]
          right_inv := fun a => by ext; simp [mul_assoc]
          map_mul' := fun a b => by ext; simp [mul_assoc] }
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_assoc] }
  have h1 : ρ h ∈ derivedSeries (MulAut T) ℓ :=
    map_derivedSeries_le_derivedSeries ρ ℓ (Subgroup.mem_map_of_mem ρ hh)
  obtain ⟨a, ha⟩ := hle h1
  refine ⟨a.1, a.2, fun x hx => ?_⟩
  have := congrArg (fun φ : MulAut T => (φ ⟨x, hx⟩).1) ha
  simpa [ρ, MulAut.conj_apply] using this.symm

theorem cjSub_inv_eq_of_eq {Q : Type u} [Group Q] {x : Q} {A B : Subgroup Q}
    (h : cjSub x A = B) : cjSub x⁻¹ B = A := by
  rw [← h, cj_cj, inv_mul_cancel, cj_one]

theorem dich2' {Q : Type u} [Group Q] (T : Fin 2 → Subgroup Q) (hinj : Function.Injective T)
    (x : Q) (hconj : ∀ i, ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j) :
    (cjSub x (T 0) = T 0 ∧ cjSub x (T 1) = T 1) ∨ (cjSub x (T 0) = T 1 ∧ cjSub x (T 1) = T 0) := by
  have h01 : T 0 ≠ T 1 := fun h => absurd (hinj h) (by decide)
  obtain ⟨j0, h0⟩ := hconj 0
  obtain ⟨j1, h1⟩ := hconj 1
  have c : ∀ A B : Subgroup Q, A = B → B = A := fun _ _ h => h.symm
  have inj : ∀ A B : Subgroup Q, cjSub x A = cjSub x B → A = B := fun A B h => by
    have := congrArg (cjSub x⁻¹) h
    rwa [cj_cj, cj_cj, inv_mul_cancel, cj_one, cj_one] at this
  fin_cases j0 <;> fin_cases j1
  · exact absurd (inj _ _ (h0.trans h1.symm)) h01
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (inj _ _ (h0.trans h1.symm)) h01

theorem derivedSeries_succ_le_map {Q : Type u} [Group Q] (ℓ : ℕ) :
    derivedSeries Q (ℓ + 1) ≤
      (derivedSeries ↥(derivedSeries Q 1) ℓ).map (derivedSeries Q 1).subtype := by
  induction ℓ with
  | zero =>
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ (G := ↥(derivedSeries Q 1)), Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

/-- Commutators preserve a pair of subgroups permuted by every element. -/
theorem commutator_fixes {Q : Type u} [Group Q] {T0 T1 : Subgroup Q} {x y : Q}
    (hx : (cjSub x T0 = T0 ∧ cjSub x T1 = T1) ∨ (cjSub x T0 = T1 ∧ cjSub x T1 = T0))
    (hy : (cjSub y T0 = T0 ∧ cjSub y T1 = T1) ∨ (cjSub y T0 = T1 ∧ cjSub y T1 = T0)) :
    cjSub (x * y * x⁻¹ * y⁻¹) T0 = T0 ∧ cjSub (x * y * x⁻¹ * y⁻¹) T1 = T1 := by
  have e : ∀ T, cjSub (x * y * x⁻¹ * y⁻¹) T = cjSub x (cjSub y (cjSub x⁻¹ (cjSub y⁻¹ T))) :=
    fun T => by simp only [cj_cj, mul_assoc]
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hy with ⟨c, d⟩ | ⟨c, d⟩ <;>
  · have i1 := cjSub_inv_eq_of_eq a
    have i2 := cjSub_inv_eq_of_eq b
    have i3 := cjSub_inv_eq_of_eq c
    have i4 := cjSub_inv_eq_of_eq d
    rw [e, e]
    simp only [a, b, c, d, i1, i2, i3, i4, and_self]

/-- Pure algebra: two commuting subgroups on which `g` acts innerly: `g` acts innerly on the join. -/
theorem inner_sup {Q : Type u} [Group Q] {T0 T1 : Subgroup Q}
    (hc : ∀ a ∈ T0, ∀ b ∈ T1, a * b = b * a) (g : Q)
    (h0 : ∃ m ∈ T0, ∀ x ∈ T0, g * x * g⁻¹ = m * x * m⁻¹)
    (h1 : ∃ m ∈ T1, ∀ x ∈ T1, g * x * g⁻¹ = m * x * m⁻¹) :
    ∃ m ∈ T0 ⊔ T1, ∀ x ∈ T0 ⊔ T1, g * x * g⁻¹ = m * x * m⁻¹ := by
  obtain ⟨m0, hm0, e0⟩ := h0
  obtain ⟨m1, hm1, e1⟩ := h1
  refine ⟨m0 * m1, Subgroup.mul_mem _ (Subgroup.mem_sup_left hm0) (Subgroup.mem_sup_right hm1), ?_⟩
  intro x hx
  rw [Subgroup.sup_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with hz | hz
    · rw [e0 z hz]
      have := hc z hz m1 hm1
      calc m0 * z * m0⁻¹ = m0 * (z * m1) * m1⁻¹ * m0⁻¹ := by group
        _ = m0 * (m1 * z) * m1⁻¹ * m0⁻¹ := by rw [this]
        _ = _ := by group
    · rw [e1 z hz]
      have hw : m1 * z * m1⁻¹ ∈ T1 :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hm1 hz) (Subgroup.inv_mem _ hm1)
      have := hc m0 hm0 _ hw
      calc m1 * z * m1⁻¹ = (m1 * z * m1⁻¹ * m0) * m0⁻¹ := by group
        _ = (m0 * (m1 * z * m1⁻¹)) * m0⁻¹ := by rw [this]
        _ = _ := by group
  | one => simp
  | mul a b _ _ ha hb =>
    calc g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      _ = _ := by rw [ha, hb]; group
  | inv a _ ha =>
    calc g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      _ = _ := by rw [ha]; group

/-- **Derived subgroup acts innerly on a bad minimal normal subgroup** (uses `OutDerivedBound`).
`M = S₁ × ⋯ × S_k` (`k ≤ 2`, `¬ NonabBig M`) minimal normal non-abelian in `Q`; then `Q^{(ℓ)}` acts
on `M` by inner automorphisms of `M`.  (Apply `OutDerivedBound` to `Aut(S) ≀ C₂`-type groups: the
image of `Q` in `Aut M ≤ Aut(S) ≀ S_k` has `ℓ+1`-th derived subgroup inside `Inn(M) ≅ S^k`.) -/
theorem derived_acts_inner (hO : NikolovSegal.OutDerivedBound.{u}) :
    ∃ ℓ : ℕ, ∀ (Q : Type u) [Group Q] [Finite Q] (M : Subgroup Q) [M.Normal], M ≠ ⊥ →
      (∀ P : Subgroup Q, P.Normal → P ≤ M → P = ⊥ ∨ P = M) → ¬ IsMulCommutative M →
      ¬ NonabBig M → ∀ g ∈ derivedSeries Q ℓ, ∃ m ∈ M, ∀ x ∈ M, g * x * g⁻¹ = m * x * m⁻¹ := by
  obtain ⟨ℓ, hfi⟩ := factor_inner hO
  refine ⟨ℓ + 1, fun Q _ _ M hMn hM0 hmin hnab hbad g hg => ?_⟩
  unfold NonabBig at hbad
  push Not at hbad
  obtain ⟨n, T, hTle, hTs, hTn, hTc, hsup, hcard, hconj, hn3⟩ := hbad
  have hn : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  have hi : ∀ i, (∀ x ∈ derivedSeries Q 1, ∀ t ∈ T i, x * t * x⁻¹ ∈ T i) →
      ∃ m ∈ T i, ∀ x ∈ T i, g * x * g⁻¹ = m * x * m⁻¹ := by
    intro i hfix
    haveI := hTs i
    obtain ⟨g', hg', hgg⟩ := Subgroup.mem_map.1 (derivedSeries_succ_le_map ℓ hg)
    have := hfi Q (T i) (hTn i) (↥(derivedSeries Q 1)) (derivedSeries Q 1).subtype
      (fun h t ht => hfix h.1 h.2 t ht) g' hg'
    have e : (derivedSeries Q 1).subtype g' = g := hgg
    rw [← e]
    exact this
  rcases hn with rfl | rfl | rfl
  · exfalso
    apply hM0
    rw [← hsup]
    exact iSup_of_empty T
  · have hTM : T 0 = M := by
      rw [← hsup]
      exact le_antisymm (le_iSup T 0) (iSup_le fun i => by rw [Subsingleton.elim i 0])
    have := hi 0 (fun x _ t ht => by
      rw [hTM] at ht ⊢
      exact hMn.conj_mem t ht x)
    rwa [hTM] at this
  · have hinj : Function.Injective T := by
      intro i j hij
      by_contra hne
      have hc : ∀ a ∈ T i, ∀ b ∈ T i, a * b = b * a := fun a ha b hb =>
        hTc i j hne a ha b (hij ▸ hb)
      apply hTn i
      exact ⟨⟨fun a b => Subtype.ext (hc a.1 a.2 b.1 b.2)⟩⟩
    have hsup2 : T 0 ⊔ T 1 = M := by
      rw [← hsup]
      refine le_antisymm (sup_le (le_iSup T 0) (le_iSup T 1)) (iSup_le fun i => ?_)
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
    have hdich : ∀ x : Q, (cjSub x (T 0) = T 0 ∧ cjSub x (T 1) = T 1) ∨
        (cjSub x (T 0) = T 1 ∧ cjSub x (T 1) = T 0) := fun x => dich2' T hinj x (hconj x)
    let Q0 : Subgroup Q :=
      { carrier := {x | cjSub x (T 0) = T 0 ∧ cjSub x (T 1) = T 1}
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq] at ha hb ⊢
          exact ⟨by rw [← cj_cj, hb.1, ha.1], by rw [← cj_cj, hb.2, ha.2]⟩
        one_mem' := by simp [cj_one]
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_setOf_eq] at ha ⊢
          exact ⟨cjSub_inv_eq_of_eq ha.1, cjSub_inv_eq_of_eq ha.2⟩ }
    have hD1 : derivedSeries Q 1 ≤ Q0 := by
      rw [derivedSeries_one, commutator_def]
      refine Subgroup.commutator_le.2 fun x _ y _ => ?_
      rw [commutatorElement_def]
      exact commutator_fixes (hdich x) (hdich y)
    have hfix : ∀ i : Fin 2, ∀ x ∈ derivedSeries Q 1, ∀ t ∈ T i, x * t * x⁻¹ ∈ T i := by
      intro i x hx t ht
      have hx' := hD1 hx
      have h : cjSub x (T i) = T i := by fin_cases i
                                         exacts [hx'.1, hx'.2]
      have : x * t * x⁻¹ ∈ cjSub x (T i) := ⟨t, ht, rfl⟩
      rwa [h] at this
    rw [← hsup2]
    exact inner_sup (fun a ha b hb => hTc 0 1 (by decide) a ha b hb) g (hi 0 (hfix 0)) (hi 1 (hfix 1))

/-- **Semisimple zone.** With `ℓ` from `OutDerivedBound`, `D/E` is a product of distinct bad
minimal normal subgroups of `G/E`, where `E = K ∩ G₁`, `D = K ∩ G^{(ℓ)}G₁`. -/
theorem badProd_core (hO : NikolovSegal.OutDerivedBound.{u}) :
    ∃ ℓ : ℕ, ∀ (G : Type u) [Group G] [Finite G] (K : Subgroup G) [K.Normal], K ≤ finG0 G →
      BadProd ((K ⊓ (derivedSeries G ℓ ⊔ G1 G)).map (QuotientGroup.mk' (K ⊓ G1 G))) := by
  obtain ⟨ℓ, hℓ⟩ := derived_acts_inner hO
  refine ⟨ℓ, fun G _ _ K _ _ => ?_⟩
  -- the inner action of `G^{(ℓ)} G₁` on a bad chief factor
  have innG : ∀ (A B : Subgroup G) [B.Normal], IsBadFactor A B →
      ∀ g ∈ derivedSeries G ℓ ⊔ G1 G, ∃ m ∈ A.map (QuotientGroup.mk' B),
        ∀ x ∈ A.map (QuotientGroup.mk' B),
          (g : G ⧸ B) * x * (g : G ⧸ B)⁻¹ = m * x * m⁻¹ := by
    intro A B _ hbad g hg
    haveI := hbad.1
    haveI hMn := hbad.map_normal
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
    obtain ⟨d, hd, h, hh, rfl⟩ := hg
    have hM0 : A.map (QuotientGroup.mk' B) ≠ ⊥ := by
      intro h0; apply hbad.not_comm; rw [h0]
      exact isMulCommutative_iff.2 fun a b => by
        apply Subtype.ext
        simp [Subgroup.mem_bot.1 a.2, Subgroup.mem_bot.1 b.2]
    have hd' : ((d : G) : G ⧸ B) ∈ derivedSeries (G ⧸ B) ℓ := by
      have := map_derivedSeries_le_derivedSeries (QuotientGroup.mk' B) ℓ
        (Subgroup.mem_map_of_mem _ hd)
      exact this
    obtain ⟨m, hm, hact⟩ := hℓ (G ⧸ B) (A.map (QuotientGroup.mk' B)) hM0
      (fun P hP hPA => hbad.map_minimal P hP hPA) hbad.not_comm hbad.2.2.2.2 _ hd'
    refine ⟨m, hm, fun x hx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hx
    have h1 := (QuotientGroup.eq_one_iff _).2 (mem_G1.1 hh A B hbad a ha)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    have h2 : (h : G ⧸ B) * a * (h : G ⧸ B)⁻¹ = a := mul_inv_eq_one.1 h1
    have h3 : ((d * h : G) : G ⧸ B) * (a : G ⧸ B) * ((d * h : G) : G ⧸ B)⁻¹ =
        (d : G ⧸ B) * (a : G ⧸ B) * (d : G ⧸ B)⁻¹ := by
      rw [QuotientGroup.mk_mul]
      calc _ = (d : G ⧸ B) * ((h : G ⧸ B) * a * (h : G ⧸ B)⁻¹) * (d : G ⧸ B)⁻¹ := by group
        _ = _ := by rw [h2]
    exact h3.trans (hact _ (Subgroup.mem_map_of_mem _ ha))
  have hDn : (K ⊓ (derivedSeries G ℓ ⊔ G1 G)).Normal := inferInstance
  have hEn : (K ⊓ G1 G).Normal := inferInstance
  haveI : ((K ⊓ (derivedSeries G ℓ ⊔ G1 G)).map (QuotientGroup.mk' (K ⊓ G1 G))).Normal :=
    Subgroup.Normal.map hDn _ (QuotientGroup.mk'_surjective _)
  refine badProd_of_local _ ?_
  intro Y hYn hYX hY0
  haveI := hYn
  obtain ⟨N₀, hN₀n, hN₀Y, hN₀0, hN₀min⟩ := exists_minimal_normal Y hY0
  haveI := hN₀n
  have hlift : ∀ y ∈ N₀, ∃ g ∈ K ⊓ (derivedSeries G ℓ ⊔ G1 G),
      QuotientGroup.mk' (K ⊓ G1 G) g = y := fun y hy =>
    Subgroup.mem_map.1 (hYX (hN₀Y hy))
  obtain ⟨⟨y, hy⟩, hy1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hN₀0
  obtain ⟨g, hgD, hgy⟩ := hlift y hy
  have hgy1 : ((g : G) : G ⧸ (K ⊓ G1 G)) ≠ 1 := by
    intro h; apply hy1; apply Subtype.ext
    exact hgy.symm.trans h
  have hg1 : g ∉ G1 G := fun h =>
    hgy1 ((QuotientGroup.eq_one_iff g).2 ⟨hgD.1, h⟩)
  have hbadex : ∃ (A B : Subgroup G) (_ : B.Normal), IsBadFactor A B ∧
      ∃ a ∈ A, g * a * g⁻¹ * a⁻¹ ∉ B := by
    by_contra hcon
    apply hg1
    rw [mem_G1]
    intro A B _ hb a ha
    by_contra hna
    exact hcon ⟨A, B, inferInstance, hb, a, ha, hna⟩
  obtain ⟨A, B, hBn, hbad, a, ha, hna⟩ := hbadex
  have hE : ∀ e ∈ K ⊓ G1 G, ∀ a ∈ A, e * a * e⁻¹ * a⁻¹ ∈ B := fun e he a ha =>
    mem_G1.1 he.2 A B hbad a ha
  have hInn : ∀ y ∈ N₀, ∃ g : G, (g : G ⧸ (K ⊓ G1 G)) = y ∧ ∃ m ∈ A.map (QuotientGroup.mk' B),
      ∀ x ∈ A.map (QuotientGroup.mk' B), (g : G ⧸ B) * x * (g : G ⧸ B)⁻¹ = m * x * m⁻¹ := by
    intro y hy
    obtain ⟨g, hgD, hgy⟩ := hlift y hy
    exact ⟨g, hgy, innG A B hbad g hgD.2⟩
  obtain ⟨φ, hφ⟩ := exists_equivariant_iso hbad (K ⊓ G1 G) hE N₀ hN₀min hInn
    ⟨g, by rw [show ((g : G) : G ⧸ (K ⊓ G1 G)) = y from hgy]; exact hy, a, ha, hna⟩
  refine ⟨N₀, hN₀n, hN₀Y, hN₀0, hN₀min, ?_, ?_, ?_⟩
  · intro hc
    apply hbad.not_comm
    refine isMulCommutative_iff.2 fun u v => ?_
    have := isMulCommutative_iff.1 hc (φ.symm u) (φ.symm v)
    simpa using congrArg φ this
  · exact not_nonabBig_transport (QuotientGroup.mk' (K ⊓ G1 G)) (QuotientGroup.mk' B)
      (QuotientGroup.mk'_surjective _) N₀ _ φ hφ hbad.2.2.2.2
  · intro x hx
    obtain ⟨g, hgD, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨m', hm', hact⟩ := innG A B hbad g hgD.2
    refine ⟨((φ.symm ⟨m', hm'⟩ : N₀) : G ⧸ (K ⊓ G1 G)), (φ.symm ⟨m', hm'⟩).2, fun y hy => ?_⟩
    have hn : QuotientGroup.mk' (K ⊓ G1 G) g * y * (QuotientGroup.mk' (K ⊓ G1 G) g)⁻¹ ∈ N₀ :=
      hN₀n.conj_mem y hy _
    have key : φ ⟨_, hn⟩ = φ (φ.symm ⟨m', hm'⟩ * ⟨y, hy⟩ * (φ.symm ⟨m', hm'⟩)⁻¹) := by
      apply Subtype.ext
      rw [hφ g ⟨y, hy⟩ hn, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
      exact hact _ (φ ⟨y, hy⟩).2
    exact congrArg Subtype.val (φ.injective key)

end NikolovSegal.RelComm
