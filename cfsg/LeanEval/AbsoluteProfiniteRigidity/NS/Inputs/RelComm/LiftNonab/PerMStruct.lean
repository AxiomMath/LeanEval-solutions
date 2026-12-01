module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Blocks
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Scott
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Diag

/-! # Structure of `D = M ⊓ N` for `M` of diagonal type (NS07 §5, via Scott's lemma) -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

section PiPart

variable {n b : ℕ} {S : Fin n → Type u} [∀ i, Group (S i)]

/-- Elements of `∏ S i` supported on the block `β⁻¹ c`. -/
def suppSub (β : Fin n → Fin b) (c : Fin b) : Subgroup (∀ i, S i) :=
  Subgroup.pi {i | β i ≠ c} (fun _ => ⊥)

theorem mem_suppSub {β : Fin n → Fin b} {c : Fin b} {x : ∀ i, S i} :
    x ∈ suppSub β c ↔ ∀ i, β i ≠ c → x i = 1 := by
  simp [suppSub, Subgroup.mem_pi]

variable {r : Setoid (Fin n)} {φ : ∀ i j, r i j → S i ≃* S j} {D : Subgroup (∀ i, S i)}
  {β : Fin n → Fin b}

theorem IsDiag.card_inf_suppSub [∀ i, Finite (S i)] (hD : IsDiag r φ D) (hs : PiSubdir D)
    (hβ : ∀ i j, β i = β j ↔ r i j) (t0 : ℕ)
    (ht : ∀ i, Nat.card (S i) = t0) (c : Fin b) (i : Fin n) (hic : β i = c) :
    Nat.card ↥(D ⊓ suppSub β c) = t0 := by
  classical
  let f : ↥(D ⊓ suppSub β c) → S i := fun x => (x : ∀ i, S i) i
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Subtype.ext (funext fun j => ?_)
      by_cases hj : β j = c
      · have h : r i j := (hβ i j).1 (hic.trans hj.symm)
        rw [hD.apply x.2.1 h, hD.apply y.2.1 h]
        exact congrArg _ hxy
      · rw [mem_suppSub.1 x.2.2 j hj, mem_suppSub.1 y.2.2 j hj]
    · intro t
      let x : ∀ j, S j := fun j =>
        if h : β j = c then φ i j ((hβ i j).1 (hic.trans h.symm)) t else 1
      have hxD : x ∈ D := by
        refine (hD x).2 fun j k hjk => ?_
        have hbjk := (hβ j k).2 hjk
        by_cases hj : β j = c
        · have hk : β k = c := hbjk.symm.trans hj
          simp only [x, dif_pos hj, dif_pos hk]
          exact (hD.cocycle hs _ _ _ t).symm
        · have hk : ¬ β k = c := fun h => hj (hbjk.trans h)
          simp [x, hj, hk]
      refine ⟨⟨x, hxD, mem_suppSub.2 fun j hj => by simp [x, hj]⟩, ?_⟩
      show x i = t
      simp only [x, dif_pos hic]
      exact hD.refl hs _ t
  rw [Nat.card_eq_of_bijective f hf, ht]

theorem IsDiag.le_iSup_inf_suppSub (hD : IsDiag r φ D) (hβ : ∀ i j, β i = β j ↔ r i j) :
    D ≤ ⨆ c, D ⊓ suppSub β c := by
  classical
  intro x hx
  let R : Finset (Fin b) → (∀ i, S i) := fun s j => if β j ∈ s then x j else 1
  have hR : ∀ s, R s ∈ D := by
    intro s
    refine (hD _).2 fun j k hjk => ?_
    have hx' := hD.apply hx hjk
    have hbjk : β j = β k := (hβ j k).2 hjk
    by_cases h : β j ∈ s
    · have h' : β k ∈ s := hbjk ▸ h
      simp only [R, if_pos h, if_pos h']
      exact hx'
    · have h' : β k ∉ s := hbjk ▸ h
      simp only [R, if_neg h, if_neg h']
      exact (map_one _).symm
  have key : ∀ s, R s ∈ ⨆ c, D ⊓ suppSub β c := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : R ∅ = 1 := by funext j; simp [R]
      rw [this]; exact one_mem _
    | insert c s hc ih =>
      have e : R (insert c s) = R s * R {c} := by
        funext j
        by_cases h1 : β j = c
        · rw [Pi.mul_apply]; simp [R, h1, hc]
        · rw [Pi.mul_apply]; simp [R, h1]
      rw [e]
      refine mul_mem ih (Subgroup.mem_iSup_of_mem c ⟨hR {c}, mem_suppSub.2 fun j hj => ?_⟩)
      simp [R, hj]
  have := key Finset.univ
  have e : R Finset.univ = x := by funext j; simp [R]
  rwa [e] at this

theorem IsDiag.card_eq_pow [∀ i, Finite (S i)] (hD : IsDiag r φ D) (hs : PiSubdir D)
    (hβ : ∀ i j, β i = β j ↔ r i j) (hsurj : Function.Surjective β) (t0 : ℕ)
    (ht : ∀ i, Nat.card (S i) = t0) : Nat.card D = t0 ^ b := by
  classical
  choose σ hσ using hsurj
  have hrσ : ∀ j, r (σ (β j)) j := fun j => (hβ _ _).1 (hσ (β j))
  let f : D → ∀ c, S (σ c) := fun x c => (x : ∀ i, S i) (σ c)
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Subtype.ext (funext fun j => ?_)
      have := congrFun hxy (β j)
      simp only [f] at this
      rw [hD.apply x.2 (hrσ j), hD.apply y.2 (hrσ j), this]
    · intro y
      let Xf : ∀ (j : Fin n) (c : Fin b), r (σ c) j → S j := fun j c hc => φ (σ c) j hc (y c)
      have Xcongr : ∀ j c c' (h : c = c') (hc : r (σ c) j) (hc' : r (σ c') j),
          Xf j c hc = Xf j c' hc' := by
        intro j c c' h; subst h; intro _ _; rfl
      let x : ∀ j, S j := fun j => Xf j (β j) (hrσ j)
      have hxD : x ∈ D := by
        refine (hD x).2 fun j k hjk => ?_
        have hbjk : β j = β k := (hβ j k).2 hjk
        have h1 : x k = Xf k (β j) ((hβ _ _).1 (hσ (β j)) |> fun h => r.trans' h hjk) :=
          Xcongr k _ _ hbjk.symm _ _
        rw [h1]
        exact (hD.cocycle hs (hrσ j) hjk _ (y (β j))).symm
      refine ⟨⟨x, hxD⟩, funext fun c => ?_⟩
      show x (σ c) = y c
      have : x (σ c) = Xf (σ c) c (r.refl' _) :=
        Xcongr _ _ _ (hσ c) _ _
      rw [this]
      exact hD.refl hs _ (y c)
  rw [Nat.card_eq_of_bijective f hf, Nat.card_pi]
  simp [ht]

theorem card_suppSub [∀ i, Finite (S i)] (t0 : ℕ) (ht : ∀ i, Nat.card (S i) = t0) (c : Fin b) :
    Nat.card (suppSub (S := S) β c) = t0 ^ Nat.card {i // β i = c} := by
  classical
  let f : suppSub (S := S) β c → ∀ i : {i // β i = c}, S i := fun x i => (x : ∀ i, S i) i
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Subtype.ext (funext fun j => ?_)
      by_cases hj : β j = c
      · exact congrFun hxy ⟨j, hj⟩
      · rw [mem_suppSub.1 x.2 j hj, mem_suppSub.1 y.2 j hj]
    · intro y
      refine ⟨⟨fun j => if h : β j = c then y ⟨j, h⟩ else 1, mem_suppSub.2 fun j hj => by simp [hj]⟩, ?_⟩
      funext i
      simp [f, i.2]
  rw [Nat.card_eq_of_bijective f hf, Nat.card_pi]
  simp [ht, Nat.card_eq_fintype_card]

/-- Every equivalence relation on `Fin n` is the kernel of a surjection onto some `Fin b`. -/
theorem exists_blockMap_of_setoid (r : Setoid (Fin n)) :
    ∃ (b : ℕ) (β : Fin n → Fin b), (∀ i j, β i = β j ↔ r i j) ∧ Function.Surjective β := by
  classical
  let e := (reps r).equivFin
  let β : Fin n → Fin (reps r).card := fun i => e ⟨setoidRep r i, mem_reps.2 (rep_rep r i)⟩
  refine ⟨_, β, fun i j => ?_, fun c => ?_⟩
  · simp only [β, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    constructor
    · intro h
      exact r.trans' (rep_rel r i) (h ▸ r.symm' (rep_rel r j))
    · exact rep_eq
  · refine ⟨(e.symm c).1, ?_⟩
    have h := mem_reps.1 (e.symm c).2
    have : (⟨setoidRep r (e.symm c).1, mem_reps.2 (rep_rep r _)⟩ : reps r) = e.symm c :=
      Subtype.ext h
    simp only [β, this, Equiv.apply_symm_apply]

end PiPart

section GroupPart

variable {G : Type u} [Group G] [Finite G] {N : Subgroup G} {n : ℕ} {T : Fin n → Subgroup G}

/-- The isomorphism `∏ T i → N ≤ G`, as a homomorphism into `G`. -/
noncomputable def NonabSetup.toG (hS : NonabSetup N T) : (∀ i, T i) →* G :=
  N.subtype.comp hS.prodSetup.equiv.toMonoidHom

theorem NonabSetup.toG_apply (hS : NonabSetup N T) (x : ∀ i, T i) :
    hS.toG x = ((hS.prodSetup.equiv x : N) : G) := rfl

theorem NonabSetup.toG_injective (hS : NonabSetup N T) : Function.Injective hS.toG :=
  fun _ _ h => hS.prodSetup.equiv.injective (Subtype.ext h)

theorem NonabSetup.toG_mem (hS : NonabSetup N T) (x : ∀ i, T i) : hS.toG x ∈ N :=
  (hS.prodSetup.equiv x).2

theorem NonabSetup.exists_toG (hS : NonabSetup N T) {g : G} (hg : g ∈ N) :
    ∃ x, hS.toG x = g :=
  ⟨hS.prodSetup.equiv.symm ⟨g, hg⟩, by simp [NonabSetup.toG_apply]⟩

theorem NonabSetup.equiv_symm_toG (hS : NonabSetup N T) (x : ∀ i, T i) :
    hS.prodSetup.equiv.symm ⟨hS.toG x, hS.toG_mem x⟩ = x := by
  rw [MulEquiv.symm_apply_eq]; rfl

theorem NonabSetup.mem_dsub_iff (hS : NonabSetup N T) (M : Subgroup G) (x : ∀ i, T i) :
    x ∈ Dsub hS.prodSetup (N ⊓ M) ↔ hS.toG x ∈ M := by
  rw [mem_Dsub]
  exact ⟨fun h => h.2, fun h => ⟨(hS.prodSetup.equiv x).2, h⟩⟩

theorem NonabSetup.map_dsub (hS : NonabSetup N T) (M : Subgroup G) :
    (Dsub hS.prodSetup (N ⊓ M)).map hS.toG = M ⊓ N := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(hS.mem_dsub_iff M x).1 hx, hS.toG_mem x⟩
  · rintro ⟨hgM, hgN⟩
    obtain ⟨x, rfl⟩ := hS.exists_toG hgN
    exact ⟨x, (hS.mem_dsub_iff M x).2 hgM, rfl⟩

theorem NonabSetup.map_suppSub (hS : NonabSetup N T) {b : ℕ} (β : Fin n → Fin b) (c : Fin b) :
    (suppSub (S := fun i => T i) β c).map hS.toG = blockSub T β c := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := hS.prodSetup.mem_iSup (fun i => ⨆ (_ : β i = c), T i) x (fun i => by
      by_cases h : β i = c
      · exact Subgroup.mem_iSup_of_mem h (x i).2
      · rw [mem_suppSub.1 hx i h]; exact one_mem _)
    exact this
  · intro hg
    have hgN : g ∈ N := by
      have : blockSub T β c ≤ N := iSup₂_le fun i _ => hS.le i
      exact this hg
    obtain ⟨x, rfl⟩ := hS.exists_toG hgN
    refine ⟨x, mem_suppSub.2 fun i hi => ?_, rfl⟩
    have hle : blockSub T β c ≤ ⨆ (j : Fin n) (_ : j ≠ i), T j :=
      iSup₂_le fun j hj => le_iSup₂_of_le j (fun h => hi (h ▸ hj)) le_rfl
    have := hS.prodSetup.crd_eq_one i ⟨hS.toG x, hgN⟩ (hle hg)
    have e : hS.prodSetup.equiv.symm ⟨hS.toG x, hgN⟩ = x := by
      rw [MulEquiv.symm_apply_eq]; rfl
    rw [e] at this
    exact Subtype.ext this

end GroupPart

/-- `M` coatom supplementing the minimal normal `N = ∏ T i`, not of product type.  Then either
`D = M ⊓ N` is a product of diagonals over `b ≥ 2` blocks of a `G`-invariant block system
(type 2), or `D` is a single diagonal (type 3: `D` projects isomorphically to each `T i`). -/
theorem exists_diag_structure {G : Type u} [Group G] [Finite G] {N : Subgroup G} {n : ℕ}
    {T : Fin n → Subgroup G} (hS : NonabSetup N T) (M : Subgroup G) (hM : IsCoatom M)
    (hMN : M ⊔ N = ⊤) (hprod : ¬ IsProdType N T M) :
    (∃ (b : ℕ) (β : Fin n → Fin b) (m k : ℕ), 2 ≤ b ∧ Function.Surjective β ∧
      BlockInvariant T β ∧ (∀ c, Nat.card (blockSub T β c) = m) ∧
      (∀ c, Nat.card ((M ⊓ N : Subgroup G) ⊓ blockSub T β c : Subgroup G) = k) ∧
      (M ⊓ N = ⨆ c, (M ⊓ N) ⊓ blockSub T β c) ∧
      Nat.card (M ⊓ N : Subgroup G) = k ^ b ∧ 0 < k ∧ k ≤ m) ∨
    ((∀ i, Nat.card (M ⊓ N : Subgroup G) = Nat.card (T i)) ∧
      ∀ i, (M ⊓ N) ⊓ (⨆ j, ⨆ (_ : j ≠ i), T j) = ⊥) := by
  classical
  haveI := hS.normal
  have hsd := hS.dsub_subdir hM hMN hprod
  obtain ⟨φ, hφ⟩ := hS.diag_data hM hMN hprod
  have hn : 0 < n := by have := hS.three_le; omega
  let i0 : Fin n := ⟨0, hn⟩
  have hcardT : ∀ i j, Nat.card (T i) = Nat.card (T j) := by
    intro i j
    obtain ⟨g, hg⟩ := hS.exists_conj_eq_d i j
    exact Nat.card_congr ((MulEquiv.subgroupMap (MulAut.conj g) (T i)).trans
      (MulEquiv.subgroupCongr hg)).toEquiv
  set t0 := Nat.card (T i0) with ht0
  have ht : ∀ i, Nat.card (T i) = t0 := fun i => hcardT i i0
  have ht0pos : 0 < t0 := Nat.card_pos
  set D' := Dsub hS.prodSetup (N ⊓ M) with hD'
  obtain ⟨b, β, hβ, hsurj⟩ := exists_blockMap_of_setoid (piSetoid D')
  have hcls : ∀ c c', Nat.card {i // β i = c} = Nat.card {i // β i = c'} := by
    have key : ∀ i i', Nat.card {k // β k = β i} ≤ Nat.card {k // β k = β i'} := by
      intro i i'
      obtain ⟨m, hm, hmi⟩ := hS.exists_mem_act_eq hMN i i'
      refine Nat.card_le_card_of_injective (fun k => ⟨hS.act m k.1, ?_⟩) ?_
      · have hik : RelD hS.prodSetup (N ⊓ M) i k.1 := (hβ _ _).1 k.2.symm
        have := hS.relD_act hm hik
        rw [hmi] at this
        exact ((hβ _ _).2 this).symm
      · intro k k' h
        exact Subtype.ext (hS.act_injective m (congrArg Subtype.val h))
    intro c c'
    obtain ⟨i, rfl⟩ := hsurj c
    obtain ⟨i', rfl⟩ := hsurj c'
    exact le_antisymm (key i i') (key i' i)
  have hinv : BlockInvariant T β := by
    intro x i i' j j' hii' hj hj'
    obtain ⟨m, hm, hmx⟩ := hS.exists_mem_act hMN x
    have h1 : hS.act x i = j := hS.act_eq_of_map hj
    have h2 : hS.act x i' = j' := hS.act_eq_of_map hj'
    have := hS.relD_act hm ((hβ i i').1 hii')
    rw [hmx, hmx, h1, h2] at this
    exact (hβ j j').2 this
  have hblock : ∀ c, Nat.card (blockSub T β c) = t0 ^ Nat.card {i // β i = c} := by
    intro c
    rw [← hS.map_suppSub β c, Subgroup.card_map_of_injective hS.toG_injective]
    exact card_suppSub t0 ht c
  have hpiece : ∀ c, Nat.card ((M ⊓ N : Subgroup G) ⊓ blockSub T β c : Subgroup G) = t0 := by
    intro c
    obtain ⟨i, hi⟩ := hsurj c
    have : (M ⊓ N : Subgroup G) ⊓ blockSub T β c =
        (D' ⊓ suppSub (S := fun i => T i) β c).map hS.toG := by
      rw [Subgroup.map_inf _ _ hS.toG hS.toG_injective, hD', hS.map_dsub, hS.map_suppSub]
    rw [this, Subgroup.card_map_of_injective hS.toG_injective]
    exact hφ.card_inf_suppSub hsd hβ t0 ht c i hi
  have hDeq : (M ⊓ N : Subgroup G) = ⨆ c, (M ⊓ N) ⊓ blockSub T β c := by
    have hD'sup : D' = ⨆ c, D' ⊓ suppSub (S := fun i => T i) β c :=
      le_antisymm (hφ.le_iSup_inf_suppSub hβ) (iSup_le fun c => inf_le_left)
    calc (M ⊓ N : Subgroup G) = D'.map hS.toG := (hS.map_dsub M).symm
      _ = (⨆ c, D' ⊓ suppSub (S := fun i => T i) β c).map hS.toG := by rw [← hD'sup]
      _ = ⨆ c, (D' ⊓ suppSub (S := fun i => T i) β c).map hS.toG := Subgroup.map_iSup _ _
      _ = _ := by
        refine iSup_congr fun c => ?_
        rw [Subgroup.map_inf _ _ hS.toG hS.toG_injective, hD', hS.map_dsub, hS.map_suppSub]
  have hcardD : Nat.card (M ⊓ N : Subgroup G) = t0 ^ b := by
    rw [← hS.map_dsub M, Subgroup.card_map_of_injective hS.toG_injective]
    exact hφ.card_eq_pow hsd hβ hsurj t0 ht
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact Fin.elim0 (β i0)
  by_cases hb2 : 2 ≤ b
  · left
    have hs0 : Nat.card {i // β i = β i0} ≠ 0 :=
      haveI : Nonempty {i // β i = β i0} := ⟨⟨i0, rfl⟩⟩
      Nat.card_pos.ne'
    exact ⟨b, β, t0 ^ Nat.card {i // β i = β i0}, t0, hb2, hsurj, hinv,
      fun c => (hblock c).trans (by rw [hcls c (β i0)]), hpiece, hDeq, hcardD, ht0pos,
      Nat.le_self_pow hs0 t0⟩
  · right
    have hb1 : b = 1 := by omega
    subst hb1
    refine ⟨fun i => by rw [hcardD, pow_one, ht], fun i => ?_⟩
    rw [eq_bot_iff]
    rintro g ⟨hgD, hgs⟩
    obtain ⟨x, rfl⟩ := hS.exists_toG hgD.2
    have hx : x ∈ D' := (hS.mem_dsub_iff M x).2 hgD.1
    have hxi : x i = 1 := by
      have := hS.prodSetup.crd_eq_one i ⟨hS.toG x, hgD.2⟩ hgs
      rw [hS.equiv_symm_toG] at this
      exact Subtype.ext this
    have hx1 : x = 1 := by
      funext j
      have hij : RelD hS.prodSetup (N ⊓ M) i j := (hβ i j).1 (Subsingleton.elim _ _)
      rw [hφ.apply hx hij, hxi, map_one]
      rfl
    rw [hx1, map_one]
    exact Subgroup.one_mem _

end NikolovSegal.RelComm
