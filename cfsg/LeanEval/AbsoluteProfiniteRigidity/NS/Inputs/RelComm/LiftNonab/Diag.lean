module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Setup
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.DiagPi
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.OnanScott

/-! # Diagonal-type supplements: structure of `D = N ⊓ M`

For `M` a coatom with `M ⊔ N = ⊤` which is not of product type: `D = N ⊓ M` is subdirect in
`N = ∏ T i`, `M = N_G(D)`, the action of `M` on the factors equals that of `G` (transitive), and
the canonical relation `RelD` is determined by its class of `0`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G] [Finite G] {N : Subgroup G} {n : ℕ} {T : Fin n → Subgroup G}

/-- `NonabSetup` gives a `ProdSetup`. -/
def NonabSetup.prodSetup (hS : NonabSetup N T) : ProdSetup N T :=
  ⟨hS.le, hS.comm, hS.iSup_eq, hS.card_eq⟩

/-- `G` permutes the factors transitively. -/
theorem NonabSetup.exists_conj_eq_d (hS : NonabSetup N T) (i j : Fin n) :
    ∃ g : G, (T i).map (MulAut.conj g).toMonoidHom = T j := by
  haveI := hS.normal
  let O : Set (Fin n) := {j | ∃ g : G, (T i).map (MulAut.conj g).toMonoidHom = T j}
  let J : Subgroup G := ⨆ k : O, T k
  have hiO : i ∈ O := ⟨1, by simpa using map_conj_one (T i)⟩
  have hJN : J ≤ N := iSup_le fun k => hS.le k
  have hJn : J.Normal := by
    refine ⟨fun x hx g => ?_⟩
    refine Subgroup.iSup_induction (fun k : O => T k) (C := fun x => g * x * g⁻¹ ∈ J) hx
      ?_ ?_ ?_
    · rintro ⟨k, g₀, hk⟩ y hy
      obtain ⟨k', hk'⟩ := hS.perm g k
      have hk'O : k' ∈ O := ⟨g * g₀, by
        rw [← map_conj_map, hk, hk']⟩
      have : g * y * g⁻¹ ∈ T k' := by
        rw [← hk']; exact ⟨y, hy, by simp [MulAut.conj_apply]⟩
      exact Subgroup.mem_iSup_of_mem (⟨k', hk'O⟩ : O) this
    · simp
    · intro x y hx hy
      have := mul_mem hx hy
      convert this using 1
      group
  have hJ : J = N := by
    rcases hS.minimal J hJn hJN with h | h
    · exfalso
      have : T i ≤ J := le_iSup (fun k : O => T k) (⟨i, hiO⟩ : O)
      exact ne_bot_of_nonab (hS.nonab_factor i) (le_bot_iff.1 (h ▸ this))
    · exact h
  by_contra hcon
  push Not at hcon
  have hjO : j ∉ O := fun h => hcon h.choose h.choose_spec
  apply hS.nonab_factor j
  refine isMulCommutative_iff.2 fun a b => Subtype.ext ?_
  have hb : (b : G) ∈ J := hJ ▸ hS.le j b.2
  refine comm_iSup_right (fun k : O => T k) a (fun k y hy => ?_) b hb
  exact hS.comm j k (fun h => hjO (h ▸ k.2)) a a.2 y hy

/-- The permutation of the factors induced by `g`. -/
noncomputable def NonabSetup.act (hS : NonabSetup N T) (g : G) (i : Fin n) : Fin n :=
  Classical.choose (hS.perm g i)

theorem NonabSetup.map_act (hS : NonabSetup N T) (g : G) (i : Fin n) :
    (T i).map (MulAut.conj g).toMonoidHom = T (hS.act g i) :=
  Classical.choose_spec (hS.perm g i)

theorem NonabSetup.act_eq_of_map (hS : NonabSetup N T) {g : G} {i j : Fin n}
    (h : (T i).map (MulAut.conj g).toMonoidHom = T j) : hS.act g i = j :=
  hS.t_injective ((hS.map_act g i).symm.trans h)

theorem NonabSetup.act_mul_of_mem (hS : NonabSetup N T) {m a : G} (ha : a ∈ N) (i : Fin n) :
    hS.act (m * a) i = hS.act m i := by
  apply hS.act_eq_of_map
  rw [← map_conj_map, hS.prodSetup.map_conj_of_mem ha, hS.map_act]

theorem NonabSetup.exists_mem_act (hS : NonabSetup N T) {M : Subgroup G} (hMN : M ⊔ N = ⊤)
    (g : G) : ∃ m ∈ M, ∀ i, hS.act m i = hS.act g i := by
  haveI := hS.normal
  have : g ∈ M ⊔ N := hMN ▸ Subgroup.mem_top g
  obtain ⟨m, hm, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 this
  exact ⟨m, hm, fun i => (hS.act_mul_of_mem ha i).symm⟩

theorem NonabSetup.exists_mem_act_eq (hS : NonabSetup N T) {M : Subgroup G} (hMN : M ⊔ N = ⊤)
    (i j : Fin n) : ∃ m ∈ M, hS.act m i = j := by
  obtain ⟨g, hg⟩ := hS.exists_conj_eq_d i j
  obtain ⟨m, hm, h⟩ := hS.exists_mem_act hMN g
  exact ⟨m, hm, (h i).trans (hS.act_eq_of_map hg)⟩

theorem map_conj_inv_of_map_eq {A B : Subgroup G} {m : G}
    (h : A.map (MulAut.conj m).toMonoidHom = B) :
    B.map (MulAut.conj m⁻¹).toMonoidHom = A := by
  rw [← h, map_conj_map, inv_mul_cancel, map_conj_one]

/-- The relation `RelD` is determined by the class of a base point, via the action of `G`. -/
theorem NonabSetup.relD_iff (hS : NonabSetup N T) (M : Subgroup G) (hMN : M ⊔ N = ⊤)
    (i0 i j : Fin n) :
    RelD hS.prodSetup (N ⊓ M) i j ↔
      ∀ g : G, hS.act g i = i0 → RelD hS.prodSetup (N ⊓ M) i0 (hS.act g j) := by
  haveI := hS.normal
  have hT := hS.t_injective
  constructor
  · intro h g hg
    obtain ⟨m, hm, hmg⟩ := hS.exists_mem_act hMN g
    refine RelD.conj hS.prodSetup hT hm (fun l => ⟨_, hS.map_act m l⟩) (i := i) (j := i0)
      (i' := j) (j' := hS.act g j) ?_ ?_ h
    · rw [hS.map_act m i, hmg, hg]
    · rw [hS.map_act m j, hmg]
  · intro h
    obtain ⟨m, hm, hmi⟩ := hS.exists_mem_act_eq hMN i i0
    have h1 := h m hmi
    have e1 := hS.map_act m i
    have e2 := hS.map_act m j
    rw [hmi] at e1
    exact RelD.conj hS.prodSetup hT (M.inv_mem hm) (fun l => ⟨_, hS.map_act m⁻¹ l⟩)
      (map_conj_inv_of_map_eq e1) (map_conj_inv_of_map_eq e2) h1


section Struct

variable (hS : NonabSetup N T) {M : Subgroup G} (hM : IsCoatom M) (hMN : M ⊔ N = ⊤)

include hM hMN in
theorem not_le_of_coatom_sup : ¬ N ≤ M := fun h => hM.1 (by
  rw [← hMN, sup_eq_left.2 h])

include hS hM hMN in
/-- `D = N ⊓ M` projects onto every factor unless `M` is of product type. -/
theorem NonabSetup.dsub_subdir (hprod : ¬ IsProdType N T M) :
    ∀ i (t : T i), ∃ z ∈ Dsub hS.prodSetup (N ⊓ M), z i = t := by
  haveI := hS.normal
  have hNK := not_le_of_coatom_sup hM hMN
  have hT := hS.t_injective
  have hle : (⨆ i, M ⊓ T i) ≤ M ⊓ N := iSup_le fun c => inf_le_inf_left M (hS.le c)
  have hH : N ⊓ M ≠ ⊥ := by
    intro h
    apply hprod
    rw [inf_comm] at h
    exact le_antisymm (by rw [h]; exact bot_le) hle
  rcases projP_cases hS.prodSetup hT hM hNK hS.minimal hH hS.perm with hp | hsd
  · exfalso
    apply hprod
    refine le_antisymm ?_ hle
    intro h hh
    set x := hS.prodSetup.equiv.symm ⟨h, hh.2⟩ with hx
    have hxD : x ∈ Dsub hS.prodSetup (N ⊓ M) := by
      rw [mem_Dsub, hx, MulEquiv.apply_symm_apply]; exact ⟨hh.2, hh.1⟩
    have hmem : ∀ i, (x i : G) ∈ M ⊓ T i := by
      intro i
      have h1 : (Pi.mulSingle i (x i) : ∀ i, T i) ∈ projP (Dsub hS.prodSetup (N ⊓ M)) := by
        intro j _
        by_cases hji : j = i
        · subst hji
          exact ⟨x, hxD, by simp⟩
        · rw [Pi.mulSingle_eq_of_ne hji]; exact Subgroup.one_mem _
      have h2 := hp _ h1
      rw [mem_Dsub, hS.prodSetup.equiv_single] at h2
      exact ⟨h2.2, (x i).2⟩
    have := hS.prodSetup.mem_iSup (fun c => M ⊓ T c) x hmem
    simpa [hx] using this
  · exact hsd

include hS hM hMN in
/-- `M` is the normalizer of `D = N ⊓ M`. -/
theorem NonabSetup.normalizer_eq (hprod : ¬ IsProdType N T M) :
    Subgroup.normalizer ((N ⊓ M : Subgroup G) : Set G) = M := by
  haveI := hS.normal
  have hNK := not_le_of_coatom_sup hM hMN
  have hle : (⨆ i, M ⊓ T i) ≤ M ⊓ N := iSup_le fun c => inf_le_inf_left M (hS.le c)
  have hH : N ⊓ M ≠ ⊥ := by
    intro h
    apply hprod
    rw [inf_comm] at h
    exact le_antisymm (by rw [h]; exact bot_le) hle
  have hM' : M ≤ Subgroup.normalizer ((N ⊓ M : Subgroup G) : Set G) :=
    le_normalizer_of_inv (inf_kinv (K := M) (N := N) conj_mem_N)
  rcases hM'.eq_or_lt with h | h
  · exact h.symm
  · exfalso
    have hn : (N ⊓ M).Normal := Subgroup.normalizer_eq_top_iff.1 (hM.2 _ h)
    rcases hS.minimal _ hn inf_le_left with h0 | h0
    · exact hH h0
    · exact hNK (h0 ▸ inf_le_right)

include hS hMN in
theorem NonabSetup.relIndex_eq : (N ⊓ M).relIndex N = M.index := by
  haveI := hS.normal
  have h1 := Subgroup.relIndex_mul_index (inf_le_left : N ⊓ M ≤ N)
  have h2 := Subgroup.relIndex_mul_index (inf_le_right : N ⊓ M ≤ M)
  have h3 : (N ⊓ M).relIndex M = N.index := by
    rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_sup_right (H := M) (K := N), hMN,
      Subgroup.relIndex_top_right]
  rw [h3] at h2
  have hN : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hN) ?_
  rw [h1, ← h2, mul_comm]

include hS hMN in
/-- `[G : M] · |D| = |T|ⁿ`. -/
theorem NonabSetup.index_mul_card :
    M.index * Nat.card (Dsub hS.prodSetup (N ⊓ M)) = ∏ i, Nat.card (T i) := by
  have h := Subgroup.card_mul_index (Dsub hS.prodSetup (N ⊓ M))
  rw [Nat.card_pi] at h
  have hi : (Dsub hS.prodSetup (N ⊓ M)).index = M.index := by
    unfold Dsub
    rw [Subgroup.index_comap_of_surjective ((N ⊓ M).subgroupOf N) (f := hS.prodSetup.equiv.toMonoidHom)
      hS.prodSetup.equiv.surjective, ← hS.relIndex_eq hMN]
    rfl
  rw [hi] at h
  rw [← h, mul_comm]

theorem NonabSetup.act_injective (hS : NonabSetup N T) (g : G) {i j : Fin n}
    (h : hS.act g i = hS.act g j) : i = j :=
  (idx_iff hS.t_injective (hS.map_act g i) (hS.map_act g j)).2 h

theorem NonabSetup.relD_act [N.Normal] (hS : NonabSetup N T) {m : G} (hm : m ∈ M) {i j : Fin n}
    (h : RelD hS.prodSetup (N ⊓ M) i j) :
    RelD hS.prodSetup (N ⊓ M) (hS.act m i) (hS.act m j) :=
  RelD.conj hS.prodSetup hS.t_injective hm (fun l => ⟨_, hS.map_act m l⟩)
    (hS.map_act m i) (hS.map_act m j) h

omit [Finite G] in
theorem dsub_le_of_eq (P : ProdSetup N T) [Finite G] {H₁ H₂ : Subgroup G}
    (hH : H₁ ≤ N) (h : Dsub P H₁ = Dsub P H₂) : H₁ ≤ H₂ := by
  intro g hg
  have hx : P.equiv.symm ⟨g, hH hg⟩ ∈ Dsub P H₁ := by
    rw [mem_Dsub, MulEquiv.apply_symm_apply]; exact hg
  rw [h, mem_Dsub, MulEquiv.apply_symm_apply] at hx
  exact hx

include hS hM hMN in
/-- The diagonal description of `D = N ⊓ M` inside `∏ T i` (Scott's lemma). -/
theorem NonabSetup.diag_data (hprod : ¬ IsProdType N T M) :
    ∃ φ : ∀ i j, (piSetoid (Dsub hS.prodSetup (N ⊓ M))) i j → T i ≃* T j,
      IsDiag (piSetoid (Dsub hS.prodSetup (N ⊓ M))) φ (Dsub hS.prodSetup (N ⊓ M)) := by
  haveI := fun i => hS.simple i
  have hsd := hS.dsub_subdir hM hMN hprod
  obtain ⟨φ, hφ⟩ := subdirect_simple_eq_diag_canon (S := fun i => T i) hS.nonab_factor
    (Dsub hS.prodSetup (N ⊓ M)) (fun i t => by
      obtain ⟨z, hz, h⟩ := hsd i t
      exact ⟨⟨z, hz⟩, h⟩)
  exact ⟨φ, hφ⟩

include hS hM hMN in
theorem NonabSetup.exists_related (hprod : ¬ IsProdType N T M) (i : Fin n) :
    ∃ j, j ≠ i ∧ RelD hS.prodSetup (N ⊓ M) i j := by
  haveI := hS.normal
  obtain ⟨φ, hφ⟩ := hS.diag_data hM hMN hprod
  by_contra hno
  push Not at hno
  have hr : ∀ i' j', RelD hS.prodSetup (N ⊓ M) i' j' → i' = j' := by
    intro i' j' h
    by_contra hne
    obtain ⟨m, hm, hmi⟩ := hS.exists_mem_act_eq hMN i' i
    have h1 := hS.relD_act hm h
    rw [hmi] at h1
    exact hno _ (fun e => hne (hS.act_injective m (e.trans hmi.symm)).symm) h1
  have htop := hφ.eq_top (hS.dsub_subdir hM hMN hprod) hr
  apply not_le_of_coatom_sup hM hMN
  intro g hg
  have hx : hS.prodSetup.equiv.symm ⟨g, hg⟩ ∈ Dsub hS.prodSetup (N ⊓ M) := htop ▸ Subgroup.mem_top _
  rw [mem_Dsub, MulEquiv.apply_symm_apply] at hx
  exact hx.2

end Struct

end NikolovSegal.RelComm
