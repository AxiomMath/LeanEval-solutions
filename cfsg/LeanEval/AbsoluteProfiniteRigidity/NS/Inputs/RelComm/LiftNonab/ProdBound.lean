module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Setup
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Coords
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.CoordSetup
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.ProdArith
public import Mathlib.Algebra.Group.Subgroup.Finite

/-! # The bound for supplements of product type (NS07 Lemma `subdirect`, end of Prop 5.1(ii))

For `M` of product type with `M ⊔ N = ⊤` and `y' ∈ M`: `|C_N(y')| · |[y', N] ∩ M| ≤
|N| · [G:M]^{-m/(2n)}` where `m` is the number of factors `T i` moved by conjugation by `y'`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G] [Finite G] {N : Subgroup G} {n : ℕ} {T : Fin n → Subgroup G}

theorem map_conj_inv_eq_self {H : Subgroup G} {g : G} (h : H.map (MulAut.conj g).toMonoidHom = H) :
    H.map (MulAut.conj g⁻¹).toMonoidHom = H := by
  conv_lhs => rw [← h]
  rw [Subgroup.map_map]
  convert Subgroup.map_id H
  ext x
  simp [MulAut.conj_apply]
  group

theorem NonabSetup.card_inf_eq (hS : NonabSetup N T) (M : Subgroup G) (hMN : M ⊔ N = ⊤)
    (i j : Fin n) : Nat.card ↥(M ⊓ T i) = Nat.card ↥(M ⊓ T j) := by
  haveI := hS.normal
  obtain ⟨x, hx⟩ := hS.exists_conj_eq i j
  have hxG : x ∈ M ⊔ N := by rw [hMN]; trivial
  obtain ⟨m, hm, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hxG
  have key : ∀ t ∈ T i, (m * k) * t * (m * k)⁻¹ ∈ T j := by
    intro t ht
    rw [← hx]
    exact ⟨t, ht, by simp [MulAut.conj_apply]; group⟩
  have hfwd : ∀ t ∈ T i, m * t * m⁻¹ ∈ T j := by
    intro t ht
    have h1 := key (k⁻¹ * t * k) ((hS.mem_conj_T_iff (inv_mem hk) i t).2 ht |> fun h => by
      simpa using h)
    have : m * k * (k⁻¹ * t * k) * (m * k)⁻¹ = m * t * m⁻¹ := by group
    rwa [this] at h1
  have hbwd : ∀ g' ∈ T j, m⁻¹ * g' * m ∈ T i := by
    intro g' hg'
    rw [← hx] at hg'
    obtain ⟨t, ht, rfl⟩ := hg'
    have : m⁻¹ * (MulAut.conj (m * k)).toMonoidHom t * m = k * t * k⁻¹ := by
      simp [MulAut.conj_apply]; group
    rw [this]
    exact (hS.mem_conj_T_iff hk i t).2 ht
  exact Nat.card_congr
    { toFun := fun g => ⟨m * g.1 * m⁻¹, M.mul_mem (M.mul_mem hm g.2.1) (M.inv_mem hm),
        hfwd _ g.2.2⟩
      invFun := fun g => ⟨m⁻¹ * g.1 * m, M.mul_mem (M.mul_mem (M.inv_mem hm) g.2.1) hm,
        hbwd _ g.2.2⟩
      left_inv := fun g => Subtype.ext (by simp [mul_assoc])
      right_inv := fun g => Subtype.ext (by simp [mul_assoc]) }

theorem NonabSetup.prod_bound (hS : NonabSetup N T) (M : Subgroup G) (hMN : M ⊔ N = ⊤)
    (hprod : IsProdType N T M) (y' : G) (hy' : y' ∈ M) :
    ((Nat.card {c : N // (c : G) * y' = y' * (c : G)} *
      Nat.card {z : G // (∃ k : N, z = ((k : G))⁻¹ * y'⁻¹ * (k : G) * y') ∧ z ∈ M} : ℕ) : ℝ) ≤
    (Nat.card N : ℝ) * (M.index : ℝ) ^ (-((Nat.card
      {i : Fin n // (T i).map (MulAut.conj y').toMonoidHom ≠ T i} : ℝ) / (2 * n))) := by
  classical
  haveI := hS.normal
  have hn : 0 < n := by have := hS.three_le; omega
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨Ψ, hΨ⟩ := hS.exists_coord i0
  let φe : N ≃* N := MulAut.conjNormal y'⁻¹
  have hφe : ∀ k : N, ((φe k : N) : G) = y'⁻¹ * k * y' := by
    intro k; simp [φe, MulAut.conjNormal_val]
  choose τf hτf using fun i => hS.perm y'⁻¹ i
  have hτmem : ∀ i g, g ∈ T i → y'⁻¹ * g * y' ∈ T (τf i) := by
    intro i g hg
    rw [← hτf i]
    exact ⟨g, hg, by simp [MulAut.conj_apply]⟩
  have hτinj : Function.Injective τf := by
    intro i j h
    apply hS.t_injective
    have h1 := hτf i
    have h2 := hτf j
    rw [h] at h1
    exact Subgroup.map_injective (MulAut.conj y'⁻¹).injective (h1.trans h2.symm)
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τf (Finite.injective_iff_bijective.1 hτinj)
  have hτ : ∀ i, τ i = τf i := fun i => rfl
  let ψ : (Fin n → T i0) ≃* (Fin n → T i0) := Ψ.symm.trans (φe.trans Ψ)
  have hψ : ∀ i a, ∃ a', ψ (Pi.mulSingle i a) = Pi.mulSingle (τ i) a' := by
    intro i a
    have h1 : ((Ψ.symm (Pi.mulSingle i a) : N) : G) ∈ T i := (hΨ i _).2 ⟨a, by simp⟩
    have h2 : ((φe (Ψ.symm (Pi.mulSingle i a)) : N) : G) ∈ T (τ i) := by
      rw [hφe, hτ]; exact hτmem i _ h1
    obtain ⟨a', ha'⟩ := (hΨ (τ i) _).1 h2
    exact ⟨a', ha'⟩
  obtain ⟨c, hc⟩ := exists_monoAct_of_perm ψ τ hψ
  have hφ : ∀ k : N, Ψ (φe k) = monoAct τ⁻¹ c (Ψ k) := by
    intro k; rw [← hc]; simp [ψ]
  let B : Fin n → Subgroup (T i0) := fun s =>
    (M.subgroupOf N).comap
      ((Ψ.symm.toMonoidHom).comp (MonoidHom.mulSingle (fun _ : Fin n => T i0) s))
  have hB : ∀ s a, a ∈ B s ↔ ((Ψ.symm (Pi.mulSingle s a) : N) : G) ∈ M := fun s a => Iff.rfl
  have hBcard : ∀ s, Nat.card (B s) = Nat.card ↥(M ⊓ T s) := by
    intro s
    refine Nat.card_congr (Equiv.ofBijective
      (fun a => ⟨((Ψ.symm (Pi.mulSingle s a.1) : N) : G), (hB s a.1).1 a.2,
        (hΨ s _).2 ⟨a.1, by simp⟩⟩) ⟨?_, ?_⟩)
    · intro a a' h
      have h0 : (Ψ.symm (Pi.mulSingle s a.1)).1 = (Ψ.symm (Pi.mulSingle s a'.1)).1 :=
        congrArg (fun z : ↥(M ⊓ T s) => (z : G)) h
      have h1 : Ψ.symm (Pi.mulSingle s a.1) = Ψ.symm (Pi.mulSingle s a'.1) := Subtype.ext h0
      exact Subtype.ext (Pi.mulSingle_injective s (Ψ.symm.injective h1))
    · rintro ⟨g, hgM, hgT⟩
      have gN : g ∈ N := hS.le s hgT
      obtain ⟨a, ha⟩ := (hΨ s ⟨g, gN⟩).1 hgT
      have hsym : Ψ.symm (Pi.mulSingle s a) = ⟨g, gN⟩ := by
        rw [← ha]; simp
      refine ⟨⟨a, (hB s a).2 (by rw [hsym]; exact hgM)⟩, Subtype.ext ?_⟩
      show ((Ψ.symm (Pi.mulSingle s a) : N) : G) = g
      rw [hsym]
  set b := Nat.card (B i0) with hbdef
  have hb : ∀ s, Nat.card (B s) = b := fun s => by
    rw [hBcard, hbdef, hBcard]; exact hS.card_inf_eq M hMN s i0
  have hBinv : ∀ s, ∀ x ∈ B (τ⁻¹ s), c s x ∈ B s := by
    intro s x hx
    have hk := hφ (Ψ.symm (Pi.mulSingle (τ⁻¹ s) x))
    rw [MulEquiv.apply_symm_apply] at hk
    have hmono : monoAct τ⁻¹ c (Pi.mulSingle (τ⁻¹ s) x) = Pi.mulSingle s (c s x) := by
      funext s'
      by_cases h : s' = s
      · subst h; simp [monoAct]
      · have h2 : (Equiv.symm τ) s' ≠ (Equiv.symm τ) s := fun h' => h (τ.symm.injective h')
        simp [monoAct, Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h2]
    rw [hmono] at hk
    rw [hB]
    have : Ψ.symm (Pi.mulSingle s (c s x)) = φe (Ψ.symm (Pi.mulSingle (τ⁻¹ s) x)) := by
      rw [MulEquiv.symm_apply_eq]; exact hk.symm
    rw [this, hφe]
    exact M.mul_mem (M.mul_mem (M.inv_mem hy') ((hB _ _).1 hx)) hy'
  have hD : ∀ w ∈ {w : N | (w : G) ∈ M}, ∀ s, Ψ w s ∈ B s := by
    intro w hw s
    have hwMN : (w : G) ∈ M ⊓ N := ⟨hw, w.2⟩
    have hwK : (w : G) ∈ ⨆ i, M ⊓ T i := hprod ▸ hwMN
    have hle : (⨆ i, M ⊓ T i) ≤ ((Subgroup.pi Set.univ B).comap Ψ.toMonoidHom).map N.subtype := by
      refine iSup_le fun i g hg => ?_
      have gN : g ∈ N := hS.le i hg.2
      obtain ⟨a, ha⟩ := (hΨ i ⟨g, gN⟩).1 hg.2
      refine ⟨⟨g, gN⟩, ?_, rfl⟩
      show Ψ.toMonoidHom ⟨g, gN⟩ ∈ Subgroup.pi Set.univ B
      refine (Subgroup.mem_pi _).2 ?_
      intro s' _
      show Ψ ⟨g, gN⟩ s' ∈ B s'
      rw [ha]
      by_cases h : s' = i
      · subst h
        rw [Pi.mulSingle_eq_same, hB]
        have hsym : Ψ.symm (Pi.mulSingle s' a) = ⟨g, gN⟩ := by rw [← ha]; simp
        rw [hsym]; exact hg.1
      · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _
    obtain ⟨w', hw', hww⟩ := hle hwK
    have : w' = w := Subtype.ext hww
    subst this
    exact ((Subgroup.mem_pi _).1 hw') s (Set.mem_univ _)
  -- the transported bound
  have hmain := card_fix_comm_le_of_equiv Ψ (fun k => φe k) τ⁻¹ c hφ {w : N | (w : G) ∈ M} B b hb
    hBinv hD
  set p := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ⁻¹)) with hp
  have hcyc := two_mul_card_cycles_add_le τ⁻¹
  set m := Nat.card {i : Fin n // (T i).map (MulAut.conj y').toMonoidHom ≠ T i} with hm
  have hmeq : m = Nat.card {s : Fin n // τ⁻¹ s ≠ s} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
    have h1 : τ⁻¹ s = s ↔ τf s = s := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact eq_comm
    have h2 : τf s = s ↔ (T s).map (MulAut.conj y'⁻¹).toMonoidHom = T s := by
      constructor
      · intro h; rw [hτf s, h]
      · intro h; apply hS.t_injective; rw [← hτf s, h]
    have h3 : (T s).map (MulAut.conj y'⁻¹).toMonoidHom = T s ↔
        (T s).map (MulAut.conj y').toMonoidHom = T s :=
      ⟨fun h => by simpa using map_conj_inv_eq_self (g := y'⁻¹) h, map_conj_inv_eq_self⟩
    rw [ne_eq, ne_eq, not_iff_not]
    exact (h3.symm.trans h2.symm).trans h1.symm
  rw [← hmeq] at hcyc
  have hNcard : Nat.card N = Nat.card (T i0) ^ n := by
    rw [Nat.card_congr Ψ.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n),
      Fintype.card_fin]
  have hDindex := card_mul_index_subgroupOf M N hMN
  have hDlow : b ^ n ≤ Nat.card (M.subgroupOf N) := by
    have hpi : Subgroup.pi Set.univ B ≤ (M.subgroupOf N).comap Ψ.symm.toMonoidHom := by
      rw [Subgroup.pi_le_iff]
      intro i
      rintro _ ⟨a, ha, rfl⟩
      exact (hB i a).1 ha
    let F : (∀ s, B s) → M.subgroupOf N := fun f =>
      ⟨Ψ.symm (fun s => (f s : T i0)), hpi ((Subgroup.mem_pi _).2 fun s _ => (f s).2)⟩
    have hF : Function.Injective F := by
      intro f g h
      have := Ψ.symm.injective (congrArg Subtype.val h)
      funext s
      exact Subtype.ext (congrFun this s)
    have := Nat.card_le_card_of_injective F hF
    rw [Nat.card_pi] at this
    simpa [hb] using this
  have hbu : b ≤ Nat.card (T i0) := Subgroup.card_le_card_group (B i0)
  have hb1 : 1 ≤ b := Nat.card_pos
  have hidx1 : 1 ≤ M.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hidx : M.index * b ^ n ≤ Nat.card (T i0) ^ n := by
    rw [← hNcard, ← hDindex, mul_comm]
    exact Nat.mul_le_mul_right _ hDlow
  have hL1 : Nat.card {c : N // (c : G) * y' = y' * (c : G)} =
      Nat.card {c : N // φe c = c} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
    rw [Subtype.ext_iff, hφe, mul_assoc, inv_mul_eq_iff_eq_mul]
  have hL2 : Nat.card {z : G // (∃ k : N, z = ((k : G))⁻¹ * y'⁻¹ * (k : G) * y') ∧ z ∈ M} ≤
      Nat.card {w : N // (∃ k, w = k⁻¹ * φe k) ∧ w ∈ {w : N | (w : G) ∈ M}} := by
    have hz : ∀ z : {z : G // (∃ k : N, z = ((k : G))⁻¹ * y'⁻¹ * (k : G) * y') ∧ z ∈ M},
        z.1 ∈ N := by
      rintro ⟨z, ⟨k, rfl⟩, -⟩
      have := N.mul_mem (N.inv_mem k.2) (φe k).2
      rw [hφe] at this
      simpa [mul_assoc] using this
    refine Nat.card_le_card_of_injective (fun z => ⟨⟨z.1, hz z⟩, ?_, z.2.2⟩) ?_
    · obtain ⟨z, ⟨k, hk⟩, -⟩ := z
      refine ⟨k, Subtype.ext ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hφe, hk]
      simp [mul_assoc]
    · intro z z' h
      exact Subtype.ext (congrArg (fun w : {w : N // _} => (w.1 : G)) h)
  have hR : Nat.card {c : N // (c : G) * y' = y' * (c : G)} *
      Nat.card {z : G // (∃ k : N, z = ((k : G))⁻¹ * y'⁻¹ * (k : G) * y') ∧ z ∈ M} ≤
      Nat.card (T i0) ^ p * b ^ (n - p) := by
    rw [hL1]
    exact le_trans (Nat.mul_le_mul_left _ hL2) (by simpa [Fintype.card_fin] using hmain)
  have := arith_bound (Nat.card (T i0)) b n p m M.index _ hb1 hbu
    (by rw [Fintype.card_fin] at hcyc; exact hcyc) hn hidx1 hidx hR
  rw [hNcard]
  exact_mod_cast this

theorem map_conj_mul_eq (H : Subgroup G) (a b : G) :
    H.map (MulAut.conj (a * b)).toMonoidHom =
      (H.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem map_conj_one_pb (H : Subgroup G) : H.map (MulAut.conj (1 : G)).toMonoidHom = H := by
  convert Subgroup.map_id H
  ext x
  simp [MulAut.conj_apply]

/-- Conjugating `y` by an element of `N` does not change which factors it moves. -/
theorem NonabSetup.moved_conj_iff (hS : NonabSetup N T) {g : G} (hg : g ∈ N) (y : G) (i : Fin n) :
    (T i).map (MulAut.conj (g⁻¹ * y * g)).toMonoidHom ≠ T i ↔
      (T i).map (MulAut.conj y).toMonoidHom ≠ T i := by
  have h1 : (T i).map (MulAut.conj (g⁻¹ * y * g)).toMonoidHom =
      ((T i).map (MulAut.conj y).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom := by
    rw [map_conj_mul_eq, map_conj_mul_eq, hS.map_conj_T hg]
  rw [h1]
  constructor
  · intro h h'
    apply h
    rw [h']; exact hS.map_conj_T (inv_mem hg) i
  · intro h h'
    apply h
    have := congrArg (fun H : Subgroup G => H.map (MulAut.conj g).toMonoidHom) h'
    rw [← map_conj_mul_eq, mul_inv_cancel, map_conj_one_pb] at this
    rw [this]; exact hS.map_conj_T hg i

theorem card_cent_conj (N : Subgroup G) [N.Normal] (y : G) (b : N) :
    Nat.card {c : N // (c : G) * y = y * (c : G)} =
      Nat.card {c : N // (c : G) * ((b : G)⁻¹ * y * b) = ((b : G)⁻¹ * y * b) * (c : G)} := by
  refine Nat.card_congr (Equiv.subtypeEquiv
    ⟨fun c => b⁻¹ * c * b, fun c => b * c * b⁻¹, fun c => by group, fun c => by group⟩ fun c => ?_)
  have e1 : (((b⁻¹ * c * b : N) : G)) * ((b : G)⁻¹ * y * b) = (b : G)⁻¹ * ((c : G) * y) * b := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  have e2 : ((b : G)⁻¹ * y * b) * (((b⁻¹ * c * b : N) : G)) = (b : G)⁻¹ * (y * (c : G)) * b := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  show _ ↔ ((b⁻¹ * c * b : N) : G) * ((b : G)⁻¹ * y * b) = ((b : G)⁻¹ * y * b) * ((b⁻¹ * c * b : N) : G)
  rw [e1, e2]; simp

end NikolovSegal.RelComm
