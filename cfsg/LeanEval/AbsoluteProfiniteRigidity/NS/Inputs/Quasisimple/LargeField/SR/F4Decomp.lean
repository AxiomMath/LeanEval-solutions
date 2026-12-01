module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Iface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.LpCover
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import CFSG.LieType.Ree.LargeReeEightCollection
public import CFSG.LieType.Ree.FixedBruhatDecomposition
public import CFSG.LocalAnalysis.SectionRank.LargeRee.Torus

/-!
# Node `lf-SR-F4-decomp`: `²F₄(q)` is a bounded product of conjugates of its rank-one subgroups

Fixed Bruhat decomposition `g = u h n_w u' h'`; `U` is the product of the 8 positive blocks
(`bijOn_list_prod_largeReeBlockGroup`), each a conjugate of the `j`-th fixed orbit unipotent group;
`T = T₀T₁` (`exists_eq_reeTorus_mul`); `n_w` is an alternating word in the `n_j`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open Pointwise CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.LieType.Ree.LargeReeCover CFSG.SectionRank.LargeRee NikolovSegal.Quasisimple
  NikolovSegal.Quasisimple.LargeField

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- (U) every element of the unipotent radical is a product of 8 conjugates of orbit-unipotent
elements. -/
theorem f4_U_blocks : ∃ (g : Fin 8 → ReeTag.F4.reeGamma K a) (j : Fin 8 → Fin 2),
    ∀ u : ReeTag.F4.reeGamma K a, (u : ModGL ReeTag.F4.tag K) ∈ ReeTag.F4.reeFixedPosUnipotent K a →
      ∃ y : Fin 8 → ReeTag.F4.reeGamma K a, (∀ k, (y k : ModGL ReeTag.F4.tag K) ∈
        ReeTag.F4.reeFixedOrbitUnipotent K a (Fin.cast rfl (j k))) ∧
        u = prodFin fun k => g k * y k * (g k)⁻¹ := by
  have hw : ∀ k, ReeTag.F4.fixedRelElt (posWeyl k) ∈ ReeTag.F4.relWeylRee := fun k =>
    ReeTag.fixedRelElt_mem _
  have hn : ∀ k, canonicalRep (coxeterSystem ReeTag.F4.tag) K
      (ReeTag.F4.fixedRelElt (posWeyl k)) ∈ ReeTag.F4.reeGamma K a := fun k =>
    (ReeTag.canonicalRep_mem_reeFixedMonomial ReeTag.F4 K a (hw k)).2
  refine ⟨fun k => ⟨_, hn k⟩, fun k => Fin.cast rfl (posStd k), fun u hu => ?_⟩
  have hbij := ReeTag.bijOn_list_prod_largeReeBlockGroup K a posBlock posBlock_injective range_posBlock
  obtain ⟨x, hx, hprod⟩ := hbij.2.2 hu
  have hxk : ∀ k, ∃ y : ModGL ReeTag.F4.tag K, y ∈ ReeTag.F4.reeFixedOrbitUnipotent K a (posStd k) ∧
      x k = canonicalRep (coxeterSystem ReeTag.F4.tag) K (ReeTag.F4.fixedRelElt (posWeyl k)) * y *
        (canonicalRep (coxeterSystem ReeTag.F4.tag) K (ReeTag.F4.fixedRelElt (posWeyl k)))⁻¹ := by
    intro k
    have h1 : x k ∈ (ReeTag.largeReeBlockGroup K a (posBlock k) : Set (ModGL ReeTag.F4.tag K)) :=
      hx k (Set.mem_univ k)
    rw [posBlock_eq_image, SetLike.mem_coe,
      ReeTag.largeReeBlockGroup_eq_map K a (hw k)] at h1
    obtain ⟨y, hy, hyx⟩ := h1
    exact ⟨y, hy, by rw [← hyx]; rfl⟩
  choose y hy hxy using hxk
  have hyΓ : ∀ k, y k ∈ ReeTag.F4.reeGamma K a := fun k => (Subgroup.mem_inf.1 (hy k)).2
  refine ⟨fun k => ⟨y k, hyΓ k⟩, fun k => hy k, ?_⟩
  have hmap := map_prodFin (ReeTag.F4.reeGamma K a).subtype
    (fun k => (⟨_, hn k⟩ : ReeTag.F4.reeGamma K a) * (⟨y k, hyΓ k⟩ : ReeTag.F4.reeGamma K a) *
      (⟨_, hn k⟩ : ReeTag.F4.reeGamma K a)⁻¹)
  apply Subtype.ext
  calc (u : ModGL ReeTag.F4.tag K) = prodFin x := hprod.symm
    _ = _ := (congrArg prodFin (funext fun k => (hxy k))).trans hmap.symm


theorem f4_mem_H_of_torusGroup {x : adjointGroup ReeTag.F4.tag K}
    (hx : (x : ModGL ReeTag.F4.tag K) ∈ torusGroup ReeTag.F4.tag K) :
    x ∈ (nativeData ReeTag.F4.tag K).H := by
  have key : ∀ y : ModGL ReeTag.F4.tag K, y ∈ torusGroup ReeTag.F4.tag K →
      ∃ hy : y ∈ adjointGroup ReeTag.F4.tag K,
        (⟨y, hy⟩ : adjointGroup ReeTag.F4.tag K) ∈ (nativeData ReeTag.F4.tag K).H := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨⟨i, t⟩, rfl⟩ := hz
      exact ⟨torusElt_mem_adjointGroup i t, torusElement_mem_H (nativeRootSubgroups _ K) i t⟩
    | one => exact ⟨one_mem _, one_mem _⟩
    | mul y z _ _ ihy ihz =>
      obtain ⟨hy', hyH⟩ := ihy
      obtain ⟨hz', hzH⟩ := ihz
      exact ⟨mul_mem hy' hz', mul_mem hyH hzH⟩
    | inv y _ ihy =>
      obtain ⟨hy', hyH⟩ := ihy
      exact ⟨inv_mem hy', inv_mem hyH⟩
  obtain ⟨hy, hH⟩ := key x hx
  exact hH

theorem f4_exists_fixed_of_mem_reeGamma {g : ModGL ReeTag.F4.tag K}
    (hg : g ∈ ReeTag.F4.reeGamma K a) : ∃ x ∈ reeFixed ReeTag.F4 K a,
      (x : ModGL ReeTag.F4.tag K) = g := by
  have hΓ : ReeTag.F4.reeGamma K a =
      (reeFixed ReeTag.F4 K a).map (adjointGroup ReeTag.F4.tag K).subtype :=
    ReeTag.reeGamma_eq_reeFixedGroup.trans (reeFixedGroup_eq_map_reeFixed ReeTag.F4 K a)
  rw [hΓ] at hg
  obtain ⟨x, hx, rfl⟩ := hg
  exact ⟨x, hx, rfl⟩

/-- (T) -/
theorem f4_T_split (hK : Nat.card K = 2 ^ (2 * a + 1)) (h : ReeTag.F4.reeGamma K a)
    (hh : (h : ModGL ReeTag.F4.tag K) ∈ ReeTag.F4.reeFixedTorus K a) :
    ∃ b₀ b₁ : Kˣ, (h : ModGL ReeTag.F4.tag K) =
      ((ReeTag.F4.reeTorus a (fi 0) b₀ : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) *
        ((ReeTag.F4.reeTorus a (fi 1) b₁ : adjointGroup ReeTag.F4.tag K) :
          ModGL ReeTag.F4.tag K) := by
  obtain ⟨hT, -⟩ := Subgroup.mem_inf.1 hh
  obtain ⟨x, hxF, hxh⟩ := f4_exists_fixed_of_mem_reeGamma h.2
  have hxH : x ∈ (nativeData ReeTag.F4.tag K).H :=
    f4_mem_H_of_torusGroup (by rw [hxh]; exact hT)
  obtain ⟨u, v, huv⟩ := exists_eq_reeTorus_mul hK hxH hxF
  exact ⟨u, v, by rw [← hxh, huv]; rfl⟩


theorem f4_canonicalRep_list_prod (ω : List (Fin ReeTag.F4.fixedOrbitCount)) :
    canonicalRep (coxeterSystem ReeTag.F4.tag) K (ω.map ReeTag.F4.fixedOrbitElement).prod =
      (ω.map fun j => canonicalRep (coxeterSystem ReeTag.F4.tag) K
        (ReeTag.F4.fixedOrbitElement j)).prod := by
  haveI : CharP K 2 := ‹CharP K ReeTag.F4.prime›
  have h1 := congrArg (fun z : adjointGroup ReeTag.F4.tag K => (z : ModGL ReeTag.F4.tag K))
    (map_list_prod (nrepHom ReeTag.F4.tag K) (ω.map ReeTag.F4.fixedOrbitElement))
  simp only [Subgroup.val_list_prod, List.map_map] at h1
  exact h1

section Weyl

/-- index type of the relative Dynkin nodes -/
abbrev J4 : Type := Fin ReeTag.F4.fixedOrbitCount

variable (R : J4 → Subgroup (ReeTag.F4.reeGamma K a))

/-- Alternating template of rank-one subgroups. -/
@[expose] def altL : J4 → ℕ → List (Set (ReeTag.F4.reeGamma K a))
  | _, 0 => []
  | s, m + 1 => (R s : Set (ReeTag.F4.reeGamma K a)) :: altL s.rev m

theorem altL_mono : ∀ (m : ℕ) (s : J4), lp (altL R s m) ⊆ lp (altL R s (m + 1))
  | 0, s => fun x hx => by
    rw [altL, lp_nil] at hx
    rw [show altL R s (0 + 1) = (R s : Set _) :: altL R s.rev 0 from rfl, lp_cons]
    exact ⟨1, (R s).one_mem, x, hx, by rw [Set.mem_singleton_iff.1 hx]; simp⟩
  | m + 1, s => by
    rw [show altL R s (m + 1) = (R s : Set _) :: altL R s.rev m from rfl,
      show altL R s (m + 1 + 1) = (R s : Set _) :: altL R s.rev (m + 1) from rfl, lp_cons, lp_cons]
    exact Set.mul_subset_mul subset_rfl (altL_mono m s.rev)

theorem altL_shift (m : ℕ) (s : J4) : lp (altL R s.rev m) ⊆ lp (altL R s (m + 1)) := by
  intro x hx
  rw [show altL R s (m + 1) = (R s : Set _) :: altL R s.rev m from rfl, lp_cons]
  exact ⟨1, (R s).one_mem, x, hx, by simp⟩

theorem altL_mono_le {m n : ℕ} (h : m ≤ n) (s : J4) : lp (altL R s m) ⊆ lp (altL R s n) := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (altL_mono R _ s)

theorem word_mem_lp (nj : J4 → ReeTag.F4.reeGamma K a) (hnj : ∀ j, nj j ∈ R j) :
    ∀ (ω : List J4), ω.IsChain (· ≠ ·) → ∀ s : J4, (ω.head? = none ∨ ω.head? = some s) →
      (ω.map nj).prod ∈ lp (altL R s ω.length)
  | [], _, s, _ => by
    rw [List.map_nil, List.prod_nil, List.length_nil, altL, lp_nil]
    exact rfl
  | j :: ω, hc, s, hs => by
    have hj : j = s := by
      rcases hs with h | h
      · simp at h
      · simpa using h
    subst hj
    rw [List.map_cons, List.prod_cons, List.length_cons,
      show altL R j (ω.length + 1) = (R j : Set _) :: altL R j.rev ω.length from rfl, lp_cons]
    refine ⟨nj j, hnj j, (ω.map nj).prod, ?_, rfl⟩
    refine word_mem_lp nj hnj ω ?_ j.rev ?_
    · exact (List.isChain_cons.1 hc).2
    · rcases ω with _ | ⟨b, ω'⟩
      · exact Or.inl rfl
      · right
        have hb : j ≠ b := by
          have := (List.isChain_cons.1 hc).1
          exact this b (by simp)
        have : b = j.rev := ReeTag.eq_rev_of_ne j b hb
        simp [this]

theorem fixedRelWord_check : ∀ k : Fin ReeTag.F4.fixedWeylOrder,
    (ReeTag.F4.fixedRelWord k).IsChain (· ≠ ·) ∧ (ReeTag.F4.fixedRelWord k).length ≤ 8 := by
  decide

theorem lp_altL_sub (s : J4) {m : ℕ} (hm : m + s.val ≤ 9) :
    lp (altL R s m) ⊆ lp (altL R ⟨0, by decide⟩ 9) := by
  obtain ⟨_ | _ | n, hn⟩ := s
  · exact altL_mono_le R hm _
  · exact (altL_shift R m ⟨0, by decide⟩).trans (altL_mono_le R (by simpa using hm) _)
  · exact absurd hn (by have h2 : ReeTag.F4.fixedOrbitCount = 2 := rfl; omega)

end Weyl

variable (hK : Nat.card K = 2 ^ (2 * a + 1))

/-- (N) the Weyl representatives lie in the 9-fold alternating product of the rank-one groups. -/
theorem f4_N_mem (R0 R1 : Subgroup (ReeTag.F4.reeGamma K a)) (h0 : F4Fact a K 0 R0)
    (h1 : F4Fact a K 1 R1) {w : WeylGroup ReeTag.F4.tag} (hw : w ∈ ReeTag.F4.relWeylRee)
    (x : ReeTag.F4.reeGamma K a)
    (hx : (x : ModGL ReeTag.F4.tag K) = canonicalRep (coxeterSystem ReeTag.F4.tag) K w) :
    x ∈ lp (altL (fun j : J4 => if j.val = 0 then R0 else R1) ⟨0, by decide⟩ 9) := by
  set R : J4 → Subgroup (ReeTag.F4.reeGamma K a) := fun j => if j.val = 0 then R0 else R1 with hR
  have hjm : ∀ j : J4, canonicalRep (coxeterSystem ReeTag.F4.tag) K
      (ReeTag.F4.fixedOrbitElement j) ∈ ReeTag.F4.reeGamma K a := fun j =>
    (ReeTag.canonicalRep_mem_reeFixedMonomial ReeTag.F4 K a
      (ReeTag.fixedOrbitElement_mem _)).2
  let nj : J4 → ReeTag.F4.reeGamma K a := fun j => ⟨_, hjm j⟩
  have hnj : ∀ j, nj j ∈ R j := by
    rintro ⟨_ | _ | n, hn⟩
    · exact h0.2.1 _ rfl
    · exact h1.2.1 _ rfl
    · exact absurd hn (by have h2 : ReeTag.F4.fixedOrbitCount = 2 := rfl; omega)
  obtain ⟨k, hk⟩ := ReeTag.exists_fixedRelElt_eq hw
  obtain ⟨hch, hlen⟩ := fixedRelWord_check k
  have hxe : x = ((ReeTag.F4.fixedRelWord k).map nj).prod := by
    apply Subtype.ext
    rw [hx, ← hk, ReeTag.fixedRelElt, f4_canonicalRep_list_prod, Subgroup.val_list_prod,
      List.map_map]
    rfl
  rw [hxe]
  set ω := ReeTag.F4.fixedRelWord k with hω
  have hhead : ω.head? = none ∨ ω.head? = some (ω.head?.getD ⟨0, by decide⟩) := by
    rcases h : ω.head? with _ | j
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hmem := word_mem_lp R nj hnj ω hch (ω.head?.getD ⟨0, by decide⟩) hhead
  refine lp_altL_sub R (ω.head?.getD ⟨0, by decide⟩) ?_ hmem
  rcases h : ω.head? with _ | j
  · simp
    omega
  · simp
    obtain ⟨_ | _ | n, hn⟩ := j
    · simp; omega
    · simp; omega
    · exact absurd hn (by have h2 : ReeTag.F4.fixedOrbitCount = 2 := rfl; omega)


theorem prodFin_mem_lp {G : Type*} [Group G] : ∀ {n : ℕ} (T : Fin n → Set G) (t : Fin n → G),
    (∀ i, t i ∈ T i) → prodFin t ∈ lp (List.ofFn T)
  | 0, T, t, _ => by simp [prodFin, lp_nil]
  | n + 1, T, t, h => by
    have ih := prodFin_mem_lp (fun i : Fin n => T i.succ) (fun i : Fin n => t i.succ)
      (fun i => h _)
    simp only [prodFin, List.ofFn_succ, List.prod_cons, lp_cons] at ih ⊢
    exact ⟨t 0, h 0, _, ih, rfl⟩

theorem f4_mem_reeGamma_of_fixed {x : adjointGroup ReeTag.F4.tag K} (hx : x ∈ reeFixed ReeTag.F4 K a) :
    (x : ModGL ReeTag.F4.tag K) ∈ ReeTag.F4.reeGamma K a := by
  have hΓ : ReeTag.F4.reeGamma K a =
      (reeFixed ReeTag.F4 K a).map (adjointGroup ReeTag.F4.tag K).subtype :=
    ReeTag.reeGamma_eq_reeFixedGroup.trans (reeFixedGroup_eq_map_reeFixed ReeTag.F4 K a)
  rw [hΓ]
  exact ⟨x, hx, rfl⟩

/-- The list of sets whose product is all of `²F₄`. -/
@[expose] def F4List (R0 R1 : Subgroup (ReeTag.F4.reeGamma K a))
    (g : Fin 8 → ReeTag.F4.reeGamma K a) (j : Fin 8 → Fin 2) : List (Set (ReeTag.F4.reeGamma K a)) :=
  List.ofFn (fun k : Fin 8 => MulAut.conj (g k) '' ((![R0, R1] (j k) : Subgroup _) : Set _)) ++
    [(R0 : Set _), (R1 : Set _)] ++
    altL (fun j : J4 => if j.val = 0 then R0 else R1) ⟨0, by decide⟩ 9 ++
    List.ofFn (fun k : Fin 8 => MulAut.conj (g k) '' ((![R0, R1] (j k) : Subgroup _) : Set _)) ++
    [(R0 : Set _), (R1 : Set _)]


section Final

variable (hK : Nat.card K = 2 ^ (2 * a + 1))

include hK in
/-- (T') the torus lies in `R₀ R₁`. -/
theorem f4_T_mem (R0 R1 : Subgroup (ReeTag.F4.reeGamma K a)) (h0 : F4Fact a K 0 R0)
    (h1 : F4Fact a K 1 R1) (h : ReeTag.F4.reeGamma K a)
    (hh : (h : ModGL ReeTag.F4.tag K) ∈ ReeTag.F4.reeFixedTorus K a) :
    h ∈ lp [(R0 : Set _), (R1 : Set _)] := by
  obtain ⟨b₀, b₁, hb⟩ := f4_T_split hK h hh
  have e0 := f4_mem_reeGamma_of_fixed (a := a) (ReeTag.F4.reeTorus_mem_reeFixed a hK fi_zero_mem_longSet b₀)
  have e1 := f4_mem_reeGamma_of_fixed (a := a) (ReeTag.F4.reeTorus_mem_reeFixed a hK fi_one_mem_longSet b₁)
  set x0 : ReeTag.F4.reeGamma K a := ⟨_, e0⟩ with hx0
  set x1 : ReeTag.F4.reeGamma K a := ⟨_, e1⟩ with hx1
  have hx0R : x0 ∈ R0 := h0.2.2 b₀ x0 rfl
  have hx1R : x1 ∈ R1 := h1.2.2 b₁ x1 rfl
  have : h = x0 * x1 := Subtype.ext hb
  rw [this]
  exact ⟨x0, hx0R, x1, ⟨x1, hx1R, 1, rfl, mul_one _⟩, rfl⟩

include hK in
theorem f4_decomp (R0 R1 : Subgroup (ReeTag.F4.reeGamma K a)) (h0 : F4Fact a K 0 R0)
    (h1 : F4Fact a K 1 R1) :
    ∃ (g : Fin 8 → ReeTag.F4.reeGamma K a) (j : Fin 8 → Fin 2),
      ∀ x : ReeTag.F4.reeGamma K a, x ∈ lp (F4List R0 R1 g j) := by
  obtain ⟨g, j, hU⟩ := f4_U_blocks (a := a) (K := K)
  refine ⟨g, j, fun x => ?_⟩
  have hF : ∀ i : Fin 2, F4Fact a K i (![R0, R1] i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  -- the unipotent part
  have hUmem : ∀ u : ReeTag.F4.reeGamma K a,
      (u : ModGL ReeTag.F4.tag K) ∈ ReeTag.F4.reeFixedPosUnipotent K a →
      u ∈ lp (List.ofFn (fun k : Fin 8 => MulAut.conj (g k) ''
        ((![R0, R1] (j k) : Subgroup _) : Set _))) := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := hU u hu
    refine prodFin_mem_lp _ _ fun k => ?_
    exact ⟨y k, (hF (j k)).1 (y k) (hy k), by simp [MulAut.conj_apply]⟩
  -- Bruhat
  have hx : (x : ModGL ReeTag.F4.tag K) ∈ (ReeTag.F4.reeGamma K a : Set (ModGL ReeTag.F4.tag K)) :=
    x.2
  rw [ReeTag.reeGamma_eq_iUnion_reeFixedBruhatCell] at hx
  obtain ⟨⟨w, hw⟩, hxw⟩ := Set.mem_iUnion.1 hx
  obtain ⟨b, hb, b', hb', hbx⟩ := ReeTag.mem_reeFixedBruhatCell.1 hxw
  have hB := ReeTag.reeFixedBorel_eq_mul' (t := ReeTag.F4) (K := K) (a := a)
  have hb1 : b ∈ (ReeTag.F4.reeFixedPosUnipotent K a : Set (ModGL ReeTag.F4.tag K)) *
      (ReeTag.F4.reeFixedTorus K a : Set (ModGL ReeTag.F4.tag K)) := by rw [← hB]; exact hb
  have hb2 : b' ∈ (ReeTag.F4.reeFixedPosUnipotent K a : Set (ModGL ReeTag.F4.tag K)) *
      (ReeTag.F4.reeFixedTorus K a : Set (ModGL ReeTag.F4.tag K)) := by rw [← hB]; exact hb'
  obtain ⟨u, hu, h, hh, rfl⟩ := hb1
  obtain ⟨u', hu', h', hh', rfl⟩ := hb2
  have hΓu : u ∈ ReeTag.F4.reeGamma K a := ReeTag.reeFixedPosUnipotent_le_reeGamma hu
  have hΓh : h ∈ ReeTag.F4.reeGamma K a := (Subgroup.mem_inf.1 hh).2
  have hΓu' : u' ∈ ReeTag.F4.reeGamma K a := ReeTag.reeFixedPosUnipotent_le_reeGamma hu'
  have hΓh' : h' ∈ ReeTag.F4.reeGamma K a := (Subgroup.mem_inf.1 hh').2
  have hΓn : canonicalRep (coxeterSystem ReeTag.F4.tag) K w ∈ ReeTag.F4.reeGamma K a :=
    (ReeTag.canonicalRep_mem_reeFixedMonomial ReeTag.F4 K a hw).2
  have hxe : x = (⟨u, hΓu⟩ * ⟨h, hΓh⟩ : ReeTag.F4.reeGamma K a) * ⟨_, hΓn⟩ *
      (⟨u', hΓu'⟩ : ReeTag.F4.reeGamma K a) * ⟨h', hΓh'⟩ := by
    apply Subtype.ext
    rw [← hbx]
    simp only [Subgroup.coe_mul, mul_assoc]
  have m1 : (⟨u, hΓu⟩ : ReeTag.F4.reeGamma K a) ∈ lp (List.ofFn (fun k : Fin 8 =>
      MulAut.conj (g k) '' ((![R0, R1] (j k) : Subgroup _) : Set _))) := hUmem _ hu
  have m2 : (⟨h, hΓh⟩ : ReeTag.F4.reeGamma K a) ∈ lp [(R0 : Set _), (R1 : Set _)] :=
    f4_T_mem hK R0 R1 h0 h1 _ hh
  have m3 : (⟨_, hΓn⟩ : ReeTag.F4.reeGamma K a) ∈
      lp (altL (fun j : J4 => if j.val = 0 then R0 else R1) ⟨0, by decide⟩ 9) :=
    f4_N_mem R0 R1 h0 h1 hw _ rfl
  have m4 : (⟨u', hΓu'⟩ : ReeTag.F4.reeGamma K a) ∈ lp (List.ofFn (fun k : Fin 8 =>
      MulAut.conj (g k) '' ((![R0, R1] (j k) : Subgroup _) : Set _))) := hUmem _ hu'
  have m5 : (⟨h', hΓh'⟩ : ReeTag.F4.reeGamma K a) ∈ lp [(R0 : Set _), (R1 : Set _)] :=
    f4_T_mem hK R0 R1 h0 h1 _ hh'
  rw [hxe, F4List, lp_append, lp_append, lp_append, lp_append]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul m1 m2) m3) m4) m5

end Final

end NikolovSegal.Quasisimple.LargeField.SR
