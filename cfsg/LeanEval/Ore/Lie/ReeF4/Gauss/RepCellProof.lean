module

public import CFSG.LieType.Simplicity.ReeLarge
public import CFSG.LocalAnalysis.SectionRank.LargeRee.Weyl
public import CFSG.LieType.Simplicity.ParabolicCells
public import CFSG.LieType.Chevalley.LongestElement

/-!
# Γ-level BN-pair bookkeeping for `²F₄` (cells `B ẇ B`, `w ∈ D₁₆`)

Rank-one axiom `ṡ B ṡ ⊆ B ∪ B ṡ B` for the orbit generators (from the parabolic-words
classification), additivity `R(v)R(v') ⊆ R(vv')`, and the Hecke-style cell inclusions
`R(w) ⊆ R(w₀)R(w₀)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.RepCell

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.SectionRank.LargeRee ReeTag
open scoped Pointwise

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- `B ẇ B` for `w` in the relative Weyl group. -/
@[expose] def cell (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] (m : ℕ)
    (w : ReeTag.F4.relWeylRee) : Set (reeFixed ReeTag.F4 K m) :=
  {g | ∃ b₁ ∈ reeBorelPart ReeTag.F4 K m, ∃ b₂ ∈ reeBorelPart ReeTag.F4 K m,
    g = b₁ * relNrepHom K m w * b₂}

/-- Coxeter length of a relative Weyl element. -/
@[expose] def len (w : ReeTag.F4.relWeylRee) : ℕ :=
  (coxeterSystem ReeTag.F4.tag).length (w : WeylGroup ReeTag.F4.tag)

/-- The orbit generators. -/
@[expose] def gen (i : Fin 4) : ReeTag.F4.relWeylRee :=
  ⟨ReeTag.F4.blockElt i, reeOrbitWord_mem ReeTag.F4 i⟩

theorem mem_cell {w : ReeTag.F4.relWeylRee} {g : reeFixed ReeTag.F4 K m} :
    g ∈ cell K m w ↔ ∃ b₁ ∈ reeBorelPart ReeTag.F4 K m, ∃ b₂ ∈ reeBorelPart ReeTag.F4 K m,
      g = b₁ * relNrepHom K m w * b₂ := Iff.rfl

theorem relNrepHom_one : relNrepHom K m (1 : ReeTag.F4.relWeylRee) = 1 := map_one _

theorem cell_one_eq : cell K m 1 = (reeBorelPart ReeTag.F4 K m : Set (reeFixed ReeTag.F4 K m)) := by
  ext g
  constructor
  · rintro ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    rw [relNrepHom_one, mul_one]
    exact mul_mem hb₁ hb₂
  · intro hg
    exact ⟨g, hg, 1, one_mem _, by rw [relNrepHom_one]; group⟩

theorem self_mem_cell (w : ReeTag.F4.relWeylRee) : relNrepHom K m w ∈ cell K m w :=
  ⟨1, one_mem _, 1, one_mem _, by group⟩

theorem cell_mul_sub (v v' : ReeTag.F4.relWeylRee) :
    cell K m (v * v') ⊆ cell K m v * cell K m v' := by
  rintro _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  refine Set.mem_mul.2 ⟨b₁ * relNrepHom K m v, ⟨b₁, hb₁, 1, one_mem _, by group⟩,
    relNrepHom K m v' * b₂, ⟨1, one_mem _, b₂, hb₂, by group⟩, ?_⟩
  rw [map_mul]; group

theorem cell_mul_add {v v' : ReeTag.F4.relWeylRee} (hlen : len (v * v') = len v + len v') :
    cell K m v * cell K m v' ⊆ cell K m (v * v') := by
  rintro _ ⟨x, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, y, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, rfl⟩
  obtain ⟨d₁, hd₁, d₂, hd₂, h⟩ := exists_mul_nrepFixed_mul (a := m) (K := K) v.2 v'.2 hlen
    (mul_mem hb₂ hc₁)
  refine ⟨b₁ * d₁, mul_mem hb₁ hd₁, d₂ * c₂, mul_mem hd₂ hc₂, ?_⟩
  have h' : relNrepHom K m v * (b₂ * c₁) * relNrepHom K m v' = d₁ * relNrepHom K m (v * v') * d₂ :=
    h
  calc b₁ * relNrepHom K m v * b₂ * (c₁ * relNrepHom K m v' * c₂)
      = b₁ * (relNrepHom K m v * (b₂ * c₁) * relNrepHom K m v') * c₂ := by group
    _ = _ := by rw [h']; group


/-- Rank-one axiom: `ṡ b ṡ ∈ B ∪ B ṡ B`. -/
theorem rank_one_core (i : Fin 4) {b : reeFixed ReeTag.F4 K m}
    (hb : b ∈ reeBorelPart ReeTag.F4 K m) :
    relNrepHom K m (gen i) * b * relNrepHom K m (gen i) ∈
      cell K m 1 ∪ cell K m (gen i) := by
  set s := relNrepHom K m (gen i) with hs
  set x := s * b * s with hx
  have hsc : (s : adjointGroup ReeTag.F4.tag K) = nrep ReeTag.F4.tag K (ReeTag.F4.blockElt i) := rfl
  have hnJ := nrep_blockElt_mem_closure ReeTag.F4 K i
  have hbJ : (b : adjointGroup ReeTag.F4.tag K) ∈ Subgroup.closure (((nativeData ReeTag.F4.tag K).B :
      Set (adjointGroup ReeTag.F4.tag K)) ∪ weylElement ReeTag.F4.tag K '' {i, ReeTag.F4.perm i}) :=
    Subgroup.subset_closure (.inl hb)
  have hxJ : (x : adjointGroup ReeTag.F4.tag K) ∈ Subgroup.closure
      (((nativeData ReeTag.F4.tag K).B : Set (adjointGroup ReeTag.F4.tag K)) ∪
        weylElement ReeTag.F4.tag K '' {i, ReeTag.F4.perm i}) := by
    rw [hx]
    change (s : adjointGroup ReeTag.F4.tag K) * b * s ∈ _
    rw [hsc]
    exact mul_mem (mul_mem hnJ hbJ) hnJ
  obtain ⟨mm, hmJ, b₁, hb₁, b₂, hb₂, hx₁⟩ := exists_mem_doubleCoset_of_mem_closure _ hxJ
  obtain ⟨w, hw, c₁, hc₁, hc₁F, c₂, hc₂, hc₂F, hx₂⟩ :=
    reeFixed_bruhat ReeTag.F4 K m _ x.2
  have hmw : weylHom ReeTag.F4.tag K mm = w := by
    have := nativeData_weylHom_eq_of_mul_eq mm ⟨nrep ReeTag.F4.tag K w, nrep_mem_monomialGroup _ _ w⟩
      hb₁ hb₂ hc₁ hc₂ (hx₁.symm.trans hx₂)
    rwa [weylHom_nrep] at this
  rw [hmw] at hmJ
  have hxe : x = ⟨c₁, hc₁F⟩ * nrepFixed ReeTag.F4 K m hw * ⟨c₂, hc₂F⟩ := Subtype.ext hx₂
  rcases eq_one_or_eq_blockElt hmJ ((mem_relWeylRee ReeTag.F4).1 hw) with rfl | rfl
  · left
    refine ⟨⟨c₁, hc₁F⟩, hc₁, ⟨c₂, hc₂F⟩, hc₂, ?_⟩
    rw [hxe, relNrepHom_one]
    have : nrepFixed ReeTag.F4 K m hw = 1 := Subtype.ext nrep_one
    rw [this]
  · right
    refine ⟨⟨c₁, hc₁F⟩, hc₁, ⟨c₂, hc₂F⟩, hc₂, ?_⟩
    rw [hxe]
    rfl

theorem rank_one_cell (i : Fin 4) :
    cell K m (gen i) * cell K m (gen i) ⊆ cell K m 1 ∪ cell K m (gen i) := by
  rintro _ ⟨_, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, _, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, rfl⟩
  have key := rank_one_core (K := K) (m := m) i (mul_mem hb₂ hc₁)
  have e : b₁ * relNrepHom K m (gen i) * b₂ * (c₁ * relNrepHom K m (gen i) * c₂) =
      b₁ * (relNrepHom K m (gen i) * (b₂ * c₁) * relNrepHom K m (gen i)) * c₂ := by group
  beta_reduce
  rw [e]
  rcases key with ⟨d₁, hd₁, d₂, hd₂, h⟩ | ⟨d₁, hd₁, d₂, hd₂, h⟩
  · left
    exact ⟨b₁ * d₁, mul_mem hb₁ hd₁, d₂ * c₂, mul_mem hd₂ hc₂, by rw [h]; group⟩
  · right
    exact ⟨b₁ * d₁, mul_mem hb₁ hd₁, d₂ * c₂, mul_mem hd₂ hc₂, by rw [h]; group⟩


/-- The long element of `D₁₆`. -/
@[expose] def W0 : ReeTag.F4.relWeylRee :=
  ⟨(coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord, longWord_mem_relWeylRee ReeTag.F4⟩

theorem W0_facts :
    W0 * W0 = 1 ∧ ∀ w : ReeTag.F4.relWeylRee, len w + len (w * W0) = len W0 := by
  obtain ⟨w₀, hmax, -, -, hsq, hl0, hlw⟩ := weyl_longest_element ReeTag.F4.tag
  have hrev : ReversesSigns ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) := by
    intro α hα hpos
    have := wordProd_longWord_smul ReeTag.F4 ⟨α, hα⟩
    have h2 : (coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord • α = -α :=
      congrArg Subtype.val this
    rw [h2, height_neg]
    omega
  have hrev0 : ReversesSigns w₀ := reversesSigns_of_forall_length_le hmax
  have heq : (coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord = w₀ := hrev.eq hrev0
  have hW : (W0 : WeylGroup ReeTag.F4.tag) = w₀ := heq
  refine ⟨Subtype.ext ?_, fun w => ?_⟩
  · change (W0 : WeylGroup ReeTag.F4.tag) * W0 = 1
    rw [hW, ← pow_two, hsq]
  · change (coxeterSystem ReeTag.F4.tag).length (w : WeylGroup ReeTag.F4.tag) +
      (coxeterSystem ReeTag.F4.tag).length ((w : WeylGroup ReeTag.F4.tag) * W0) =
        (coxeterSystem ReeTag.F4.tag).length (W0 : WeylGroup ReeTag.F4.tag)
    rw [hW, hl0, hlw]
    have := hmax w
    rw [hl0] at this
    omega


theorem len_one : len (1 : ReeTag.F4.relWeylRee) = 0 :=
  (coxeterSystem ReeTag.F4.tag).length_one

theorem len_inv (z : ReeTag.F4.relWeylRee) : len z⁻¹ = len z :=
  (coxeterSystem ReeTag.F4.tag).length_inv _

theorem gen_mul_self (i : Fin 4) : gen i * gen i = 1 :=
  Subtype.ext (ReeTag.F4.blockElt_mul_self i)

theorem len_gen_pos (i : Fin 4) : 0 < len (gen i) := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  exact blockElt_ne_one ReeTag.F4 i ((coxeterSystem ReeTag.F4.tag).length_eq_zero_iff.1 h)

theorem exists_descent (y : ReeTag.F4.relWeylRee) (hy : y ≠ 1) :
    ∃ i : Fin 4, ∃ y' : ReeTag.F4.relWeylRee, y = gen i * y' ∧ len y = len (gen i) + len y' := by
  obtain ⟨ω, hω, hyω⟩ := exists_mem_relWords y.2
  rcases relWords_head ReeTag.F4 ω hω with h | ⟨i, ω', hω', rfl⟩
  · subst h
    exact absurd (Subtype.ext (hyω.trans (CoxeterSystem.wordProd_nil _))) hy
  refine ⟨i, ⟨_, wordProd_mem_relWeylRee_of_mem_relWords hω'⟩, Subtype.ext ?_, ?_⟩
  · change (y : WeylGroup ReeTag.F4.tag) = ReeTag.F4.blockElt i * _
    rw [hyω, ReeTag.blockElt, CoxeterSystem.wordProd_append]
  · have h1 := (isReduced_of_mem_relWords hω).eq
    have h2 := (isReduced_of_mem_relWords hω').eq
    have h3 := (isReduced_reeOrbitWord ReeTag.F4 i).eq
    change (coxeterSystem ReeTag.F4.tag).length (y : WeylGroup ReeTag.F4.tag) =
      (coxeterSystem ReeTag.F4.tag).length (ReeTag.F4.blockElt i) +
        (coxeterSystem ReeTag.F4.tag).length ((coxeterSystem ReeTag.F4.tag).wordProd ω')
    rw [hyω, h1, h2, ReeTag.blockElt, h3, List.length_append]

theorem one_mem_cell_one : (1 : reeFixed ReeTag.F4 K m) ∈ cell K m 1 :=
  ⟨1, one_mem _, 1, one_mem _, by rw [relNrepHom_one]; group⟩

theorem cell_sub_mul_self (i : Fin 4) :
    cell K m (gen i) ⊆ cell K m (gen i) * cell K m (gen i) := by
  obtain ⟨u, hu, huF, b₁, hb₁, hb₁F, b₂, hb₂, hb₂F, h⟩ :=
    exists_nrep_blockElt_eq ReeTag.F4 K m i
  have hnn : relNrepHom K m (gen i) * relNrepHom K m (gen i) ∈ reeBorelPart ReeTag.F4 K m :=
    nrepFixed_mul_self_mem_reeBorelPart (K := K) (a := m) (t := ReeTag.F4) i
  have h' : relNrepHom K m (gen i) = (⟨b₁, hb₁F⟩ : reeFixed ReeTag.F4 K m) *
      (relNrepHom K m (gen i) * (⟨u, huF⟩ : reeFixed ReeTag.F4 K m) * (relNrepHom K m (gen i))⁻¹) *
        (⟨b₂, hb₂F⟩ : reeFixed ReeTag.F4 K m) := Subtype.ext h
  have hU'B : (⟨u, huF⟩ : reeFixed ReeTag.F4 K m) ∈ reeBorelPart ReeTag.F4 K m :=
    (nativeData ReeTag.F4.tag K).U_le_B hu
  have hB1 : (⟨b₁, hb₁F⟩ : reeFixed ReeTag.F4 K m) ∈ reeBorelPart ReeTag.F4 K m := hb₁
  have hB2 : (⟨b₂, hb₂F⟩ : reeFixed ReeTag.F4 K m) ∈ reeBorelPart ReeTag.F4 K m := hb₂
  rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩
  generalize hn : relNrepHom K m (gen i) = n at h' hnn ⊢
  generalize (⟨u, huF⟩ : reeFixed ReeTag.F4 K m) = U' at h' hU'B
  generalize (⟨b₁, hb₁F⟩ : reeFixed ReeTag.F4 K m) = B1 at h' hB1
  generalize (⟨b₂, hb₂F⟩ : reeFixed ReeTag.F4 K m) = B2 at h' hB2
  have key : n = (B1 * n * U') * (n * (B2⁻¹ * (n * n))⁻¹) := by
    calc n = B1 * (n * U' * n⁻¹) * B2 := h'
      _ = _ := by group
  have hC : B2⁻¹ * (n * n) ∈ reeBorelPart ReeTag.F4 K m := mul_mem (inv_mem hB2) hnn
  refine Set.mem_mul.2 ⟨c₁ * (B1 * n * U'), ⟨c₁ * B1, mul_mem hc₁ hB1, U', hU'B, by rw [hn]; group⟩,
    (n * (B2⁻¹ * (n * n))⁻¹) * c₂, ⟨1, one_mem _, (B2⁻¹ * (n * n))⁻¹ * c₂,
      mul_mem (inv_mem hC) hc₂, by rw [hn]; group⟩, ?_⟩
  calc c₁ * (B1 * n * U') * (n * (B2⁻¹ * (n * n))⁻¹ * c₂)
      = c₁ * ((B1 * n * U') * (n * (B2⁻¹ * (n * n))⁻¹)) * c₂ := by group
    _ = c₁ * n * c₂ := by rw [← key]

theorem cell_self_sub {i : Fin 4} {v : ReeTag.F4.relWeylRee}
    (h : len v = len (gen i) + len (gen i * v)) :
    cell K m v ⊆ cell K m (gen i) * cell K m v := by
  have hv : v = gen i * (gen i * v) := by rw [← mul_assoc, gen_mul_self, one_mul]
  have hadd : len (gen i * (gen i * v)) = len (gen i) + len (gen i * v) := by rw [← hv]; exact h
  intro x hx
  have hx' : x ∈ cell K m (gen i * (gen i * v)) := by rw [← hv]; exact hx
  obtain ⟨a, ha, c, hc, rfl⟩ := cell_mul_sub _ _ hx'
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := cell_sub_mul_self i ha
  refine Set.mem_mul.2 ⟨a₁, ha₁, a₂ * c, ?_, by group⟩
  have := cell_mul_add (K := K) (m := m) hadd (Set.mul_mem_mul ha₂ hc)
  rwa [← hv] at this

theorem R_longest_sub_mul : ∀ (n : ℕ) (y : ReeTag.F4.relWeylRee), len y = n →
    cell K m W0 ⊆ cell K m y * cell K m W0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy
  by_cases h1 : y = 1
  · subst h1
    intro x hx
    exact Set.mem_mul.2 ⟨1, one_mem_cell_one, x, hx, one_mul x⟩
  · obtain ⟨i, y', hyy, hl⟩ := exists_descent y h1
    have hlt : len y' < n := by have := len_gen_pos i; omega
    have IH := ih _ hlt y' rfl
    intro x hx
    have hs : len W0 = len (gen i) + len (gen i * W0) := (W0_facts.2 (gen i)).symm
    obtain ⟨a, ha, x', hx', rfl⟩ := Set.mem_mul.1 (cell_self_sub hs hx)
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.1 (IH hx')
    refine Set.mem_mul.2 ⟨a * c, ?_, d, hd, by group⟩
    have := cell_mul_add (K := K) (m := m) (v := gen i) (v' := y') (by rw [← hyy]; exact hl)
      (Set.mul_mem_mul ha hc)
    rwa [← hyy] at this

theorem R_mul_longest_sub : ∀ (n : ℕ) (y : ReeTag.F4.relWeylRee), len y = n →
    cell K m (y * W0) ⊆ cell K m y * cell K m W0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy
  by_cases h1 : y = 1
  · subst h1
    intro x hx
    rw [one_mul] at hx
    exact Set.mem_mul.2 ⟨1, one_mem_cell_one, x, hx, one_mul x⟩
  · obtain ⟨i, y', hyy, hl⟩ := exists_descent y h1
    have hlt : len y' < n := by have := len_gen_pos i; omega
    have IH := ih _ hlt y' rfl
    intro x hx
    have hx2 : x ∈ cell K m (gen i * (y' * W0)) := by
      rw [hyy, mul_assoc] at hx; exact hx
    obtain ⟨a, ha, x', hx', rfl⟩ := Set.mem_mul.1 (cell_mul_sub _ _ hx2)
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.1 (IH hx')
    refine Set.mem_mul.2 ⟨a * c, ?_, d, hd, by group⟩
    have := cell_mul_add (K := K) (m := m) (v := gen i) (v' := y') (by rw [← hyy]; exact hl)
      (Set.mul_mem_mul ha hc)
    rwa [← hyy] at this

theorem R_mul_longest_sub_longest_mul (z : ReeTag.F4.relWeylRee) :
    cell K m z * cell K m W0 ⊆ cell K m W0 * cell K m W0 := by
  set z' := z⁻¹ * W0 with hz'
  have hzz : z * z' = W0 := by rw [hz']; group
  have hl : len (z * z') = len z + len z' := by
    have := W0_facts.2 z⁻¹
    rw [len_inv, ← hz'] at this
    rw [hzz]; omega
  have h1 := cell_mul_add (K := K) (m := m) hl
  rw [hzz] at h1
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.1 (R_longest_sub_mul _ z' rfl hb)
  have : a * c ∈ cell K m W0 := h1 (Set.mul_mem_mul ha hc)
  exact Set.mem_mul.2 ⟨a * c, this, d, hd, by group⟩

theorem R_sub_longest_mul_longest (x : ReeTag.F4.relWeylRee) :
    cell K m x ⊆ cell K m W0 * cell K m W0 := by
  have hx : x = (x * W0) * W0 := by rw [mul_assoc, W0_facts.1, mul_one]
  intro g hg
  have h1 := R_mul_longest_sub _ (x * W0) rfl (hx ▸ hg)
  exact R_mul_longest_sub_longest_mul _ h1


theorem n0_sq : relNrepHom K m W0 * relNrepHom K m W0 = 1 := by
  rw [← map_mul, W0_facts.1, map_one]

theorem n0_inv : (relNrepHom K m W0)⁻¹ = relNrepHom K m W0 :=
  inv_eq_of_mul_eq_one_right n0_sq

theorem conj_torus (w : ReeTag.F4.relWeylRee) {h : reeFixed ReeTag.F4 K m}
    (hh : h ∈ reeTorusPart ReeTag.F4 K m) :
    relNrepHom K m w * h * (relNrepHom K m w)⁻¹ ∈ reeTorusPart ReeTag.F4 K m := by
  obtain ⟨k, hk, hkh⟩ := (RootGroupData.mem_H_iff (D := nativeData ReeTag.F4.tag K)).1 hh
  set nn : (nativeData ReeTag.F4.tag K).N :=
    ⟨nrep ReeTag.F4.tag K w, nrep_mem_monomialGroup _ _ _⟩ with hnn
  have hφ : (nativeData ReeTag.F4.tag K).φ (nn * k * nn⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, hk, mul_one, mul_inv_cancel]
  refine (RootGroupData.mem_H_iff (D := nativeData ReeTag.F4.tag K)).2 ⟨nn * k * nn⁻¹, hφ, ?_⟩
  change (nrep ReeTag.F4.tag K w : adjointGroup ReeTag.F4.tag K) *
    ((k : (nativeData ReeTag.F4.tag K).N) : adjointGroup ReeTag.F4.tag K) *
    (nrep ReeTag.F4.tag K w)⁻¹ = _
  rw [hkh]
  rfl

theorem conj_unip_of_torus {t u : reeFixed ReeTag.F4 K m} (ht : t ∈ reeTorusPart ReeTag.F4 K m)
    (hu : u ∈ reeUnipPart ReeTag.F4 K m) : t * u * t⁻¹ ∈ reeUnipPart ReeTag.F4 K m :=
  (Subgroup.mem_normalizer_iff.mp
    (RootGroupData.H_le_normalizer_U (D := nativeData ReeTag.F4.tag K) ht) _).mp hu

theorem rep_cell_aux (w : ReeTag.F4.relWeylRee) :
    ∃ u ∈ reeUnipPart ReeTag.F4 K m,
      ∃ v ∈ (reeUnipPart ReeTag.F4 K m).map
          (MulAut.conj (relNrepHom K m W0)).toMonoidHom,
        ∃ β ∈ reeBorelPart ReeTag.F4 K m, u * relNrepHom K m w = v * β := by
  obtain ⟨r₁, hr₁, r₂, hr₂, hr⟩ := Set.mem_mul.1 (R_sub_longest_mul_longest (K := K) (m := m) w
    (self_mem_cell w))
  obtain ⟨b₁, hb₁, b₁', hb₁', rfl⟩ := hr₁
  obtain ⟨b₂, hb₂, b₂', hb₂', rfl⟩ := hr₂
  set n := relNrepHom K m W0 with hn
  have hnn : n * n = 1 := n0_sq
  have hni : n⁻¹ = n := n0_inv
  obtain ⟨s₂, hs₂, c₂, hc₂, he₂⟩ := exists_mul_of_mem_reeBorelPart m (mul_mem hb₁' hb₂)
  obtain ⟨u₁, hu₁, t₁, ht₁, he₁⟩ := exists_mul_of_mem_reeBorelPart m hb₁
  have hconjV : ∀ {t x : reeFixed ReeTag.F4 K m}, t ∈ reeTorusPart ReeTag.F4 K m →
      x ∈ reeUnipPart ReeTag.F4 K m →
      t * (n * x * n) * t⁻¹ ∈ (reeUnipPart ReeTag.F4 K m).map
        (MulAut.conj n).toMonoidHom := by
    intro t x ht hx
    have h1 : n * t * n ∈ reeTorusPart ReeTag.F4 K m := by
      have := conj_torus (K := K) (m := m) W0 ht
      rwa [← hn, hni] at this
    have h2 := conj_unip_of_torus h1 hx
    refine ⟨_, h2, ?_⟩
    have e : (MulAut.conj n).toMonoidHom (n * t * n * x * (n * t * n)⁻¹) =
        n * (n * t * n * x * (n * t * n)⁻¹) * n⁻¹ := rfl
    change n * (n * t * n * x * (n * t * n)⁻¹) * n⁻¹ = _
    have : n * t * n * x * (n * t * n)⁻¹ = n * (t * (n * x * n) * t⁻¹) * n := by
      rw [mul_inv_rev, mul_inv_rev, hni]
      calc n * t * n * x * (n * (t⁻¹ * n)) = n * t * (n * x * n) * (t⁻¹ * n) := by group
        _ = _ := by group
    rw [this, hni]
    calc n * (n * (t * (n * x * n) * t⁻¹) * n) * n = (n * n) * (t * (n * x * n) * t⁻¹) * (n * n) := by
          group
      _ = _ := by rw [hnn]; group
  refine ⟨u₁⁻¹, inv_mem hu₁, t₁ * (n * s₂ * n) * t₁⁻¹, hconjV ht₁ hs₂,
    t₁ * (n * c₂ * n) * (b₂' ), ?_, ?_⟩
  · have hc2' : n * c₂ * n ∈ reeTorusPart ReeTag.F4 K m := by
      have := conj_torus (K := K) (m := m) W0 hc₂
      rwa [← hn, hni] at this
    exact mul_mem (mul_mem ((nativeData ReeTag.F4.tag K).H_le_B ht₁) ((nativeData ReeTag.F4.tag K).H_le_B hc2')) hb₂'
  · have hw : relNrepHom K m w = b₁ * n * b₁' * (b₂ * n * b₂') := hr.symm
    rw [hw]
    have e1 : b₁ = u₁ * t₁ := he₁
    have e2 : b₁' * b₂ = s₂ * c₂ := he₂
    calc u₁⁻¹ * (b₁ * n * b₁' * (b₂ * n * b₂')) = u₁⁻¹ * b₁ * n * (b₁' * b₂) * n * b₂' := by group
      _ = t₁ * n * (s₂ * c₂) * n * b₂' := by rw [e1, e2]; group
      _ = t₁ * ((n * s₂ * n) * (n * c₂ * n)) * b₂' := by
          have key : n * (s₂ * c₂) * n = (n * s₂ * n) * (n * c₂ * n) := by
            calc n * (s₂ * c₂) * n = n * s₂ * (n * n) * c₂ * n := by rw [hnn]; group
              _ = _ := by group
          calc t₁ * n * (s₂ * c₂) * n * b₂' = t₁ * (n * (s₂ * c₂) * n) * b₂' := by group
            _ = _ := by rw [key]
      _ = (t₁ * (n * s₂ * n) * t₁⁻¹) * (t₁ * (n * c₂ * n) * b₂') := by group

end CFSG.LeanEval.Ore.RepCell
