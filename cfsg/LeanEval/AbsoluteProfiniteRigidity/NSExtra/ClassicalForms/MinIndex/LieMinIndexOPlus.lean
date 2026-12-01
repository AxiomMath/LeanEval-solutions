module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.MaxClassDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.MaxClassCongr
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.OrbitBound
public import CFSG.Open.StatedDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.OPlusUnipotent

/-!
# Minimal index of the orthogonal groups (node M-O)

`q ^ n ≤ 4 m(G)²` for `G = PΩ_{2n+1}(q)` (`StatedQuadOdd n K`), `PΩ⁺_{2n}(q)` (`StatedQuadPlus n K`)
and `PΩ⁻_{2n}(q)` (`StatedQuadMinus n K b c`), as `CFSG.Open.StatedProj (CFSG.Open.StatedOmega Q)`.
Landazuri–Seitz in permutation form: for an isotropic vector `e` (a coordinate vector of the
hyperbolic part) with partner `f`, `W = ⟨e, f⟩^⊥` (dimension `N - 2`), the Siegel/Eichler
transformations `x_w : e ↦ e, v ↦ v + B(v, e)·w ... ` (`w ∈ W`; the unipotent radical of the
stabiliser of `⟨e⟩`) form an elementary abelian group `Z ≅ W` inside `Ω` (they are commutators),
and `L ⊇ Ω(W)` acts on `Z` as on `W`. The characters of `W` are `w ↦ Tr(B(u, w))`, `u ∈ W`, and
`Ω(W)` (dimension `≥ 5` for `n ≥ 3`… or use the full stabiliser `SO(W)` intersected with `Ω`)
has orbits on nonzero `u` of size `≥ q^{N-3}/2` (`N = dim`, vectors of a fixed norm), which is
`≥ q^{n/2}/2`. Each of the three theorems may be done separately.
-/

@[expose] public section

namespace RandomGeneration

namespace OPlus

open Matrix

variable {K : Type} [Field K] {n : ℕ}

/-- The projective group `PΩ⁺_{2n}(K)`. -/
abbrev Gq (K : Type) [Field K] (n : ℕ) : Type :=
  CFSG.Open.StatedProj (Om K n)

/-- The image of `lamHom j` in the projective group (for `3 ≤ n`). -/
def zeta (hn : 3 ≤ n) (j : Fin n) : Multiplicative (Fin n → K) →* Gq K n :=
  (QuotientGroup.mk' _).comp ((lamHom K n j).codRestrict (Om K n)
    (fun w => by simpa using lamHom_mem hn j (Multiplicative.toAdd w)))

/-- The image of a Levi element in the projective group. -/
def levQ (g : GL (Fin n) K) (hg : levHom K n g ∈ Om K n) : Gq K n :=
  QuotientGroup.mk ⟨levHom K n g, hg⟩

theorem levQ_conj (hn : 3 ≤ n) (j : Fin n) (g : GL (Fin n) K) (hg : levHom K n g ∈ Om K n)
    (hgj : (g : Matrix _ _ K) *ᵥ Pi.single j 1 = Pi.single j 1) (w : Multiplicative (Fin n → K)) :
    levQ g hg * zeta hn j w * (levQ g hg)⁻¹ =
      zeta hn j (Multiplicative.ofAdd ((g : Matrix _ _ K) *ᵥ Multiplicative.toAdd w)) := by
  unfold levQ zeta
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  apply Subtype.ext
  have := levHom_conj_lamHom j g hgj (Multiplicative.toAdd w)
  simpa using this

theorem zeta_comm (hn : 3 ≤ n) (j : Fin n) (x y : Gq K n)
    (hx : x ∈ (zeta hn j).range) (hy : y ∈ (zeta hn j).range) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [← map_mul, ← map_mul, mul_comm]

theorem zeta_pow (hn : 3 ≤ n) (j : Fin n) (p : ℕ) [CharP K p] (x : Gq K n)
    (hx : x ∈ (zeta hn j).range) : x ^ p = 1 := by
  obtain ⟨a, rfl⟩ := hx
  rw [← map_pow]
  have : a ^ p = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    ext k
    simp [nsmul_eq_mul]
  rw [this, map_one]

theorem zeta_single_self (hn : 3 ≤ n) (j : Fin n) (u : K) :
    zeta hn j (Multiplicative.ofAdd (Pi.single j u)) = 1 := by
  have h0 : bmat j (Pi.single j u : Fin n → K) = 0 := by
    ext a b
    simp only [bmat, Matrix.sub_apply, vecMulVec_apply, Matrix.zero_apply]
    by_cases ha : a = j <;> by_cases hb : b = j <;> simp [Pi.single_apply, ha, hb]
  have : lamHom K n j (Multiplicative.ofAdd (Pi.single j u)) = 1 := by
    ext1
    rw [lamHom_val, h0]
    simp [fromBlocks_one]
  unfold zeta
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  rw [← QuotientGroup.mk_one]
  congr 1
  exact Subtype.ext this

theorem zeta_single_ne_one (hn : 3 ≤ n) (j k : Fin n) (hkj : k ≠ j) :
    zeta hn j (Multiplicative.ofAdd (Pi.single k (1 : K))) ≠ 1 := by
  intro h
  simp only [zeta, MonoidHom.comp_apply, MonoidHom.codRestrict_apply,
    QuotientGroup.mk'_apply] at h
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h
  obtain ⟨c, hc⟩ := h
  have := congrArg (fun A : GL (Fin n ⊕ Fin n) K => A.val (Sum.inl k) (Sum.inr j)) hc
  simp [lamHom_val, bmat, vecMulVec_apply, Pi.single_apply, hkj, Matrix.GeneralLinearGroup.scalar,
    Matrix.scalar_apply, Matrix.diagonal_apply] at this

theorem levQ_conj_mem (hn : 3 ≤ n) (j : Fin n) (g : GL (Fin n) K) (hg : levHom K n g ∈ Om K n)
    (hgj : (g : Matrix _ _ K) *ᵥ Pi.single j 1 = Pi.single j 1) (h : Gq K n)
    (hh : h ∈ (zeta hn j).range) : levQ g hg * h * (levQ g hg)⁻¹ ∈ (zeta hn j).range := by
  obtain ⟨w, rfl⟩ := hh
  rw [levQ_conj hn j g hg hgj]
  exact ⟨_, rfl⟩

theorem levQ_inv (g : GL (Fin n) K) (hg : levHom K n g ∈ Om K n)
    (hg' : levHom K n g⁻¹ ∈ Om K n) : levQ g⁻¹ hg' = (levQ g hg)⁻¹ := by
  unfold levQ
  rw [← QuotientGroup.mk_inv]
  congr 1

theorem levQ_mem_normalizer (hn : 3 ≤ n) (j : Fin n) (g : GL (Fin n) K)
    (hg : levHom K n g ∈ Om K n)
    (hgj : (g : Matrix _ _ K) *ᵥ Pi.single j 1 = Pi.single j 1) :
    levQ g hg ∈ Subgroup.normalizer (((zeta hn j).range : Subgroup (Gq K n)) : Set (Gq K n)) := by
  have hg' : levHom K n g⁻¹ ∈ Om K n := by rw [map_inv]; exact inv_mem hg
  have hgj' : ((g⁻¹ : GL (Fin n) K) : Matrix _ _ K) *ᵥ Pi.single j 1 = Pi.single j 1 := by
    conv_lhs => rw [← hgj]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => levQ_conj_mem hn j g hg hgj h hh, fun hh => ?_⟩
  have := levQ_conj_mem hn j g⁻¹ hg' hgj' _ hh
  rw [levQ_inv g hg hg'] at this
  simpa [mul_assoc] using this

/-- The coordinate embedding `K → (Fin n → K)` as a homomorphism of multiplicative groups. -/
def sing (n : ℕ) (K : Type) [Field K] (i : Fin n) :
    Multiplicative K →* Multiplicative (Fin n → K) where
  toFun u := Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd u))
  map_one' := by apply Multiplicative.toAdd.injective; simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp [Pi.single_add]

/-- A nontrivial character of `Z` is nontrivial on a coordinate subgroup `i ≠ j`. -/
theorem exists_nontrivial (hn : 3 ≤ n) (j : Fin n) (p : ℕ) [Fact p.Prime]
    (χ : (zeta (K := K) hn j).range →* Multiplicative (ZMod p))
    (hχ : χ ≠ 1) :
    ∃ i : Fin n, i ≠ j ∧ (χ.comp (MonoidHom.rangeRestrict (zeta (K := K) hn j))).comp (sing n K i) ≠ 1 := by
  by_contra hcon
  push Not at hcon
  apply hχ
  set Θ := χ.comp (MonoidHom.rangeRestrict (zeta (K := K) hn j)) with hΘ
  have hall : ∀ w : Multiplicative (Fin n → K), Θ w = 1 := by
    intro w
    have hw : w = ∏ k, sing n K k (Multiplicative.ofAdd (Multiplicative.toAdd w k)) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      simp [sing]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_prod]
    apply Finset.prod_eq_one
    intro k _
    by_cases hk : k = j
    · subst hk
      have h1 : MonoidHom.rangeRestrict (zeta hn k) (sing n K k (Multiplicative.ofAdd (Multiplicative.toAdd w k))) = 1 :=
        Subtype.ext (zeta_single_self hn k _)
      rw [hΘ, MonoidHom.comp_apply, h1, map_one]
    · have := hcon k hk
      exact DFunLike.congr_fun this _
  ext ⟨z, w, rfl⟩
  exact hall w

section orbit

variable [Fintype K]

/-- Counting conjugates of a nonzero character of `Z` under Levi elements. -/
theorem orbit_count (hn : 3 ≤ n) (j : Fin n) (p : ℕ) [Fact p.Prime]
    (χ : (zeta (K := K) hn j).range →* Multiplicative (ZMod p)) (hχ : χ ≠ 1) :
    Fintype.card K ^ (n - 2) ≤ Set.ncard {ψ : (zeta (K := K) hn j).range →* Multiplicative (ZMod p) |
      ∃ g ∈ Subgroup.normalizer (((zeta (K := K) hn j).range : Subgroup (Gq K n)) : Set (Gq K n)),
        ∀ (z : (zeta (K := K) hn j).range)
          (h : g * (z : Gq K n) * g⁻¹ ∈ (zeta (K := K) hn j).range), ψ z = χ ⟨_, h⟩} := by
  classical
  obtain ⟨i, hij, hρ⟩ := exists_nontrivial hn j p χ hχ
  set Θ := χ.comp (MonoidHom.rangeRestrict (zeta (K := K) hn j)) with hΘ
  let T := {k : Fin n // k ≠ i ∧ k ≠ j}
  let tt : (T → K) → Fin n → K := fun t k => if h : k ≠ i ∧ k ≠ j then t ⟨k, h⟩ else 0
  have tti : ∀ t, tt t i = 0 := fun t => by simp [tt]
  have ttj : ∀ t, tt t j = 0 := fun t => by simp [tt]
  have ttl : ∀ t (l : T), tt t l.1 = t l := fun t l => by simp [tt, l.2]
  let M : (T → K) → GL (Fin n) K := fun t =>
    unipt (Pi.single i (1 : K)) (tt t) (by simpa using tti t)
  have hM : ∀ t, levHom K n (M t) ∈ Om K n := fun t => levHom_unipt_mem hij (tt t) (tti t) (ttj t)
  have hMj : ∀ t, ((M t : GL (Fin n) K) : Matrix _ _ K) *ᵥ Pi.single j 1 = Pi.single j 1 := by
    intro t
    simp only [M]
    rw [unipt_mulVec]
    simp [ttj]
  let e : (T → K) → Gq K n := fun t => levQ (M t) (hM t)
  let c : (T → K) → (zeta (K := K) hn j).range →* (zeta (K := K) hn j).range := fun t =>
    { toFun := fun z => ⟨e t * z * (e t)⁻¹, levQ_conj_mem hn j _ (hM t) (hMj t) z z.2⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by intro a b; apply Subtype.ext; simp [mul_assoc] }
  let ψ : (T → K) → ((zeta (K := K) hn j).range →* Multiplicative (ZMod p)) := fun t =>
    χ.comp (c t)
  have key : ∀ t (l : T) (s : K), c t (MonoidHom.rangeRestrict (zeta (K := K) hn j)
      (sing n K l.1 (Multiplicative.ofAdd s))) =
      MonoidHom.rangeRestrict (zeta (K := K) hn j)
        (sing n K l.1 (Multiplicative.ofAdd s) * sing n K i (Multiplicative.ofAdd (t l * s))) := by
    intro t l s
    apply Subtype.ext
    show e t * zeta hn j (sing n K l.1 (Multiplicative.ofAdd s)) * (e t)⁻¹ = _
    rw [levQ_conj hn j _ (hM t) (hMj t)]
    show _ = zeta hn j (_ * _)
    congr 1
    apply Multiplicative.toAdd.injective
    simp only [M, toAdd_ofAdd, toAdd_mul, sing, MonoidHom.coe_mk, OneHom.coe_mk, unipt_mulVec]
    ext a
    by_cases ha : a = i <;> simp [ha, Pi.single_apply, ttl, dotProduct_single]
  have hψ : ∀ t (l : T) (s : K), ψ t (MonoidHom.rangeRestrict (zeta (K := K) hn j)
      (sing n K l.1 (Multiplicative.ofAdd s))) =
      Θ (sing n K l.1 (Multiplicative.ofAdd s)) * Θ (sing n K i (Multiplicative.ofAdd (t l * s))) := by
    intro t l s
    show χ (c t _) = _
    rw [key, map_mul, map_mul]
    rfl
  have hinj : Function.Injective ψ := by
    intro t t' h
    funext l
    by_contra hne
    apply hρ
    have hall : ∀ u : K, Θ (sing n K i (Multiplicative.ofAdd u)) = 1 := by
      intro u
      have hd : t l - t' l ≠ 0 := sub_ne_zero.2 hne
      set s := u / (t l - t' l) with hs
      have h1 := congrArg (fun f => f (MonoidHom.rangeRestrict (zeta (K := K) hn j)
        (sing n K l.1 (Multiplicative.ofAdd s)))) h
      simp only [hψ] at h1
      have h2 := mul_left_cancel h1
      have h3 : t l * s = t' l * s + u := by
        rw [hs]; field_simp; ring
      rw [h3, ofAdd_add, map_mul, map_mul] at h2
      exact mul_left_cancel (a := Θ (sing n K i (Multiplicative.ofAdd (t' l * s))))
        (h2.trans (mul_one _).symm)
    ext x
    exact hall (Multiplicative.toAdd x)
  have hfin : Finite ((zeta (K := K) hn j).range →* Multiplicative (ZMod p)) :=
    Finite.of_injective (fun f => (f : (zeta (K := K) hn j).range → Multiplicative (ZMod p)))
      DFunLike.coe_injective
  have hsub : Set.range ψ ⊆ {ψ : (zeta (K := K) hn j).range →* Multiplicative (ZMod p) |
      ∃ g ∈ Subgroup.normalizer (((zeta (K := K) hn j).range : Subgroup (Gq K n)) : Set (Gq K n)),
        ∀ (z : (zeta (K := K) hn j).range)
          (h : g * (z : Gq K n) * g⁻¹ ∈ (zeta (K := K) hn j).range), ψ z = χ ⟨_, h⟩} := by
    rintro _ ⟨t, rfl⟩
    exact ⟨e t, levQ_mem_normalizer hn j _ (hM t) (hMj t), fun z h => rfl⟩
  refine le_trans ?_ (Set.ncard_le_ncard hsub (Set.toFinite _))
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun]
  have hT : Fintype.card T = n - 2 := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun k : Fin n => k ≠ i ∧ k ≠ j) = Finset.univ \ {i, j} := by
      ext k; simp
    rw [this, Finset.card_univ_diff, Finset.card_pair hij, Fintype.card_fin]
  rw [hT]

end orbit

end OPlus

/-- **Node M-O2**: `q ^ n ≤ 4 m(PΩ⁺_{2n}(q))²`. -/
theorem pomegaPlus_card_pow_le_minMaxIndex (K : Type) [Field K] [Fintype K] (n : ℕ) (hn : 4 ≤ n)
    [IsSimpleGroup (CFSG.Open.StatedProj (CFSG.Open.StatedOmega (CFSG.Open.StatedQuadPlus n K)))] :
    Fintype.card K ^ n ≤ 4 * minMaxIndex
      (CFSG.Open.StatedProj (CFSG.Open.StatedOmega (CFSG.Open.StatedQuadPlus n K))) ^ 2 := by
  classical
  have h3 : 3 ≤ n := by omega
  let j : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨1, by omega⟩
  have hkj : k ≠ j := by simp [k, j, Fin.ext_iff]
  obtain ⟨m, hp, -⟩ := FiniteField.card K (ringChar K)
  haveI : Fact (ringChar K).Prime := ⟨hp⟩
  haveI : CharP K (ringChar K) := ringChar.charP K
  have hbound : Fintype.card K ^ (n - 2) + 1 ≤ minMaxIndex
      (CFSG.Open.StatedProj (CFSG.Open.StatedOmega (CFSG.Open.StatedQuadPlus n K))) := by
    apply le_minMaxIndex_of_faithful
    intro Ω _ _ _
    refine le_card_of_character_orbits (ringChar K) (OPlus.zeta (K := K) h3 j).range
      (Subgroup.normalizer (((OPlus.zeta (K := K) h3 j).range : Subgroup (OPlus.Gq K n)) :
        Set (OPlus.Gq K n))) ?_ ?_ ?_ le_rfl _ ?_
    · intro h
      apply OPlus.zeta_single_ne_one h3 j k hkj (K := K)
      have : OPlus.zeta (K := K) h3 j (Multiplicative.ofAdd (Pi.single k (1 : K))) ∈
          (OPlus.zeta (K := K) h3 j).range := ⟨_, rfl⟩
      rw [h] at this
      exact this
    · exact fun x hx y hy => OPlus.zeta_comm h3 j x y hx hy
    · exact fun z hz => OPlus.zeta_pow h3 j (ringChar K) z hz
    · exact fun χ hχ => OPlus.orbit_count h3 j (ringChar K) χ hχ
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have h1 : Fintype.card K ^ n ≤ (Fintype.card K ^ (n - 2)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hq (by omega)
  have h2 : (Fintype.card K ^ (n - 2)) ^ 2 ≤ minMaxIndex
      (CFSG.Open.StatedProj (CFSG.Open.StatedOmega (CFSG.Open.StatedQuadPlus n K))) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

end RandomGeneration
