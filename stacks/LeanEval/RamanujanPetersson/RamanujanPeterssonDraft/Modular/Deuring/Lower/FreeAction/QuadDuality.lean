module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.PerfectPairing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

set_option maxSynthPendingDepth 3

/-!
# Duality in `O / N` for a quadratic order `O = ℤ ⊕ ℤ ω` (helper for L-P2)

`O` a commutative ring with `ℤ`-basis `1, ω`, `ω² = s ω - m`. For `N ≠ 0` the form
`(z, w) ↦ y(z w) mod N` (`y` the `ω`-coordinate) is a perfect symmetric pairing on `A = O / N O`
(its Gram matrix in the basis `1, ω` is `[[0, 1], [1, s]]`, unimodular), and `y(z w) = 0 ∀ w` forces
`z = 0`. Hence for an ideal `I ∋ N`: `#Ann_A(I) = #(O / I)` and `Ann_A(Ann_A(I)) = I`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- a commutative ring with a `ℤ`-basis `1, ω` and `ω² = s ω - m`. -/
structure QBasis (O : Type*) [CommRing O] where
  ω : O
  s : ℤ
  m : ℤ
  basis : ∀ z : O, ∃! uv : ℤ × ℤ, z = (uv.1 : O) + (uv.2 : O) * ω
  rel : ω ^ 2 = (s : O) * ω - (m : O)

namespace QBasis

variable {O : Type*} [CommRing O] (Q : QBasis O)

/-- the `1`-coordinate. -/
def x (z : O) : ℤ := (Q.basis z).choose.1

/-- the `ω`-coordinate. -/
def y (z : O) : ℤ := (Q.basis z).choose.2

theorem eq_xy (z : O) : z = (Q.x z : O) + (Q.y z : O) * Q.ω := (Q.basis z).choose_spec.1

theorem coord_unique {z : O} {a b : ℤ} (h : z = (a : O) + (b : O) * Q.ω) :
    Q.x z = a ∧ Q.y z = b := by
  have := (Q.basis z).choose_spec.2 (a, b) h
  exact ⟨by rw [x, ← this], by rw [y, ← this]⟩

theorem x_add (a b : ℤ) : Q.x ((a : O) + (b : O) * Q.ω) = a := (Q.coord_unique rfl).1
theorem y_add (a b : ℤ) : Q.y ((a : O) + (b : O) * Q.ω) = b := (Q.coord_unique rfl).2

theorem x_add' (z w : O) : Q.x (z + w) = Q.x z + Q.x w := by
  have h : z + w = ((Q.x z + Q.x w : ℤ) : O) + ((Q.y z + Q.y w : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z, Q.eq_xy w]
    push_cast; ring
  exact (Q.coord_unique h).1

theorem y_add' (z w : O) : Q.y (z + w) = Q.y z + Q.y w := by
  have h : z + w = ((Q.x z + Q.x w : ℤ) : O) + ((Q.y z + Q.y w : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z, Q.eq_xy w]
    push_cast; ring
  exact (Q.coord_unique h).2

theorem y_mul_int (n : ℤ) (z : O) : Q.y ((n : O) * z) = n * Q.y z := by
  have h : (n : O) * z = ((n * Q.x z : ℤ) : O) + ((n * Q.y z : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z]
    push_cast; ring
  exact (Q.coord_unique h).2

theorem x_mul_int (n : ℤ) (z : O) : Q.x ((n : O) * z) = n * Q.x z := by
  have h : (n : O) * z = ((n * Q.x z : ℤ) : O) + ((n * Q.y z : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z]
    push_cast; ring
  exact (Q.coord_unique h).1

/-- `z = 0` iff both coordinates vanish. -/
theorem eq_zero_of_coords {z : O} (hx : Q.x z = 0) (hy : Q.y z = 0) : z = 0 := by
  rw [Q.eq_xy z, hx, hy]; simp

/-- the second coordinate of `z * ω`: `y (z ω) = x z + s y z`. -/
theorem y_mul_omega (z : O) : Q.y (z * Q.ω) = Q.x z + Q.s * Q.y z := by
  have h : z * Q.ω = ((-(Q.m * Q.y z) : ℤ) : O) + ((Q.x z + Q.s * Q.y z : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z]
    push_cast
    linear_combination (Q.y z : O) * Q.rel
  exact (Q.coord_unique h).2

/-- non-degeneracy: if `y (r z) = 0` for `r = 1, ω` then `z = 0`... modulo `N`. -/
theorem nondeg_mod {N : ℤ} {z : O} (h1 : N ∣ Q.y z) (h2 : N ∣ Q.y (z * Q.ω)) :
    N ∣ Q.x z ∧ N ∣ Q.y z := by
  refine ⟨?_, h1⟩
  rw [Q.y_mul_omega] at h2
  have : N ∣ Q.s * Q.y z := Dvd.dvd.mul_left h1 _
  exact (dvd_add_left this).1 h2

end QBasis

open QBasis

variable {O : Type*} [CommRing O] (Q : QBasis O) (N : ℕ) [NeZero N]

/-- the ideal `N O`. -/
abbrev nIdeal : Ideal O := Ideal.span {(N : O)}

/-- `A = O / N O`. -/
abbrev QuotN := O ⧸ (nIdeal N : Ideal O)

theorem mem_nIdeal_iff {z : O} : z ∈ (nIdeal N : Ideal O) ↔ (N : ℤ) ∣ Q.x z ∧ (N : ℤ) ∣ Q.y z := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, rfl⟩
    have h1 := Q.x_mul_int (N : ℤ) r
    have h2 := Q.y_mul_int (N : ℤ) r
    have e : r * (N : O) = ((N : ℤ) : O) * r := by push_cast; ring
    rw [e, h1, h2]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(a : O) + (b : O) * Q.ω, ?_⟩
    conv_rhs => rw [Q.eq_xy z, ha, hb]
    push_cast; ring

/-- the `ω`-coordinate mod `N` on `A`. -/
def yN (a : QuotN N (O := O)) : ZMod N :=
  (Q.y (Ideal.Quotient.mk_surjective a).choose : ZMod N)

theorem yN_mk (z : O) : yN Q N (Ideal.Quotient.mk _ z) = (Q.y z : ZMod N) := by
  unfold yN
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (nIdeal N : Ideal O) z)).choose_spec
  set w := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (nIdeal N : Ideal O) z)).choose
  have : w - z ∈ (nIdeal N : Ideal O) := by
    rw [← Ideal.Quotient.eq]; exact h
  have hy : (N : ℤ) ∣ Q.y (w - z) := ((mem_nIdeal_iff Q N).1 this).2
  have : Q.y w - Q.y z = Q.y (w - z) := by
    have := Q.y_add' (w - z) z
    rw [sub_add_cancel] at this
    linarith
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  rw [← this] at hy
  have := dvd_neg.2 hy
  simpa using this

theorem yN_add (a b : QuotN N (O := O)) : yN Q N (a + b) = yN Q N a + yN Q N b := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_add, yN_mk, yN_mk, yN_mk, Q.y_add']
  push_cast; rfl

theorem yN_zero : yN Q N (0 : QuotN N (O := O)) = 0 := by
  have := yN_mk Q N (0 : O)
  rw [map_zero] at this
  rw [this]
  have : Q.y (0 : O) = 0 := by
    have := Q.y_add' 0 0
    simp at this; exact this
  simp [this]

theorem yN_neg (a : QuotN N (O := O)) : yN Q N (-a) = - yN Q N a := by
  have h := yN_add Q N a (-a)
  rw [add_neg_cancel, yN_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- **Non-degeneracy**: `y (g h) = 0 ∀ h` forces `g = 0` in `O / N O`. -/
theorem eq_zero_of_yN_mul_eq_zero {g : QuotN N (O := O)} (h : ∀ h' : QuotN N (O := O), yN Q N (g * h') = 0) :
    g = 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective g
  have h1 := h (Ideal.Quotient.mk _ 1)
  have h2 := h (Ideal.Quotient.mk _ Q.ω)
  rw [← map_mul, mul_one, yN_mk, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  rw [← map_mul, yN_mk, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  obtain ⟨hx, hy⟩ := Q.nondeg_mod h1 h2
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nIdeal_iff Q N]
  exact ⟨hx, hy⟩

/-- the parametrisation `(ZMod N)² → O / N O`, `(u, v) ↦ u + v ω`. -/
def fN (u v : ZMod N) : QuotN N (O := O) :=
  Ideal.Quotient.mk (nIdeal N : Ideal O) ((u.val : O) + (v.val : O) * Q.ω)

include Q in
theorem fN_bijective : Function.Bijective (fun p : ZMod N × ZMod N => fN Q N p.1 p.2) := by
  constructor
  · rintro ⟨u, v⟩ ⟨u', v'⟩ h
    simp only [fN] at h
    rw [Ideal.Quotient.eq, mem_nIdeal_iff Q N] at h
    have e : ((u.val : ℕ) : O) + ((v.val : ℕ) : O) * Q.ω - (((u'.val : ℕ) : O) + ((v'.val : ℕ) : O) * Q.ω) =
        ((((u.val : ℤ) - u'.val : ℤ)) : O) + ((((v.val : ℤ) - v'.val : ℤ)) : O) * Q.ω := by
      push_cast; ring
    rw [e, Q.x_add, Q.y_add] at h
    obtain ⟨h1, h2⟩ := h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
    simp at h1 h2
    exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
  · intro a
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℤ, z = (a : O) + (b : O) * Q.ω := ⟨Q.x z, Q.y z, Q.eq_xy z⟩
    refine ⟨((a : ZMod N), (b : ZMod N)), ?_⟩
    simp only [fN]
    rw [Ideal.Quotient.eq, mem_nIdeal_iff Q N]
    have this : (((a : ZMod N).val : ℕ) : O) + (((b : ZMod N).val : ℕ) : O) * Q.ω -
        ((a : O) + (b : O) * Q.ω) =
        ((((a : ZMod N).val : ℤ) - a : ℤ) : O) + ((((b : ZMod N).val : ℤ) - b : ℤ) : O) * Q.ω := by
      push_cast; ring
    rw [this, Q.x_add, Q.y_add]
    refine ⟨?_, ?_⟩ <;>
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp

include Q in
theorem finite_quotN : Finite (QuotN N (O := O)) :=
  Finite.of_surjective _ (fN_bijective Q N).2

include Q in
theorem card_quotN : Nat.card (QuotN N (O := O)) = N ^ 2 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (fN_bijective Q N)), Nat.card_prod, Nat.card_zmod]
  ring

/-- the pairing `Φ g h = exp(2πi y(g h)/N)`. -/
def pairΦ : Multiplicative (QuotN N (O := O)) →*
    (Multiplicative (QuotN N (O := O)) →* ℂˣ) where
  toFun g :=
    { toFun := fun h => Circle.toUnits (ZMod.toCircle (yN Q N (g.toAdd * h.toAdd)))
      map_one' := by simp [yN_zero]
      map_mul' := fun h₁ h₂ => by
        simp [mul_add, yN_add, AddChar.map_add_eq_mul] }
  map_one' := by
    ext h
    simp [yN_zero]
  map_mul' g₁ g₂ := by
    ext h
    simp [add_mul, yN_add, AddChar.map_add_eq_mul]

theorem pairΦ_apply (g h : Multiplicative (QuotN N (O := O))) :
    pairΦ Q N g h = Circle.toUnits (ZMod.toCircle (yN Q N (g.toAdd * h.toAdd))) := rfl

theorem pairΦ_eq_one_iff (g h : Multiplicative (QuotN N (O := O))) :
    pairΦ Q N g h = 1 ↔ yN Q N (g.toAdd * h.toAdd) = 0 := by
  rw [pairΦ_apply]
  constructor
  · intro hh
    have : ZMod.toCircle (yN Q N (g.toAdd * h.toAdd)) = 1 := by
      have := congrArg (fun u : ℂˣ => (u : ℂ)) hh
      simpa [Circle.ext_iff] using this
    have h0 : ZMod.toCircle (yN Q N (g.toAdd * h.toAdd)) = ZMod.toCircle (0 : ZMod N) := by
      rw [this]; simp
    exact ZMod.injective_toCircle h0
  · intro hh
    rw [hh]; simp

theorem pairΦ_injective : Function.Injective (pairΦ Q N (O := O)) := by
  intro g g' hgg
  have hd : g.toAdd + -g'.toAdd = 0 := by
    apply eq_zero_of_yN_mul_eq_zero Q N
    intro h'
    have h1 := (pairΦ_eq_one_iff Q N (g * g'⁻¹) (Multiplicative.ofAdd h')).1 (by
      rw [map_mul, map_inv, hgg]
      simp)
    simpa using h1
  have : g.toAdd = g'.toAdd := by
    have := add_neg_eq_zero.1 hd
    exact this
  exact this

theorem pairΦ_symm (g h : Multiplicative (QuotN N (O := O))) :
    pairΦ Q N g h = pairΦ Q N h g := by
  rw [pairΦ_apply, pairΦ_apply, mul_comm]

/-- the subgroup of `Multiplicative A` attached to the image of an ideal. -/
def ideSub (I : Ideal O) : Subgroup (Multiplicative (QuotN N (O := O))) :=
  ((I.map (Ideal.Quotient.mk (nIdeal N : Ideal O))).toAddSubgroup).toSubgroup

theorem mem_perp_iff (I : Ideal O) (g : Multiplicative (QuotN N (O := O))) :
    g ∈ perp (pairΦ Q N) (ideSub N I) ↔ ∀ a ∈ I, Ideal.Quotient.mk (nIdeal N : Ideal O) a * g.toAdd = 0 := by
  constructor
  · intro hg a ha
    rw [mul_comm]
    apply eq_zero_of_yN_mul_eq_zero Q N
    intro h'
    have hm : Ideal.Quotient.mk (nIdeal N : Ideal O) a * h' ∈
        I.map (Ideal.Quotient.mk (nIdeal N : Ideal O)) :=
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
    have := (pairΦ_eq_one_iff Q N g (Multiplicative.ofAdd _)).1
      (hg (Multiplicative.ofAdd (Ideal.Quotient.mk (nIdeal N : Ideal O) a * h')) hm)
    simpa [mul_assoc] using this
  · intro hg h hh
    have hh' : h.toAdd ∈ I.map (Ideal.Quotient.mk (nIdeal N : Ideal O)) := hh
    rw [pairΦ_eq_one_iff]
    obtain ⟨a, ha, hah⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hh'
    rw [← hah, mul_comm, hg a ha]
    exact yN_zero Q N

include Q in
/-- **Counting.** For an ideal `I ∋ N`: `#Ann_{O/N}(I) = #(O / I)`. -/
theorem card_ann (I : Ideal O) (hI : (N : O) ∈ I) :
    Nat.card {z : QuotN N (O := O) // ∀ a ∈ I, Ideal.Quotient.mk (nIdeal N : Ideal O) a * z = 0} =
      Nat.card (O ⧸ I) := by
  haveI := finite_quotN Q N
  have h1 : Nat.card {z : QuotN N (O := O) // ∀ a ∈ I,
      Ideal.Quotient.mk (nIdeal N : Ideal O) a * z = 0} =
      Nat.card (perp (pairΦ Q N) (ideSub N I)) := by
    refine Nat.card_congr
      { toFun := fun z => ⟨Multiplicative.ofAdd z.1, (mem_perp_iff Q N I _).2 z.2⟩
        invFun := fun g => ⟨g.1.toAdd, (mem_perp_iff Q N I g.1).1 g.2⟩
        left_inv := fun z => rfl
        right_inv := fun g => rfl }
  rw [h1, card_perp (pairΦ Q N) (pairΦ_injective Q N)]
  have h2 : Nat.card (Multiplicative (QuotN N (O := O)) ⧸ ideSub N I) =
      Nat.card (QuotN N (O := O) ⧸ (I.map (Ideal.Quotient.mk (nIdeal N : Ideal O)))) := by
    show (ideSub N I).index = _
    unfold ideSub
    rw [AddSubgroup.index_toSubgroup]
    rfl
  rw [h2]
  have hle : (nIdeal N : Ideal O) ≤ I := by
    rw [Ideal.span_le]; simpa using hI
  have e := (DoubleQuot.quotQuotEquivQuotSup (nIdeal N : Ideal O) I).toEquiv.trans
    (Ideal.quotEquivOfEq (sup_eq_right.2 hle)).toEquiv
  exact Nat.card_congr e

include Q in
/-- **Double annihilator.** For an ideal `I ∋ N`: `Ann(Ann(I)) = I` in `O / N O`. -/
theorem ann_ann (I : Ideal O) (x : QuotN N (O := O)) :
    (∀ z : QuotN N (O := O), (∀ a ∈ I, Ideal.Quotient.mk (nIdeal N : Ideal O) a * z = 0) →
      x * z = 0) ↔ x ∈ I.map (Ideal.Quotient.mk (nIdeal N : Ideal O)) := by
  haveI := finite_quotN Q N
  have key := mem_iff_forall_perp (pairΦ Q N) (pairΦ_injective Q N) (pairΦ_symm Q N)
    (ideSub N I) (Multiplicative.ofAdd x)
  have hx : Multiplicative.ofAdd x ∈ ideSub N I ↔ x ∈ I.map (Ideal.Quotient.mk (nIdeal N : Ideal O)) :=
    Iff.rfl
  rw [← hx, key]
  constructor
  · intro h g hg
    rw [pairΦ_eq_one_iff]
    have := h g.toAdd ((mem_perp_iff Q N I g).1 hg)
    simpa using (by rw [this]; exact yN_zero Q N : yN Q N (x * g.toAdd) = 0)
  · intro h z hz
    apply eq_zero_of_yN_mul_eq_zero Q N
    intro h'
    have hz' : Multiplicative.ofAdd (z * h') ∈ perp (pairΦ Q N) (ideSub N I) := by
      rw [mem_perp_iff]
      intro a ha
      show Ideal.Quotient.mk (nIdeal N : Ideal O) a * (z * h') = 0
      rw [← mul_assoc, hz a ha, zero_mul]
    have := (pairΦ_eq_one_iff Q N _ _).1 (h _ hz')
    simpa [mul_assoc] using this

end RamanujanPetersson
