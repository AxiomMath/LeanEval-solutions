module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.PivotAny

/-!
# Over `𝔽₂`: the Siegel radicals `{E(e₀,w)}`, `{E(f₀,w)}` lie in `Ω`

Without a torus element `β ≠ 1`, write `E(e,v) = [t_v, E(e,w')]` for the orthogonal transvection
`t_v : x ↦ x + B(x,v)v` (`Q(v) = 1`) and `w'` with `B(w',v) = 1`, then use that the nonsingular
vectors of `W = ⟨e₀,f₀⟩^⊥` generate it additively.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]


theorem act_ext {A B : GL (Idx m) K} (h : ∀ x, act A x = act B x) : A = B := by
  refine Units.ext (Matrix.ext_of_mulVec_single fun i => ?_)
  exact h (Pi.single i 1)

theorem conj_eichGL (b c : K) {k : GL (Idx m) K} (hk : k ∈ IsoG (Q m K b c))
    (e w : Idx m → K) (he : Q m K b c e = 0) (hew : Bf b c e w = 0) (hke : act k e = e)
    (hew' : Bf b c e (act k w) = 0) :
    k * eichGL b c e w he hew * k⁻¹ = eichGL b c e (act k w) he hew' := by
  apply act_ext
  intro x
  rw [act_mul, act_mul, act_eichGL, act_eichGL]
  unfold eichFun
  have hy : act k (act k⁻¹ x) = x := act_act_inv k x
  have h1 : Bf b c (act k⁻¹ x) e = Bf b c x e := by
    have := Bf_act_of_mem (b := b) (c := c) hk (act k⁻¹ x) e
    rw [hke, hy] at this; exact this.symm
  have h2 : Bf b c (act k⁻¹ x) w = Bf b c x (act k w) := by
    have := Bf_act_of_mem (b := b) (c := c) hk (act k⁻¹ x) w
    rw [hy] at this; exact this.symm
  have h3 : Q m K b c (act k w) = Q m K b c w := Q_act_of_mem b c hk w
  rw [act_sub, act_sub, act_add, act_smul, act_smul, act_smul, hke, hy, h1, h2, h3]

theorem eq_zero_or_one_of_card_two (h : Nat.card K = 2) (r : K) : r = 0 ∨ r = 1 := by
  obtain ⟨x, y, hxy, hs⟩ := Nat.card_eq_two_iff.1 h
  have hm : ∀ a : K, a = x ∨ a = y := fun a => by
    have : a ∈ ({x, y} : Set K) := by rw [hs]; trivial
    simpa using this
  rcases hm 0 with h0 | h0 <;> rcases hm 1 with h1 | h1 <;> rcases hm r with hr | hr <;>
    first | exact absurd (h0.trans h1.symm) zero_ne_one | (left; exact hr.trans h0.symm) |
      (right; exact hr.trans h1.symm)

theorem char_two_of_card_two (h : Nat.card K = 2) : (2 : K) = 0 := by
  rcases eq_zero_or_one_of_card_two h (2 : K) with h0 | h1
  · exact h0
  · exfalso
    have : (1 : K) + 1 = 1 := by rw [one_add_one_eq_two]; exact h1
    exact one_ne_zero (by linear_combination this)

/-- the transvection `x ↦ x + B(x,v) v` -/
@[expose] def tvFun (b c : K) {n : ℕ} (v x : Idx n → K) : Idx n → K := x + Bf b c x v • v

theorem tvFun_tvFun (b c : K) {n : ℕ} (h2 : (2 : K) = 0) (v x : Idx n → K) :
    tvFun b c v (tvFun b c v x) = x := by
  unfold tvFun
  simp only [Bf_add_left, Bf_smul_left, Bf_self]
  rw [h2]
  simp only [zero_mul, mul_zero, add_zero]
  rw [add_assoc, ← two_smul K, h2, zero_smul, add_zero]

theorem Q_tvFun (b c : K) (h2 : (2 : K) = 0) {n : ℕ} (v x : Idx n → K) (hv : Q n K b c v = 1) :
    Q n K b c (tvFun b c v x) = Q n K b c x := by
  unfold tvFun
  rw [Q_add, Q_smul, Bf_smul_right, hv]
  linear_combination (Bf b c x v) ^ 2 * h2

theorem tvFun_add (b c : K) {n : ℕ} (v x y : Idx n → K) :
    tvFun b c v (x + y) = tvFun b c v x + tvFun b c v y := by
  unfold tvFun
  simp only [Bf_add_left, add_smul]
  module

theorem tvFun_smul (b c : K) {n : ℕ} (v : Idx n → K) (r : K) (x : Idx n → K) :
    tvFun b c v (r • x) = r • tvFun b c v x := by
  unfold tvFun
  simp only [Bf_smul_left, smul_add, smul_smul]

@[expose] noncomputable def tvLin (b c : K) {n : ℕ} (v : Idx n → K) :
    (Idx n → K) →ₗ[K] (Idx n → K) where
  toFun := tvFun b c v
  map_add' := tvFun_add b c v
  map_smul' := fun r x => tvFun_smul b c v r x

@[expose] noncomputable def tvGL (b c : K) (h2 : (2 : K) = 0) {n : ℕ} (v : Idx n → K) : GL (Idx n) K :=
  ⟨LinearMap.toMatrix' (tvLin b c v), LinearMap.toMatrix' (tvLin b c v), by
    rw [← LinearMap.toMatrix'_comp]
    have : (tvLin b c v).comp (tvLin b c v) = LinearMap.id :=
      LinearMap.ext (fun x => tvFun_tvFun b c h2 v x)
    rw [this, LinearMap.toMatrix'_id], by
    rw [← LinearMap.toMatrix'_comp]
    have : (tvLin b c v).comp (tvLin b c v) = LinearMap.id :=
      LinearMap.ext (fun x => tvFun_tvFun b c h2 v x)
    rw [this, LinearMap.toMatrix'_id]⟩

theorem act_tvGL (b c : K) (h2 : (2 : K) = 0) {n : ℕ} (v x : Idx n → K) :
    act (tvGL b c h2 v) x = tvFun b c v x := by
  unfold act tvGL
  exact LinearMap.toMatrix'_mulVec (tvLin b c v) x

theorem tvGL_inv (b c : K) (h2 : (2 : K) = 0) {n : ℕ} (v : Idx n → K) :
    (tvGL b c h2 v)⁻¹ = tvGL b c h2 v := Units.ext rfl

theorem tvGL_mem (b c : K) (h2 : (2 : K) = 0) {n : ℕ} (v : Idx n → K) (hv : Q n K b c v = 1) :
    tvGL b c h2 v ∈ IsoG (Q n K b c) := by
  rw [mem_isoG]
  intro x
  have := Q_tvFun b c h2 v x hv
  rw [← act_tvGL b c h2 v x] at this
  exact this

end CFSG.LeanEval.Ore.OmegaMinus
