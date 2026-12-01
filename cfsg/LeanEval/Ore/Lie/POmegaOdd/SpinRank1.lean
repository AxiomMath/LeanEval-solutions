module

public import LeanEval.Ore.Lie.POmegaOdd.SpinKer

/-!
# POmegaOdd: rank-one model

Coordinates (`r1e`, `r1f`, `r1m`) of the rank-one space `Ix 1` with quadratic form `Q = xy + z²`, formulas for `Q`, the bilinear form and the action of `GL (Ix 1) K` in these coordinates, used for the spinor-norm computations.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin

variable {K : Type} [Field K]

/-- Coordinates of the rank-one model `Q = xy + z²`. -/
abbrev r1e : Ix 1 := .inl 0
/-- Index of the basis vector `f₁` in the rank-one orthogonal space `Ix 1`. -/
abbrev r1f : Ix 1 := .inr (.inl 0)
/-- Index of the middle basis vector `z` in the rank-one orthogonal space `Ix 1`. -/
abbrev r1m : Ix 1 := .inr (.inr ())

theorem r1_ext {v w : Ix 1 → K} (h0 : v r1e = w r1e) (h1 : v r1f = w r1f)
    (h2 : v r1m = w r1m) : v = w := by
  funext i
  rcases i with i | i | i
  · have : i = 0 := Subsingleton.elim _ _
    subst this; exact h0
  · have : i = 0 := Subsingleton.elim _ _
    subst this; exact h1
  · cases i; exact h2

theorem r1_Q (v : Ix 1 → K) : StatedQuadOdd 1 K v = v r1e * v r1f + v r1m ^ 2 := by
  simp [StatedQuadOdd]

theorem r1_Bf (v w : Ix 1 → K) :
    Bf v w = v r1e * w r1f + v r1f * w r1e + 2 * (v r1m * w r1m) := by
  simp [Bf]

theorem r1_act (g : GL (Ix 1) K) (v : Ix 1 → K) (i : Ix 1) :
    act g v i = g i r1e * v r1e + g i r1f * v r1f + g i r1m * v r1m := by
  simp [act, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  ring


theorem single_r1 (i j : Ix 1) (c : K) : (Pi.single i c : Ix 1 → K) j = if j = i then c else 0 :=
  Pi.single_apply i c j

theorem eich_r1 (t : K) (v : Ix 1 → K) :
    eichFun (e1 0) (t • (Pi.single r1m 1 : Ix 1 → K)) v =
      fun i => (if i = r1e then v r1e - 2 * t * v r1m - t ^ 2 * v r1f else 0) +
        (if i = r1f then v r1f else 0) + (if i = r1m then v r1m + t * v r1f else 0) := by
  funext i
  have he1 : (e1 0 : Ix 1 → K) = Pi.single r1e 1 := rfl
  rcases i with i | i | i
  · have : i = 0 := by ext; have := i.2; omega
    subst this
    simp [eichFun, he1, r1_Bf, r1_Q, single_r1]
    ring
  · have : i = 0 := by ext; have := i.2; omega
    subst this
    simp [eichFun, he1, r1_Bf, r1_Q, single_r1]
  · cases i
    simp [eichFun, he1, r1_Bf, r1_Q, single_r1]
    ring

section Inv

variable [Finite K] [Invertible (2 : K)]

theorem Phi_fst_val (n : ℕ) (g : IsoGrp (StatedQuadOdd n K)) :
    (((Phi n g).1 : Kˣ) : K) = (g.1 : Matrix (Ix n) (Ix n) K).det := by
  have h3 : (Phi n g).1 = LinearEquiv.det (toLinEquiv (Ix n) K g.1) := by
    show (CFSG.ClassicalInvolution.detSpinorNorm (quadOdd_nondeg (K := K) n)
      (ogEquiv n g)).1 = _
    rw [CFSG.ClassicalInvolution.detSpinorNorm_apply, QuadraticMap.orthogonalDet_apply]
    rfl
  rw [h3, LinearEquiv.coe_det]
  have h5 : ((toLinEquiv (Ix n) K g.1 : (Ix n → K) ≃ₗ[K] (Ix n → K)) : (Ix n → K) →ₗ[K] (Ix n → K))
      = Matrix.toLin' (g.1 : Matrix (Ix n) (Ix n) K) := by
    ext v; simp [Matrix.toLin'_apply]
  rw [h5, LinearMap.det_toLin']

/-- The reflection in an anisotropic vector, as an element of the matrix isometry group. -/
@[expose] noncomputable def reflIso (n : ℕ) (v : Ix n → K) [Invertible (quadOdd n K v)] :
    IsoGrp (StatedQuadOdd n K) :=
  (ogEquiv n).symm (TauCeti.QuadraticMap.reflectionOrthogonal (quadOdd n K) v)

theorem act_reflIso (n : ℕ) (v : Ix n → K) [Invertible (quadOdd n K v)] (y : Ix n → K) :
    act (reflIso n v).1 y = y - (Bf v y / quadOdd n K v) • v := by
  rw [reflIso, act_symm_ogEquiv, TauCeti.QuadraticMap.coe_reflectionOrthogonal,
    TauCeti.QuadraticMap.reflection_apply_eq_sub_div, polar_quadOdd_eq_Bf]

theorem Phi_reflIso (n : ℕ) (v : Ix n → K) [Invertible (quadOdd n K v)] :
    Phi n (reflIso n v) =
      (-1, TauCeti.squareClassHom (unitOfInvertible (quadOdd n K v))) := by
  unfold Phi reflIso
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact CFSG.ClassicalInvolution.detSpinorNorm_reflectionOrthogonal _ v



/-- Rank one: an isometry of determinant `-1` fixing the singular vector `e₁` has
`Φ = (-1, 1)`. -/
theorem Phi_rank1_fix (h2 : (2 : K) ≠ 0) {h : GL (Ix 1) K} (hI : h ∈ IsoGrp (StatedQuadOdd 1 K))
    (hfix : act h (e1 0) = e1 0) (hdet : (h : Matrix (Ix 1) (Ix 1) K).det = -1) :
    Phi 1 ⟨h, hI⟩ = (-1, 1) := by
  have he1 : (e1 0 : Ix 1 → K) = Pi.single r1e 1 := rfl
  set x : Ix 1 → K := act h (Pi.single r1f 1) with hx
  set y : Ix 1 → K := act h (Pi.single r1m 1) with hy
  have hB := Bf_act_of_mem hI
  have hQ := Q_act_of_mem hI
  have hfix' : act h (Pi.single r1e 1) = Pi.single r1e 1 := by rw [← he1]; exact hfix
  have hx1 : x r1f = 1 := by
    have := hB (Pi.single r1f 1) (Pi.single r1e 1)
    rw [hfix', ← hx, r1_Bf, r1_Bf] at this
    simp [single_r1] at this
    linear_combination this
  have hy1 : y r1f = 0 := by
    have := hB (Pi.single r1m 1) (Pi.single r1e 1)
    rw [hfix', ← hy, r1_Bf, r1_Bf] at this
    simp [single_r1] at this
    linear_combination this
  have hxq : x r1e + x r1m ^ 2 = 0 := by
    have := hQ (Pi.single r1f 1)
    rw [← hx, r1_Q, r1_Q] at this
    simp [single_r1] at this
    linear_combination this - x r1e * hx1
  have hd : y r1m = 1 ∨ y r1m = -1 := by
    have := hQ (Pi.single r1m 1)
    rw [← hy, r1_Q, r1_Q, hy1] at this
    simp [single_r1] at this
    exact this
  have hyq : y r1m ^ 2 = 1 := by rcases hd with h | h <;> rw [h] <;> ring
  have hxy : y r1e + 2 * (x r1m * y r1m) = 0 := by
    have := hB (Pi.single r1f 1) (Pi.single r1m 1)
    rw [← hx, ← hy, r1_Bf, r1_Bf] at this
    simp [single_r1, hx1, hy1] at this
    linear_combination this
  have hv : ∀ v : Ix 1 → K, act h v =
      fun i => (Pi.single r1e (1 : K) : Ix 1 → K) i * v r1e + x i * v r1f + y i * v r1m := by
    intro v
    funext i
    rw [r1_act, entry_eq_act 1 h i r1e, entry_eq_act 1 h i r1f, entry_eq_act 1 h i r1m, hfix']
  have he : StatedQuadOdd 1 K (e1 0) = 0 := by rw [he1, r1_Q]; simp [single_r1]
  have hew : Bf (e1 0) ((x r1m * y r1m) • (Pi.single r1m 1 : Ix 1 → K)) = 0 := by
    rw [he1, r1_Bf]; simp [single_r1]
  have ha : x r1e = - x r1m ^ 2 := by linear_combination hxq
  have hb : y r1e = - 2 * x r1m * y r1m := by linear_combination hxy
  have hxv : ∀ i, x i = 0 ∨ i = r1e ∨ i = r1f ∨ i = r1m := by
    intro i; rcases i with i | i | i
    · right; left; congr; ext; have := i.2; omega
    · right; right; left; congr; ext; have := i.2; omega
    · right; right; right; rfl
  have hE : (eichGL (e1 0) ((x r1m * y r1m) • (Pi.single r1m 1 : Ix 1 → K)) he hew) ∈
      IsoGrp (StatedQuadOdd 1 K) := eichGL_mem_iso _ _ he hew
  have hmain : ∀ v : Ix 1 → K, act h v =
      fun i => (Pi.single r1e (1 : K) : Ix 1 → K) i * v r1e + x i * v r1f + y i * v r1m := hv
  rcases hd with hd1 | hd1
  · exfalso
    have hhE : (⟨h, hI⟩ : IsoGrp (StatedQuadOdd 1 K)) = ⟨_, hE⟩ := by
      refine Subtype.ext (GL_ext_act fun v => ?_)
      show act h v = act (eichGL _ _ he hew) v
      rw [act_eichGL, eich_r1, hmain]
      apply r1_ext
      · simp [single_r1]; rw [ha, hb, hd1]; ring
      · simp [single_r1, hx1, hy1]
      · simp [single_r1]; rw [hd1]; ring
    have hfst := Phi_fst_val 1 ⟨h, hI⟩
    have hh : h = eichGL _ _ he hew := congrArg Subtype.val hhE
    rw [hhE, Phi_eichGL] at hfst
    simp only [Prod.fst_one, Units.val_one] at hfst
    rw [hh] at hdet
    exact h2 (by linear_combination hfst + hdet)
  · haveI : Invertible (quadOdd 1 K (Pi.single r1m 1 : Ix 1 → K)) :=
      invertibleOfNonzero (by rw [quadOdd_apply', r1_Q]; simp [single_r1])
    have hhE : (⟨h, hI⟩ : IsoGrp (StatedQuadOdd 1 K)) =
        reflIso 1 (Pi.single r1m 1 : Ix 1 → K) * ⟨_, hE⟩ := by
      refine Subtype.ext (GL_ext_act fun v => ?_)
      show act h v = act ((reflIso 1 (Pi.single r1m 1 : Ix 1 → K)).1 * eichGL _ _ he hew) v
      rw [act_mul, act_reflIso, act_eichGL, eich_r1, hmain]
      have hQm : quadOdd 1 K (Pi.single r1m 1 : Ix 1 → K) = 1 := by
        rw [quadOdd_apply', r1_Q]; simp [single_r1]
      rw [hQm]
      apply r1_ext
      · simp [single_r1, r1_Bf]; rw [ha, hb, hd1]; ring
      · simp [single_r1, r1_Bf, hx1, hy1]
      · simp [single_r1, r1_Bf]; rw [hd1]; ring
    rw [hhE, map_mul, Phi_reflIso, Phi_eichGL, mul_one]
    have hu : unitOfInvertible (quadOdd 1 K (Pi.single r1m 1 : Ix 1 → K)) = 1 :=
      Units.ext (by
        rw [val_unitOfInvertible, quadOdd_apply', r1_Q]; simp [single_r1])
    rw [hu, map_one]

theorem r1_core (h2 : (2 : K) ≠ 0) {g : GL (Ix 1) K} (hg : g ∈ spinKer h2 1)
    (hne : Bf (act g (e1 0)) (e1 0) ≠ 0) : IsSquare (-Bf (act g (e1 0)) (e1 0)) := by
  letI : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨hgI, hΦ⟩ := mem_spinKer'.1 hg
  set x := act g (e1 0) with hx
  set β := Bf x (e1 0) with hβ
  have hQe : StatedQuadOdd 1 K (e1 0) = 0 := by
    have : (e1 0 : Ix 1 → K) = Pi.single r1e 1 := rfl
    rw [this, r1_Q]; simp [single_r1]
  have hQx : StatedQuadOdd 1 K x = 0 := by rw [hx, Q_act_of_mem hgI, hQe]
  set u : Ix 1 → K := x - e1 0 with hu
  have hQu : StatedQuadOdd 1 K u = -β := by
    have h := Q_add x (-e1 0)
    have hn : StatedQuadOdd 1 K (-e1 0) = 0 := by
      have := Q_smul (-1 : K) (e1 0); simpa [hQe] using this
    have hb : Bf x (-e1 0) = -β := Bf_neg_right _ _
    have hu' : u = x + -e1 0 := sub_eq_add_neg _ _
    rw [hu', h, hQx, hn, hb]; ring
  have hbu : Bf u x = -β := by
    rw [hu, Bf_sub_left, Bf_self, hQx, Bf_comm (e1 0) x]; ring
  haveI : Invertible (quadOdd 1 K u) :=
    invertibleOfNonzero (by rw [quadOdd_apply', hQu]; exact neg_ne_zero.2 hne)
  set R := reflIso 1 u with hR
  have hRact : act R.1 x = e1 0 := by
    rw [act_reflIso, quadOdd_apply', hQu, hbu, div_self (neg_ne_zero.2 hne), one_smul, hu]
    abel
  have hhI : R.1 * g ∈ IsoGrp (StatedQuadOdd 1 K) := (IsoGrp _).mul_mem R.2 hgI
  have hΦh : Phi 1 (R * ⟨g, hgI⟩) = (-1, TauCeti.squareClassHom (unitOfInvertible (quadOdd 1 K u))) := by
    rw [map_mul, hΦ, mul_one, hR, Phi_reflIso]
  have hfix : act (R.1 * g) (e1 0) = e1 0 := by rw [act_mul, ← hx, hRact]
  have hdet : ((R.1 * g : GL (Ix 1) K) : Matrix (Ix 1) (Ix 1) K).det = -1 := by
    have := Phi_fst_val 1 (R * ⟨g, hgI⟩)
    rw [hΦh] at this
    simpa using this.symm
  have := Phi_rank1_fix h2 hhI hfix hdet
  have e : (⟨R.1 * g, hhI⟩ : IsoGrp (StatedQuadOdd 1 K)) = R * ⟨g, hgI⟩ := rfl
  rw [e, hΦh] at this
  have h3 := congrArg Prod.snd this
  simp only at h3
  have h4 : unitOfInvertible (quadOdd 1 K u) ∈ Subgroup.square Kˣ := by
    rw [← TauCeti.ker_squareClassHom, MonoidHom.mem_ker]; exact h3
  have h5 := (Subgroup.mem_square.1 h4).map (Units.coeHom K)
  simpa [val_unitOfInvertible, quadOdd_apply', hQu] using h5

end Inv

end CFSG.LeanEval.Ore
