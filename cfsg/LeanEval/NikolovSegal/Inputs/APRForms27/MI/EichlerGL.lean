module

public import Mathlib

/-!
# Eichler transformations in `GL ι K`

An abstract treatment of the Eichler (Siegel) transformations
`E(x, y) : v ↦ v + B(v,x)·y − (B(v,y) + Q(y)·B(v,x))·x` of a quadratic function `Q` on `ι → K`
with polar form `B` (needed only against vectors of a submodule `H`), as elements of `GL ι K`.
Main facts: `E(x,y)` preserves `Q`; `E(x,y)·E(x,y') = E(x,y+y')`; conjugation by an isometry
`g` gives `E(g x, g y)`; and `⁅g, E(x,y)⁆ = E(x, g y − y)` for an isometry fixing `x`.
-/

@[expose] public section

namespace RandomGeneration

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The action of `GL ι K` on `ι → K`. -/
abbrev gact (A : GL ι K) (v : ι → K) : ι → K := (A : Matrix ι ι K) *ᵥ v

@[simp] lemma gact_mul (A B : GL ι K) (v : ι → K) : gact (A * B) v = gact A (gact B v) := by
  simp [gact, Matrix.mulVec_mulVec]

@[simp] lemma gact_one (v : ι → K) : gact (1 : GL ι K) v = v := by simp [gact]

lemma gact_inv_gact (A : GL ι K) (v : ι → K) : gact A⁻¹ (gact A v) = v := by
  rw [← gact_mul]; simp

lemma gact_gact_inv (A : GL ι K) (v : ι → K) : gact A (gact A⁻¹ v) = v := by
  rw [← gact_mul]; simp

lemma gact_add (A : GL ι K) (u v : ι → K) : gact A (u + v) = gact A u + gact A v :=
  Matrix.mulVec_add _ _ _

lemma gact_smul (A : GL ι K) (c : K) (v : ι → K) : gact A (c • v) = c • gact A v :=
  Matrix.mulVec_smul _ _ _

lemma gact_sub (A : GL ι K) (u v : ι → K) : gact A (u - v) = gact A u - gact A v :=
  Matrix.mulVec_sub _ _ _

/-- Two elements of `GL ι K` that act equally are equal. -/
lemma GL_ext {A B : GL ι K} (h : ∀ v, gact A v = gact B v) : A = B :=
  Units.ext (Matrix.mulVec_injective (funext h))

/-- An element of `GL ι K` from a linear map with a two-sided inverse. -/
def glOfLin (f f' : (ι → K) →ₗ[K] (ι → K)) (h : ∀ v, f (f' v) = v) (h' : ∀ v, f' (f v) = v) :
    GL ι K where
  val := LinearMap.toMatrix' f
  inv := LinearMap.toMatrix' f'
  val_inv := by
    apply Matrix.mulVec_injective
    funext v
    simp [← Matrix.mulVec_mulVec, ← Matrix.toLin'_apply, h]
  inv_val := by
    apply Matrix.mulVec_injective
    funext v
    simp [← Matrix.mulVec_mulVec, ← Matrix.toLin'_apply, h']

@[simp] lemma gact_glOfLin (f f' : (ι → K) →ₗ[K] (ι → K)) (h h') (v : ι → K) :
    gact (glOfLin f f' h h') v = f v := by
  simp [gact, glOfLin, ← Matrix.toLin'_apply]

variable (K ι) in
/-- Data for Eichler transformations: a quadratic function `Q` on `ι → K`, a bilinear form `B`
which is the polar form of `Q` against vectors of the submodule `H`, and `B` is symmetric on `H`. -/
structure EichData where
  /-- the quadratic function -/
  Q : (ι → K) → K
  /-- the bilinear form -/
  B : (ι → K) →ₗ[K] (ι → K) →ₗ[K] K
  /-- the submodule of vectors against which `B` is the polar form of `Q` -/
  H : Submodule K (ι → K)
  hQadd : ∀ v, ∀ y ∈ H, Q (v + y) = Q v + Q y + B v y
  hQsmul : ∀ (c : K), ∀ y ∈ H, Q (c • y) = c ^ 2 * Q y
  hsymm : ∀ u ∈ H, ∀ v ∈ H, B u v = B v u

namespace EichData

variable (D : EichData K ι)

/-- The group of isometries of `Q` in `GL ι K`. -/
def Isom : Subgroup (GL ι K) where
  carrier := {A | ∀ v, D.Q (gact A v) = D.Q v}
  mul_mem' := by
    intro A B hA hB v
    show D.Q (gact (A * B) v) = D.Q v
    rw [gact_mul]
    exact (hA _).trans (hB v)
  one_mem' := by intro v; simp
  inv_mem' := by
    intro A hA v
    have := hA (gact A⁻¹ v)
    rw [gact_gact_inv] at this
    exact this.symm

lemma mem_Isom {A : GL ι K} : A ∈ D.Isom ↔ ∀ v, D.Q (gact A v) = D.Q v := Iff.rfl

/-- `x, y` are admissible for the Eichler transformation `E(x,y)`. -/
structure Adm (x y : ι → K) : Prop where
  hx : x ∈ D.H
  hy : y ∈ D.H
  Qx : D.Q x = 0
  Bxy : D.B x y = 0

lemma Adm.By {D : EichData K ι} {x y : ι → K} (h : D.Adm x y) : D.B y x = 0 := by
  rw [← D.hsymm x h.hx y h.hy]; exact h.Bxy

lemma Adm.neg {D : EichData K ι} {x y : ι → K} (h : D.Adm x y) : D.Adm x (-y) :=
  ⟨h.hx, D.H.neg_mem h.hy, h.Qx, by simp [h.Bxy]⟩

lemma Adm.add {D : EichData K ι} {x y y' : ι → K} (h : D.Adm x y) (h' : D.Adm x y') :
    D.Adm x (y + y') :=
  ⟨h.hx, D.H.add_mem h.hy h'.hy, h.Qx, by simp [h.Bxy, h'.Bxy]⟩

lemma Bxx (x : ι → K) (hx : x ∈ D.H) (hQ : D.Q x = 0) : D.B x x = 0 := by
  have h1 := D.hQadd x x hx
  have h2 := D.hQsmul 2 x hx
  have h3 : x + x = (2 : K) • x := by rw [two_smul]
  rw [h3, h2, hQ] at h1
  simpa using h1.symm

/-- The Eichler transformation as a function. -/
def eichFun (x y v : ι → K) : ι → K := v + D.B v x • y - (D.B v y + D.Q y * D.B v x) • x

/-- The Eichler transformation as a linear map. -/
def eichLin (x y : ι → K) : (ι → K) →ₗ[K] (ι → K) where
  toFun := D.eichFun x y
  map_add' := by
    intro u v
    funext i
    simp only [eichFun, map_add, LinearMap.add_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  map_smul' := by
    intro c v
    funext i
    simp only [eichFun, map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma eichLin_apply (x y v : ι → K) : D.eichLin x y v = D.eichFun x y v := rfl

lemma Q_zero : D.Q 0 = 0 := by
  have := D.hQsmul 0 0 D.H.zero_mem
  simpa using this

lemma eichFun_zero (x v : ι → K) : D.eichFun x 0 v = v := by
  simp [eichFun, D.Q_zero]

variable {D}

lemma Q_eichFun {x y : ι → K} (h : D.Adm x y) (v : ι → K) :
    D.Q (D.eichFun x y v) = D.Q v := by
  have e : D.eichFun x y v =
      v + (D.B v x • y + (-(D.B v y + D.Q y * D.B v x)) • x) := by
    funext i
    simp only [eichFun, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
    ring
  have ht : D.B v x • y + (-(D.B v y + D.Q y * D.B v x)) • x ∈ D.H :=
    D.H.add_mem (D.H.smul_mem _ h.hy) (D.H.smul_mem _ h.hx)
  rw [e, D.hQadd v _ ht, D.hQadd (D.B v x • y) _ (D.H.smul_mem _ h.hx),
    D.hQsmul _ _ h.hy, D.hQsmul _ _ h.hx, h.Qx]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h.By,
    h.Bxy]
  ring

lemma eichFun_add {x y y' : ι → K} (h : Adm D x y) (h' : Adm D x y') (v : ι → K) :
    D.eichFun x y (D.eichFun x y' v) = D.eichFun x (y + y') v := by
  have hBxx := D.Bxx x h.hx h.Qx
  have hQ := D.hQadd y y' h'.hy
  have hs := D.hsymm y' h'.hy y h.hy
  funext i
  simp only [eichFun, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, h.By, h'.By,
    h.Bxy, h'.Bxy, hBxx, hQ, hs]
  ring

lemma eichFun_mem {x y v : ι → K} (hx : x ∈ D.H) (hy : y ∈ D.H) (hv : v ∈ D.H) :
    D.eichFun x y v ∈ D.H := by
  unfold eichFun
  exact D.H.sub_mem (D.H.add_mem hv (D.H.smul_mem _ hy)) (D.H.smul_mem _ hx)

/-- The Eichler transformation `E(x,y)` as an element of `GL ι K`. -/
def eichGL {x y : ι → K} (h : Adm D x y) : GL ι K :=
  glOfLin (D.eichLin x y) (D.eichLin x (-y))
    (fun v => by simp [eichLin_apply, eichFun_add h h.neg, eichFun_zero])
    (fun v => by simp [eichLin_apply, eichFun_add h.neg h, eichFun_zero])

@[simp] lemma gact_eichGL {x y : ι → K} (h : Adm D x y) (v : ι → K) :
    gact (eichGL h) v = D.eichFun x y v := by
  simp [eichGL, eichLin_apply]

lemma eichGL_mem_Isom {x y : ι → K} (h : Adm D x y) : eichGL h ∈ D.Isom := by
  intro v
  simp [Q_eichFun h]

lemma eichGL_mul {x y y' : ι → K} (h : Adm D x y) (h' : Adm D x y') :
    eichGL h * eichGL h' = eichGL (h.add h') := by
  apply GL_ext
  intro v
  simp [eichFun_add h h']

lemma eichGL_inv {x y : ι → K} (h : Adm D x y) : (eichGL h)⁻¹ = eichGL h.neg := by
  apply inv_eq_of_mul_eq_one_right
  apply GL_ext
  intro v
  simp [eichFun_add h h.neg, eichFun_zero]

lemma B_isom {g : GL ι K} (hg : g ∈ D.Isom) (v y : ι → K) (hy : y ∈ D.H) (hgy : gact g y ∈ D.H) :
    D.B (gact g v) (gact g y) = D.B v y := by
  have h1 := D.hQadd v y hy
  have h2 := D.hQadd (gact g v) (gact g y) hgy
  rw [← gact_add, hg, hg, hg] at h2
  linear_combination h1 - h2

lemma Adm.conj {g : GL ι K} (hg : g ∈ D.Isom) {x y : ι → K} (h : Adm D x y) (hgx : gact g x ∈ D.H)
    (hgy : gact g y ∈ D.H) : Adm D (gact g x) (gact g y) :=
  ⟨hgx, hgy, by rw [hg, h.Qx], by rw [B_isom hg x y h.hy hgy, h.Bxy]⟩

lemma conj_eichGL {g : GL ι K} (hg : g ∈ D.Isom) {x y : ι → K} (h : Adm D x y)
    {x' y' : ι → K} (h' : Adm D x' y') (hx : gact g x = x') (hy : gact g y = y') :
    g * eichGL h * g⁻¹ = eichGL h' := by
  subst hx hy
  apply GL_ext
  intro v
  have hgy := h'.hy
  have hgx := h'.hx
  have hB1 := B_isom hg (gact g⁻¹ v) y h.hy hgy
  have hB2 := B_isom hg (gact g⁻¹ v) x h.hx hgx
  simp only [gact_mul, gact_eichGL, gact_gact_inv] at hB1 hB2 ⊢
  simp only [eichFun, gact_add, gact_sub, gact_smul, hB1, hB2, hg y, gact_gact_inv]

lemma eichGL_congr {x y y' : ι → K} (h : Adm D x y) (h' : Adm D x y') (e : y = y') :
    eichGL h = eichGL h' := by
  subst e; rfl

/-- The commutator `g E(x,y) g⁻¹ E(x,y)⁻¹` of an isometry fixing `x` with `E(x,y)` is
`E(x, g y − y)`. -/
lemma commutator_eichGL {g : GL ι K} (hg : g ∈ D.Isom) {x y : ι → K} (h : Adm D x y)
    (hgx : gact g x = x) (hgy : gact g y ∈ D.H) (h' : Adm D x (gact g y - y)) :
    g * eichGL h * g⁻¹ * (eichGL h)⁻¹ = eichGL h' := by
  have h1 : Adm D x (gact g y) := by
    have := h.conj hg (by rw [hgx]; exact h.hx) hgy
    rwa [hgx] at this
  rw [conj_eichGL hg h h1 hgx rfl, eichGL_inv, eichGL_mul]
  apply GL_ext
  intro v
  simp [sub_eq_add_neg]

end EichData

end RandomGeneration
