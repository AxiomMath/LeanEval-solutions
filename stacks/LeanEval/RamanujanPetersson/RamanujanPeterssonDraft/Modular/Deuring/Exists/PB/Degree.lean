module

public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

set_option maxSynthPendingDepth 3

/-!
# The degree of a root of `X² - tX + q` with `t² < 4q`
-/

@[expose] public section

namespace RamanujanPetersson.PB

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

variable {κ : Type*} [Field κ]

theorem degree_eq_of_rel (W : WeierstrassCurve κ) [W.IsElliptic] (φ : Isogeny W W) (t : ℤ)
    (q : ℕ) (ht : t ^ 2 < 4 * (q : ℤ))
    (hrel : Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ + (q : ℤ) • (1 : Hom W W) = 0) :
    φ.degree = q := by
  set f := Hom.ofIsogeny φ with hf
  obtain ⟨T, hT⟩ : ∃ T : ℤ, f * f = T • f - (f.degree : ℤ) • (1 : Hom W W) :=
    ⟨_, Hom.mul_self_eq_polar_smul_sub_degree f⟩
  have hD : f.degree = φ.degree := Hom.degree_ofIsogeny φ
  rw [hD] at hT
  set D : ℤ := (φ.degree : ℤ)
  have hff : f * f = t • f - (q : ℤ) • (1 : Hom W W) := by
    rw [← sub_eq_zero, ← hrel]; abel
  set e : ℤ := T - t with he
  set d : ℤ := D - q with hd
  have h1 : e • f = d • (1 : Hom W W) := by
    have : T • f - D • (1 : Hom W W) = t • f - (q : ℤ) • (1 : Hom W W) := by rw [← hT, hff]
    rw [he, hd, sub_smul, sub_smul]
    rw [sub_eq_sub_iff_sub_eq_sub] at this
    exact this
  have key : (d * d - e * t * d + e * e * q) • (1 : Hom W W) = 0 := by
    have h2 : (e • f) * (e • f) = (d • (1 : Hom W W)) * (d • (1 : Hom W W)) := by rw [h1]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hff, mul_one, smul_sub, smul_smul, smul_smul]
      at h2
    have h3 : (e * e * t) • f = (e * t * d) • (1 : Hom W W) := by
      rw [show e * e * t = (e * t) * e by ring, mul_smul, h1, smul_smul]
    rw [h3] at h2
    rw [add_smul, sub_smul, ← h2]; abel
  have hz : d * d - e * t * d + e * e * q = 0 := by
    rwa [zsmul_one, Int.cast_eq_zero] at key
  have he0 : e = 0 := by
    by_contra hne
    have hpos : 0 < e * e := mul_self_pos.2 hne
    nlinarith [sq_nonneg (2 * d - e * t)]
  have hd0 : d = 0 := by
    rw [he0] at h1 hz
    simpa using hz
  have : D = q := by omega
  have h' : (φ.degree : ℤ) = q := this
  exact_mod_cast h'

end RamanujanPetersson.PB
