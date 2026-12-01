module

public import LeanEval.Ore.Sporadic.B3B.Heis
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group

/-!
# Automorphisms of the Heisenberg group

* `symAut`: a symplectic `A' ∈ GL(V)` acts as `(v,a) ↦ (A'v, a)`.
* `conj_apply`: conjugation by `x` is `(v,a) ↦ (v, a + B(x.v, v))`.
* `aut_trivial_inner`: an automorphism trivial on `V` and on the centre is inner (`B` nondegenerate).
-/

public section

namespace CFSG.LeanEval.Ore.B3B

variable {V : Type*} [AddCommGroup V] [Module F3 V] {A : AltForm V}

namespace Heis

/-- the action of a symplectic linear automorphism -/
@[expose] def symAut (g : V ≃ₗ[F3] V) (hg : ∀ v w, A.B (g v) (g w) = A.B v w) : MulAut (Heis A) where
  toFun x := ⟨g x.v, x.a⟩
  invFun x := ⟨g.symm x.v, x.a⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext
    · simp [mul_def]
    · simp [mul_def, hg]

theorem symAut_apply (g : V ≃ₗ[F3] V) (hg : ∀ v w, A.B (g v) (g w) = A.B v w) (x : Heis A) :
    symAut g hg x = ⟨g x.v, x.a⟩ := rfl

/-- conjugation by `x` -/
theorem conj_apply (x y : Heis A) : x * y * x⁻¹ = ⟨y.v, y.a + A.B x.v y.v⟩ := by
  ext
  · simp [mul_def, inv_def]
  · simp only [mul_def, inv_def, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, A.alt]
    have hs := skew (A := A) x.v y.v
    have h3 : (3 : F3) = 0 := by decide
    rw [hs]
    linear_combination (A.B x.v y.v) * h3

/-- an automorphism trivial on `V` and on the centre acts by `(v,a) ↦ (v, a + λ v)` -/
theorem aut_apply_of_trivial (φ : MulAut (Heis A)) (hv : ∀ y, (φ y).v = y.v)
    (hz : ∀ c, φ (cen c) = cen c) (y : Heis A) :
    φ y = ⟨y.v, (φ ⟨y.v, 0⟩).a + y.a⟩ := by
  have hy : y = (⟨y.v, 0⟩ : Heis A) * cen y.a := by
    rw [mul_cen]; ext <;> simp
  conv_lhs => rw [hy]
  rw [map_mul, hz, mul_cen]
  ext
  · exact hv _
  · rfl

/-- **An automorphism of `Heis` that is trivial on `V` and on the centre is inner**
(`B` nondegenerate, `V` finite-dimensional). -/
theorem aut_trivial_inner [FiniteDimensional F3 V] (hnd : A.B.Nondegenerate) (φ : MulAut (Heis A))
    (hv : ∀ y, (φ y).v = y.v) (hz : ∀ c, φ (cen c) = cen c) :
    ∃ u : V, ∀ y, φ y = (⟨u, 0⟩ : Heis A) * y * (⟨u, 0⟩ : Heis A)⁻¹ := by
  set lam : V → F3 := fun v => (φ ⟨v, 0⟩).a with hlam
  have hadd : ∀ v w, lam (v + w) = lam v + lam w := by
    intro v w
    have e : (⟨v, 0⟩ : Heis A) * ⟨w, 0⟩ = ⟨v + w, 2 * A.B v w⟩ := by ext <;> simp [mul_def]
    have h1 := congrArg φ e
    rw [map_mul, aut_apply_of_trivial φ hv hz ⟨v + w, 2 * A.B v w⟩] at h1
    rw [aut_apply_of_trivial φ hv hz ⟨v, 0⟩, aut_apply_of_trivial φ hv hz ⟨w, 0⟩] at h1
    have h2 := congrArg Heis.a h1
    simp only [mul_def] at h2
    simp only [hlam]
    simp at h2
    linear_combination -h2
  let L : V →+ F3 := AddMonoidHom.mk' lam hadd
  let Ll : V →ₗ[F3] F3 := AddMonoidHom.toZModLinearMap 3 L
  obtain ⟨u, hu⟩ := (LinearMap.BilinForm.toDual A.B hnd).surjective Ll
  refine ⟨u, fun y => ?_⟩
  rw [aut_apply_of_trivial φ hv hz y, conj_apply]
  ext
  · rfl
  · have := LinearMap.congr_fun hu y.v
    simp only [LinearMap.BilinForm.toDual_def] at this
    show lam y.v + y.a = y.a + A.B u y.v
    have h : lam y.v = A.B u y.v := by
      rw [show A.B u y.v = Ll y.v from this]; rfl
    rw [h, add_comm]

/-- the vector part of an automorphism fixing the centre pointwise -/
@[expose] def vpart (φ : MulAut (Heis A)) (v : V) : V := (φ ⟨v, 0⟩).v

theorem cen_injective {c d : F3} (h : (cen c : Heis A) = cen d) : c = d := by
  have := congrArg Heis.a h; simpa [cen] using this

theorem aut_v_eq (φ : MulAut (Heis A)) (hz : ∀ c, φ (cen c) = cen c) (x : Heis A) :
    (φ x).v = vpart φ x.v := by
  have hx : x = (⟨x.v, 0⟩ : Heis A) * cen x.a := by rw [mul_cen]; ext <;> simp
  conv_lhs => rw [hx]
  rw [map_mul, hz, mul_cen]
  rfl

theorem vpart_add (φ : MulAut (Heis A)) (hz : ∀ c, φ (cen c) = cen c) (v w : V) :
    vpart φ (v + w) = vpart φ v + vpart φ w := by
  have e : (⟨v, 0⟩ : Heis A) * ⟨w, 0⟩ = ⟨v + w, 2 * A.B v w⟩ := by ext <;> simp [mul_def]
  have h1 : (φ ⟨v, 0⟩).v + (φ ⟨w, 0⟩).v = (φ ⟨v + w, 2 * A.B v w⟩).v := by
    have := congrArg (fun z => (φ z).v) e
    simp only [map_mul] at this
    exact this
  exact ((aut_v_eq φ hz ⟨v + w, 2 * A.B v w⟩).symm).trans h1.symm

/-- the linear map induced on `V` -/
@[expose] def vlin (φ : MulAut (Heis A)) (hz : ∀ c, φ (cen c) = cen c) : V →ₗ[F3] V :=
  AddMonoidHom.toZModLinearMap 3 (AddMonoidHom.mk' (vpart φ) (vpart_add φ hz))

theorem vlin_apply (φ : MulAut (Heis A)) (hz : ∀ c, φ (cen c) = cen c) (v : V) :
    vlin φ hz v = vpart φ v := rfl

/-- the induced map is symplectic -/
theorem vlin_symp (φ : MulAut (Heis A)) (hz : ∀ c, φ (cen c) = cen c) (v w : V) :
    A.B (vlin φ hz v) (vlin φ hz w) = A.B v w := by
  set x : Heis A := ⟨v, 0⟩
  set y : Heis A := ⟨w, 0⟩
  have h1 : φ x * φ y = (φ y * φ x) * cen (A.B v w) := by
    rw [← map_mul, mul_comm_cen x y, map_mul, map_mul, hz]
  have h2 := mul_comm_cen (φ x) (φ y)
  rw [h2] at h1
  exact cen_injective (mul_left_cancel h1)

theorem vlin_injective (φ : MulAut (Heis A)) (hz : ∀ c, φ (cen c) = cen c) :
    Function.Injective (vlin φ hz) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 : (φ ⟨v, 0⟩).v = 0 := hv
  have hc : φ ⟨v, 0⟩ = cen (φ ⟨v, 0⟩).a := by ext <;> simp [cen, h0]
  have hc' : φ ⟨v, 0⟩ = φ (cen (φ ⟨v, 0⟩).a) := by rw [hz]; exact hc
  have := φ.injective hc'
  have := congrArg Heis.v this
  simpa [cen] using this

/-- **Decomposition.** Every automorphism of `Heis` fixing the centre pointwise is `symAut g ∘ inner(u)` with
`g` symplectic (`B` nondegenerate, `V` finite-dimensional): `Aut_Z(Heis) = V ⋊ Sp(V,B)`. -/
theorem aut_decomp [FiniteDimensional F3 V] (hnd : A.B.Nondegenerate) (φ : MulAut (Heis A))
    (hz : ∀ c, φ (cen c) = cen c) :
    ∃ (g : V ≃ₗ[F3] V) (hg : ∀ v w, A.B (g v) (g w) = A.B v w) (u : V),
      (∀ v, g v = vpart φ v) ∧
      ∀ y, φ y = symAut g hg ((⟨u, 0⟩ : Heis A) * y * (⟨u, 0⟩ : Heis A)⁻¹) := by
  let g : V ≃ₗ[F3] V := LinearEquiv.ofInjectiveEndo (vlin φ hz) (vlin_injective φ hz)
  have hgv : ∀ v, g v = vpart φ v := fun v => rfl
  have hg : ∀ v w, A.B (g v) (g w) = A.B v w := vlin_symp φ hz
  let ψ : MulAut (Heis A) := φ.trans (symAut g hg).symm
  have hψv : ∀ y, (ψ y).v = y.v := by
    intro y
    show g.symm (φ y).v = y.v
    rw [aut_v_eq φ hz y, ← hgv, LinearEquiv.symm_apply_apply]
  have hψz : ∀ c, ψ (cen c) = cen c := by
    intro c
    show (symAut g hg).symm (φ (cen c)) = cen c
    rw [hz]
    ext
    · show g.symm (0 : V) = 0
      simp
    · rfl
  obtain ⟨u, hu⟩ := aut_trivial_inner hnd ψ hψv hψz
  refine ⟨g, hg, u, hgv, fun y => ?_⟩
  rw [← hu y]
  show φ y = symAut g hg ((symAut g hg).symm (φ y))
  simp

end Heis

end CFSG.LeanEval.Ore.B3B
