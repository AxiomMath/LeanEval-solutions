module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Core5
public import LeanEval.Ore.Sporadic.MLoc.C5B.FinalGlue

/-!
# C5B-K: transport of `FiveBCore` and `FiveBInv` from `C(z)` to `C(xFiveB)`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

section Transport

variable {X : Type} [Group X]

/-- the conjugation isomorphism `C(x) ≃* C(z)` for `z = c x^k c⁻¹` with `C(x^k) = C(x)` -/
@[expose] def centralizerConjEquiv (x z c : X)
    (hc : ∀ y, y ∈ Subgroup.centralizer ({z} : Set X) ↔
      c⁻¹ * y * c ∈ Subgroup.centralizer ({x} : Set X)) :
    Subgroup.centralizer ({x} : Set X) ≃* Subgroup.centralizer ({z} : Set X) where
  toFun g := ⟨c * g * c⁻¹, (hc _).2 (by simpa [mul_assoc] using g.2)⟩
  invFun y := ⟨c⁻¹ * y * c, (hc y).1 y.2⟩
  left_inv g := by apply Subtype.ext; simp [mul_assoc]
  right_inv y := by apply Subtype.ext; simp [mul_assoc]
  map_mul' g h := by apply Subtype.ext; simp [mul_assoc]

theorem fiveBCore_transport (x z c : X)
    (hc : ∀ y, y ∈ Subgroup.centralizer ({z} : Set X) ↔
      c⁻¹ * y * c ∈ Subgroup.centralizer ({x} : Set X))
    (hCoreZ : ∀ g : Subgroup.centralizer ({z} : Set X),
      (∀ r ∈ CFSG.pCore 5 (Subgroup.centralizer ({z} : Set X)), g * r = r * g) →
      g ∈ CFSG.pCore 5 (Subgroup.centralizer ({z} : Set X))) :
    ∀ g : Subgroup.centralizer ({x} : Set X),
      (∀ r ∈ CFSG.pCore 5 (Subgroup.centralizer ({x} : Set X)), g * r = r * g) →
      g ∈ CFSG.pCore 5 (Subgroup.centralizer ({x} : Set X)) := by
  intro g hg
  let e := centralizerConjEquiv x z c hc
  have hmap : (CFSG.pCore 5 (Subgroup.centralizer ({x} : Set X))).map e.toMonoidHom =
      CFSG.pCore 5 (Subgroup.centralizer ({z} : Set X)) := CFSG.pCore_map_iso 5 e
  have h1 : e g ∈ CFSG.pCore 5 (Subgroup.centralizer ({z} : Set X)) := by
    apply hCoreZ
    intro r' hr'
    rw [← hmap] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    show e g * e r = e r * e g
    rw [← map_mul, ← map_mul, hg r hr]
  rw [← hmap] at h1
  obtain ⟨g0, hg0, hg0e⟩ := h1
  have : g0 = g := e.injective hg0e
  rw [← this]; exact hg0

theorem fiveBInv_transport (x z c : X)
    (hxy : Subgroup.zpowers (c⁻¹ * z * c) = Subgroup.zpowers x)
    (hc : ∀ y, y ∈ Subgroup.centralizer ({z} : Set X) ↔
      c⁻¹ * y * c ∈ Subgroup.centralizer ({x} : Set X))
    (hInvZ : ∃ w : Subgroup.centralizer ({z} : Set X), orderOf w = 2 ∧
      (w : X) * z = z * w ∧
      ∀ r ∈ CFSG.pCore 5 (Subgroup.centralizer ({z} : Set X)),
        (w : X) * r * (w : X)⁻¹ * r ∈ Subgroup.zpowers z) :
    ∃ w : X, orderOf w = 2 ∧ w * x = x * w ∧
      ∀ r ∈ CFSG.pCore 5 (Subgroup.centralizer ({x} : Set X)),
        w * (r : X) * w⁻¹ * r ∈ Subgroup.zpowers x := by
  obtain ⟨w, hw2, hwz, hwr⟩ := hInvZ
  let e := centralizerConjEquiv x z c hc
  have hmap : (CFSG.pCore 5 (Subgroup.centralizer ({x} : Set X))).map e.toMonoidHom =
      CFSG.pCore 5 (Subgroup.centralizer ({z} : Set X)) := CFSG.pCore_map_iso 5 e
  refine ⟨c⁻¹ * w * c, ?_, ?_, ?_⟩
  · have := MulEquiv.orderOf_eq (MulAut.conj c⁻¹) (w : X)
    rw [MulAut.conj_apply, inv_inv, Subgroup.orderOf_coe, hw2] at this
    exact this
  · have hxm : x ∈ Subgroup.zpowers (c⁻¹ * z * c) := by rw [hxy]; exact Subgroup.mem_zpowers x
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hxm
    have hy : (c⁻¹ * (w : X) * c) * (c⁻¹ * z * c) = (c⁻¹ * z * c) * (c⁻¹ * (w : X) * c) := by
      calc (c⁻¹ * (w : X) * c) * (c⁻¹ * z * c) = c⁻¹ * ((w : X) * z) * c := by group
        _ = c⁻¹ * (z * (w : X)) * c := by rw [hwz]
        _ = (c⁻¹ * z * c) * (c⁻¹ * (w : X) * c) := by group
    rw [← hm]
    exact (Commute.zpow_right (show Commute (c⁻¹ * (w : X) * c) (c⁻¹ * z * c) from hy) m).eq
  · intro r hr
    have hr' : e r ∈ CFSG.pCore 5 (Subgroup.centralizer ({z} : Set X)) := by
      rw [← hmap]; exact ⟨r, hr, rfl⟩
    have h := hwr (e r) hr'
    have hcoe : ((e r : Subgroup.centralizer ({z} : Set X)) : X) = c * (r : X) * c⁻¹ := rfl
    rw [hcoe] at h
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h
    have e1 : c⁻¹ * (w : X) * c * (r : X) * (c⁻¹ * (w : X) * c)⁻¹ * (r : X) =
        c⁻¹ * ((w : X) * (c * (r : X) * c⁻¹) * (w : X)⁻¹ * (c * (r : X) * c⁻¹)) * c := by group
    rw [e1, ← hm, ← hxy]
    refine ⟨m, ?_⟩
    have := conj_zpow (a := c⁻¹) (b := z) (i := m)
    simpa using this

end Transport

end CFSG.LeanEval.Ore.M.C5B
