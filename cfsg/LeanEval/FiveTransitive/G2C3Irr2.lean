module

public import LeanEval.FiveTransitive.G2C3Good

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

namespace HD

variable {K F : Type} [Group K] [Field F] {D : HD K F}

/-- The coordinate image of a subgroup of the radical. -/
@[expose] def Sb (hinj : Function.Injective D.ι) (S : Subgroup K) (hS : S ≤ D.Ez) : AddSubgroup (F × F) where
  carrier := {v | ∃ s ∈ S, D.prf s = v}
  zero_mem' := ⟨1, S.one_mem, prf_one hinj⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, S.mul_mem ha hb, prf_mul hinj (hS ha) (hS hb)⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, S.inv_mem ha, prf_inv hinj (hS ha)⟩

theorem mem_Sb {hinj : Function.Injective D.ι} {S : Subgroup K} {hS : S ≤ D.Ez} {v : F × F} :
    v ∈ Sb hinj S hS ↔ ∃ s ∈ S, D.prf s = v := Iff.rfl

/-- The data of the Levi factor `SL₂` and the torus, acting on the radical. -/
structure HC (D : HD K F) where
  Θ : Matrix.SpecialLinearGroup (Fin 2) F →* K
  cu : F
  cl : F
  hcu : cu ≠ 0
  hcl : cl ≠ 0
  hU : ∀ c, D.Good (Θ (SL2.tU c)) (AddMonoidHom.id F) (AddMonoidHom.id F)
    (AddMonoidHom.mulLeft (cu * c ^ 3)) 0
  hL : ∀ c, D.Good (Θ (SL2.tL c)) (AddMonoidHom.id F) (AddMonoidHom.id F) 0
    (AddMonoidHom.mulLeft (cl * c ^ 3))
  hUz : ∀ c d, Θ (SL2.tU c) * D.Zc d * (Θ (SL2.tU c))⁻¹ = D.Zc d
  hLz : ∀ c d, Θ (SL2.tL c) * D.Zc d * (Θ (SL2.tL c))⁻¹ = D.Zc d
  tor : ∀ lam : Fˣ, ∃ k : K, (∀ i : Fin 4, ∃ μ : F, ∀ c, k * D.X i c * k⁻¹ = D.X i (μ * c)) ∧
    ∀ c, k * D.Zc c * k⁻¹ = D.Zc ((lam : F) * c)

variable [Fintype F] [Finite K]

theorem iso_form (hinj : Function.Injective D.ι) (Z0 : Subgroup K) (hZ0 : Z0 ≤ D.Zz)
    (hne : Z0 ≠ D.Zz) (S : Subgroup K)
    (hc : ∀ s ∈ S, ∀ s' ∈ S, s * s' * s⁻¹ * s'⁻¹ ∈ Z0) (hS : S ≤ D.Ez) :
    ∃ (p : ℕ) (f : F →+ ZMod p), (∃ c, f c ≠ 0) ∧ ∀ v ∈ Sb hinj S hS, ∀ w ∈ Sb hinj S hS,
      f ((-D.ε) * (v.2 * w.1 - w.2 * v.1)) = 0 := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists F
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let Z0' : AddSubgroup F :=
    { carrier := {c | D.Zc c ∈ Z0}
      zero_mem' := by show D.Zc 0 ∈ Z0; rw [D.Zc_zero]; exact Z0.one_mem
      add_mem' := by
        intro a b ha hb
        show D.Zc (a + b) ∈ Z0
        rw [D.Zc_add]; exact Z0.mul_mem ha hb
      neg_mem' := by
        intro a ha
        show D.Zc (-a) ∈ Z0
        rw [D.Zc_neg]; exact Z0.inv_mem ha }
  have hZ0' : Z0' ≠ ⊤ := by
    intro h
    apply hne
    refine le_antisymm hZ0 ?_
    intro g hg
    obtain ⟨c, rfl⟩ := mem_Zz_iff.1 hg
    have : c ∈ Z0' := by rw [h]; trivial
    exact this
  obtain ⟨f, hf, hfZ⟩ := BX.exists_functional_K (p := p) Z0' hZ0'
  refine ⟨p, f, hf, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨pa, rfl⟩ := hS ha
  obtain ⟨pb, rfl⟩ := hS hb
  have h1 := hc _ ha _ hb
  rw [D.ι_comm] at h1
  rw [prf_ι hinj, prf_ι hinj]
  exact hfZ _ h1

variable (C : HC D)

theorem hirr (hinj : Function.Injective D.ι) (hcube : ∀ t : F, ∃ c : F, c ^ 3 = t)
    (Z0 : Subgroup K) (hZ0 : Z0 ≤ D.Zz) (hne : Z0 ≠ D.Zz) (S : Subgroup K) (hS : S ≤ D.Ez)
    (hc : ∀ s ∈ S, ∀ s' ∈ S, s * s' * s⁻¹ * s'⁻¹ ∈ Z0)
    (hst : ∀ l ∈ C.Θ.range, HeisCtr.cj l (S ⊔ D.Az) = S ⊔ D.Az) : S ≤ D.Az := by
  obtain ⟨p, f, hf, hiso⟩ := iso_form hinj Z0 hZ0 hne S hc hS
  -- the subgroup of elements whose coordinates lie in `Sb`
  let W : Subgroup K :=
    { carrier := {x | x ∈ D.Ez ∧ D.prf x ∈ Sb hinj S hS}
      one_mem' := ⟨D.Ez.one_mem, by rw [prf_one hinj]; exact (Sb hinj S hS).zero_mem⟩
      mul_mem' := fun {x y} hx hy => ⟨D.Ez.mul_mem hx.1 hy.1, by
        rw [prf_mul hinj hx.1 hy.1]; exact (Sb hinj S hS).add_mem hx.2 hy.2⟩
      inv_mem' := fun {x} hx => ⟨D.Ez.inv_mem hx.1, by
        rw [prf_inv hinj hx.1]; exact (Sb hinj S hS).neg_mem hx.2⟩ }
  have hSW : S ≤ W := fun s hs => ⟨hS hs, s, hs, rfl⟩
  have hAW : D.Az ≤ W := fun a ha => ⟨D.Az_le_Ez ha, by
    rw [prf_Az hinj ha]; exact (Sb hinj S hS).zero_mem⟩
  have hsupW : S ⊔ D.Az ≤ W := sup_le hSW hAW
  have hmem : ∀ l ∈ C.Θ.range, ∀ s ∈ S, l * s * l⁻¹ ∈ S ⊔ D.Az := by
    intro l hl s hs
    rw [← hst l hl, HeisCtr.mem_cj]
    have e : l⁻¹ * (l * s * l⁻¹) * l = s := by group
    rw [e]; exact (le_sup_left : S ≤ S ⊔ D.Az) hs
  have key := irr_F f hf (κ := -D.ε) (cu := C.cu) (cl := C.cl) (neg_ne_zero.2 D.hε) C.hcu C.hcl
    hcube (Sb hinj S hS) hiso
    (fun c v hv => by
      obtain ⟨s, hs, rfl⟩ := hv
      have h1 := (hsupW (hmem (C.Θ (SL2.tU c)) ⟨_, rfl⟩ s hs)).2
      have h2 := (C.hU c).prf_conj hinj (hS hs)
      rw [h2] at h1
      simpa [Tmap_apply] using h1)
    (fun c v hv => by
      obtain ⟨s, hs, rfl⟩ := hv
      have h1 := (hsupW (hmem (C.Θ (SL2.tL c)) ⟨_, rfl⟩ s hs)).2
      have h2 := (C.hL c).prf_conj hinj (hS hs)
      rw [h2] at h1
      simpa [Tmap_apply] using h1)
  intro s hs
  have : D.prf s = 0 := key _ ⟨s, hs, rfl⟩
  exact (prf_eq_zero_iff hinj (hS hs)).1 this

end HD

end CFSG.Applications.LeanEval.FiveTransitive
