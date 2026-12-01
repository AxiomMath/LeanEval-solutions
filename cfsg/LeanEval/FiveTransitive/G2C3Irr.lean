module

public import LeanEval.FiveTransitive.G2C3Iso

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

namespace HD

variable {F : Type} [Field F]

theorem cube_surj [Finite F] {p : ℕ} (hp : p = 3) [CharP F p] (t : F) : ∃ c : F, c ^ 3 = t := by
  subst hp
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hinj : Function.Injective (fun x : F => x ^ 3) := by
    intro x y h
    have h' : (x - y) ^ 3 = 0 := by rw [sub_pow_char]; simpa [sub_eq_zero] using h
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.1 h')
  obtain ⟨c, hc⟩ := Finite.injective_iff_surjective.mp hinj t
  exact ⟨c, hc⟩

theorem irr_F {p : ℕ} (f : F →+ ZMod p) (hf : ∃ c, f c ≠ 0) {κ cu cl : F} (hκ : κ ≠ 0)
    (hcu : cu ≠ 0) (hcl : cl ≠ 0) (hcube : ∀ t : F, ∃ c : F, c ^ 3 = t)
    (Sb : AddSubgroup (F × F))
    (hiso : ∀ v ∈ Sb, ∀ w ∈ Sb, f (κ * (v.2 * w.1 - w.2 * v.1)) = 0)
    (hU : ∀ c : F, ∀ v ∈ Sb, (v.1, v.2 + cu * c ^ 3 * v.1) ∈ Sb)
    (hL : ∀ c : F, ∀ v ∈ Sb, (v.1 + cl * c ^ 3 * v.2, v.2) ∈ Sb) :
    ∀ v ∈ Sb, v = 0 := by
  obtain ⟨c0, hc0⟩ := hf
  -- full lines cannot both lie in `Sb`
  have key : (∀ u : F, (u, (0 : F)) ∈ Sb) → (∀ t : F, ((0 : F), t) ∈ Sb) → False := by
    intro h1 h2
    have := hiso _ (h1 1) _ (h2 (-c0 / κ))
    apply hc0
    convert this using 2
    simp only
    field_simp
    ring
  -- from `(0,t)` for all `t` get `(u,0)` for all `u`
  have s1 : (∀ t : F, ((0 : F), t) ∈ Sb) → (∀ u : F, (u, (0 : F)) ∈ Sb) := by
    intro h u
    obtain ⟨c, hc⟩ := hcube (u / cl)
    have := Sb.sub_mem (hL c _ (h 1)) (h 1)
    convert this using 1
    simp only [mul_one, sub_self, Prod.mk_sub_mk, add_sub_cancel_right]
    ext
    · simp only
      rw [hc]; field_simp <;> simp
    · simp
  have s2 : (∀ u : F, (u, (0 : F)) ∈ Sb) → (∀ t : F, ((0 : F), t) ∈ Sb) := by
    intro h t
    obtain ⟨c, hc⟩ := hcube (t / cu)
    have := Sb.sub_mem (hU c _ (h 1)) (h 1)
    convert this using 1
    ext
    · simp
    · simp only [mul_one, Prod.fst_sub, Prod.snd_sub]
      rw [hc]; field_simp; ring
  rintro ⟨a, b⟩ hv
  have ha : a = 0 := by
    by_contra ha
    apply key
    · apply s1
      intro t
      obtain ⟨c, hc⟩ := hcube (t / (cu * a))
      have := Sb.sub_mem (hU c _ hv) hv
      convert this using 1
      ext
      · simp
      · simp only [Prod.fst_sub, Prod.snd_sub]
        rw [show cu * c ^ 3 * a = cu * a * c ^ 3 by ring, hc]; field_simp; ring
    · apply s2; apply s1
      intro t
      obtain ⟨c, hc⟩ := hcube (t / (cu * a))
      have := Sb.sub_mem (hU c _ hv) hv
      convert this using 1
      ext
      · simp
      · simp only [Prod.fst_sub, Prod.snd_sub]
        rw [show cu * c ^ 3 * a = cu * a * c ^ 3 by ring, hc]; field_simp; ring
  have hb : b = 0 := by
    by_contra hb
    apply key
    · intro u
      obtain ⟨c, hc⟩ := hcube (u / (cl * b))
      have := Sb.sub_mem (hL c _ hv) hv
      convert this using 1
      ext
      · simp only [Prod.fst_sub, Prod.snd_sub]
        rw [show cl * c ^ 3 * b = cl * b * c ^ 3 by ring, hc]; field_simp; ring
      · simp
    · apply s2
      intro u
      obtain ⟨c, hc⟩ := hcube (u / (cl * b))
      have := Sb.sub_mem (hL c _ hv) hv
      convert this using 1
      ext
      · simp only [Prod.fst_sub, Prod.snd_sub]
        rw [show cl * c ^ 3 * b = cl * b * c ^ 3 by ring, hc]; field_simp; ring
      · simp
  rw [ha, hb]; rfl

end HD

end CFSG.Applications.LeanEval.FiveTransitive
