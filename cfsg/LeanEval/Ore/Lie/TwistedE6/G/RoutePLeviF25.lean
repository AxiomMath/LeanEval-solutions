module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviCert
public import Mathlib.FieldTheory.Finite.Basic

/-!
# ²E₆ Levi factor: the certificate over an arbitrary field with `25` elements

`φ x = (x mod 5) + (x / 5) i` (`i² = 2`) maps the codes of `RoutePLeviCert` bijectively and
multiplicatively onto any `F` with `|F| = 25`; `param_exists` is `cert` read in `F`.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6G.LeviMat

variable {F : Type} [Field F] [Finite F]

theorem charP_five (hF : Nat.card F = 25) : CharP F 5 := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨n, hpr, hn⟩ := FiniteField.card F p
  rw [← Nat.card_eq_fintype_card, hF] at hn
  have hd : p ∣ 5 ^ 2 := ⟨p ^ ((n : ℕ) - 1), by
    rw [show (5 : ℕ) ^ 2 = 25 by norm_num, hn, ← pow_succ']
    congr 1; have := n.pos; omega⟩
  have h5 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_five).1 (hpr.dvd_of_dvd_pow hd)
  subst h5; exact hp

theorem exists_i (hF : Nat.card F = 25) : ∃ i : F, i * i = 2 := by
  have : Fintype F := Fintype.ofFinite F
  haveI := charP_five hF
  have hc : ringChar F = 5 := ringChar.eq F 5
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff F 5 2).1 (by exact_mod_cast h)
    norm_num at this
  have hcard : Fintype.card F / 2 = 12 := by rw [← Nat.card_eq_fintype_card, hF]
  have h16 : (2 : F) ^ 4 = 1 := by
    have : ((16 : ℕ) : F) = ((1 : ℕ) : F) := by
      rw [show (16 : ℕ) = 1 + 5 * 3 by norm_num, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero F 5, zero_mul, add_zero]
    norm_num at this ⊢; exact this
  obtain ⟨r, hr⟩ := (FiniteField.isSquare_iff (by rw [hc]; norm_num) h2).2 (by
    rw [hcard, show 12 = 4 * 3 by norm_num, pow_mul, h16, one_pow])
  exact ⟨r, hr.symm⟩

variable (i : F)

/-- the code map -/
@[expose] def phi (x : ℕ) : F := ((x % 5 : ℕ) : F) + ((x / 5 % 5 : ℕ) : F) * i


section Phi

variable [CharP F 5] {i}

theorem cast_mod5 (n : ℕ) : ((n % 5 : ℕ) : F) = (n : F) :=
  (CharP.natCast_eq_natCast F 5).2 (Nat.mod_modEq n 5)

theorem phi_eq (x : ℕ) : phi i x = ((x % 5 : ℕ) : F) + ((x / 5 : ℕ) : F) * i := by
  rw [phi, cast_mod5 (x / 5)]

theorem cm_lt (x y : ℕ) : cm x y < 25 := by unfold cm; omega
theorem cs_lt (x y : ℕ) : cs x y < 25 := by unfold cs; omega

theorem phi_cm (hi : i * i = 2) (x y : ℕ) : phi i (cm x y) = phi i x * phi i y := by
  rw [phi_eq, phi_eq, phi_eq]
  have h1 : cm x y % 5 = ((x % 5) * (y % 5) + 2 * (x / 5) * (y / 5)) % 5 := by unfold cm; omega
  have h2 : cm x y / 5 = ((x % 5) * (y / 5) + (x / 5) * (y % 5)) % 5 := by unfold cm; omega
  rw [h1, h2, cast_mod5, cast_mod5]
  push_cast
  linear_combination (((x / 5 : ℕ) : F) * ((y / 5 : ℕ) : F)) * hi.symm

theorem phi_cs (x y : ℕ) (hx : x < 25) (hy : y < 25) : phi i (cs x y) = phi i x - phi i y := by
  rw [phi_eq, phi_eq, phi_eq]
  have h1 : cs x y % 5 = ((x % 5) + 5 - (y % 5)) % 5 := by unfold cs; omega
  have h2 : cs x y / 5 = ((x / 5) + 5 - (y / 5)) % 5 := by unfold cs; omega
  rw [h1, h2, cast_mod5, cast_mod5, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  have h5 : (5 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 5
  rw [h5]; ring

theorem phi_zero : phi i 0 = 0 := by simp [phi]
theorem phi_one : phi i 1 = 1 := by simp [phi]

theorem phi_eq_zero (hi : i * i = 2) {x : ℕ} (hx : x < 25) (h : phi i x = 0) : x = 0 := by
  rw [phi_eq] at h
  have hb : ((x / 5 : ℕ) : F) * ((x / 5 : ℕ) : F) * 2 = ((x % 5 : ℕ) : F) * ((x % 5 : ℕ) : F) := by
    rw [← hi]; linear_combination (((x / 5 : ℕ) : F) * i - ((x % 5 : ℕ) : F)) * h
  have hb' : ((x / 5 * (x / 5) * 2 : ℕ) : F) = ((x % 5 * (x % 5) : ℕ) : F) := by push_cast; exact hb
  have hm := (CharP.natCast_eq_natCast F 5).1 hb'
  have key : ∀ b < 5, ∀ a < 5, b * b * 2 ≡ a * a [MOD 5] → b = 0 := by decide
  have hb0 : x / 5 = 0 := key _ (by omega) _ (Nat.mod_lt _ (by norm_num)) hm
  rw [hb0, Nat.cast_zero, zero_mul, add_zero] at h
  have := (CharP.cast_eq_zero_iff F 5 _).1 h
  omega

theorem phi_inj (hi : i * i = 2) {x y : ℕ} (hx : x < 25) (hy : y < 25) (h : phi i x = phi i y) :
    x = y := by
  have h0 : phi i (cs x y) = 0 := by rw [phi_cs x y hx hy, h, sub_self]
  have := phi_eq_zero hi (cs_lt x y) h0
  have key : ∀ x < 25, ∀ y < 25, cs x y = 0 → x = y := by decide
  exact key x hx y hy this

theorem phi_surj (hF : Nat.card F = 25) (hi : i * i = 2) (z : F) : ∃ x < 25, phi i x = z := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hinj : Set.InjOn (phi i) (Finset.range 25 : Set ℕ) := fun x hx y hy h =>
    phi_inj hi (Finset.mem_range.1 hx) (Finset.mem_range.1 hy) h
  have hc : ((Finset.range 25).image (phi i)).card = Fintype.card F := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, ← Nat.card_eq_fintype_card, hF]
  have := Finset.eq_univ_of_card _ hc
  have hz : z ∈ (Finset.range 25).image (phi i) := by rw [this]; exact Finset.mem_univ z
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  exact ⟨x, Finset.mem_range.1 hx, rfl⟩

end Phi

/-- **Parameter certificate in `F`** (`|F| = 25`). -/
theorem param_exists (hF : Nat.card F = 25) (c u1 u2 : F) (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) :
    ∃ a1 γ : F, a1 * (c * c - c) - 1 ≠ 0 ∧ a1 * ((c * c - c) * u2) - a1 - u2 ≠ 0 ∧ u1 - a1 ≠ 0 ∧
      γ ^ 3 = 0 - (u1 - a1) * ((a1 * ((c * c - c) * u2) - a1 - u2) *
        (a1 * ((c * c - c) * u2) - a1 - u2) * ((a1 * (c * c - c) - 1) * (a1 * (c * c - c) - 1))) := by
  haveI := charP_five hF
  obtain ⟨i, hi⟩ := exists_i hF
  obtain ⟨xc, hxc, rfl⟩ := phi_surj hF hi c
  obtain ⟨x1, hx1, rfl⟩ := phi_surj hF hi u1
  obtain ⟨x2, hx2, rfl⟩ := phi_surj hF hi u2
  have n1 : x1 ≠ 0 := fun h => h1 (by rw [h, phi_zero])
  have n2 : x2 ≠ 0 := fun h => h2 (by rw [h, phi_zero])
  obtain ⟨a, ha, hchk⟩ := List.any_eq_true.1 (cert xc hxc x1 hx1 x2 hx2 n1 n2)
  have ha' : a < 25 := List.mem_range.1 ha
  simp only [chk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hD, hQ⟩, hX⟩, h8⟩ := hchk
  have hm := phi_cm (i := i) hi
  have hs : ∀ x y, x < 25 → y < 25 → phi i (cs x y) = phi i x - phi i y := fun x y hx hy =>
    phi_cs x y hx hy
  have ed : phi i (cs (cm xc xc) xc) = phi i xc * phi i xc - phi i xc := by
    rw [hs _ _ (cm_lt _ _) hxc, hm]
  have eD : phi i (cs (cm a (cs (cm xc xc) xc)) 1) = phi i a * (phi i xc * phi i xc - phi i xc) - 1 := by
    rw [hs _ _ (cm_lt _ _) (by norm_num), hm, ed, phi_one]
  have eQ : phi i (cs (cs (cm a (cm (cs (cm xc xc) xc) x2)) a) x2) =
      phi i a * ((phi i xc * phi i xc - phi i xc) * phi i x2) - phi i a - phi i x2 := by
    rw [hs _ _ (cs_lt _ _) hx2, hs _ _ (cm_lt _ _) ha', hm, hm, ed]
  have eX : phi i (cs x1 a) = phi i x1 - phi i a := hs _ _ hx1 ha'
  set z := cs 0 (cm (cs x1 a) (cm (cm (cs (cs (cm a (cm (cs (cm xc xc) xc) x2)) a) x2)
    (cs (cs (cm a (cm (cs (cm xc xc) xc) x2)) a) x2)) (cm (cs (cm a (cs (cm xc xc) xc)) 1)
    (cs (cm a (cs (cm xc xc) xc)) 1)))) with hz
  have ez : phi i z = 0 - (phi i x1 - phi i a) *
      ((phi i a * ((phi i xc * phi i xc - phi i xc) * phi i x2) - phi i a - phi i x2) *
        (phi i a * ((phi i xc * phi i xc - phi i xc) * phi i x2) - phi i a - phi i x2) *
        ((phi i a * (phi i xc * phi i xc - phi i xc) - 1) *
          (phi i a * (phi i xc * phi i xc - phi i xc) - 1))) := by
    rw [hz, hs _ _ (by norm_num) (cm_lt _ _), phi_zero, hm, hm, hm, hm, eX, eQ, eD]
  have e8 : phi i z ^ 8 = 1 := by
    have : phi i (c8 z) = phi i z ^ 8 := by
      simp only [c8, hm]; ring
    rw [← this, h8, phi_one]
  refine ⟨phi i a, phi i z ^ 3, ?_, ?_, ?_, ?_⟩
  · rw [← eD]; exact fun h => hD (phi_eq_zero hi (cs_lt _ _) h)
  · rw [← eQ]; exact fun h => hQ (phi_eq_zero hi (cs_lt _ _) h)
  · rw [← eX]; exact fun h => hX (phi_eq_zero hi (cs_lt _ _) h)
  · rw [← ez, ← pow_mul, show 3 * 3 = 8 + 1 by norm_num, pow_succ, e8, one_mul]

end CFSG.LeanEval.Ore.TwistedE6G.LeviMat
