module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.zerochange.Quad

/-! # Group version of `quad_zeros` — node `kt-zerochange` -/

public section

namespace NikolovSegal.KeyThm

/-- Multiplicative form of `quad_zeros`: `Γ / Z0` is an elementary abelian `p`-group and
`E : Γ → W` is constant on `Z0`-cosets with `E (x y) = E x * E y * D x y`, `D` bimultiplicative. -/
theorem quad_zeros_group {Γ W : Type*} [Group Γ] [Finite Γ] [CommGroup W] [Finite W]
    (p : ℕ) [Fact p.Prime] (Z0 : Subgroup Γ) [Z0.Normal]
    (hcomm : ∀ x y : Γ, x * y * x⁻¹ * y⁻¹ ∈ Z0) (hexp : ∀ x : Γ, x ^ p ∈ Z0)
    (hW : ∀ w : W, w ^ p = 1)
    (E : Γ → W) (D : Γ → Γ → W)
    (hE1 : E 1 = 1) (hEz : ∀ x, ∀ z ∈ Z0, E (x * z) = E x)
    (hE : ∀ x y, E (x * y) = E x * E y * D x y)
    (hDl : ∀ x x' y, D (x * x') y = D x y * D x' y)
    (hDr : ∀ x y y', D x (y * y') = D x y * D x y') :
    Nat.card Γ ≤ Nat.card W ^ 2 * Nat.card {x : Γ // E x = 1} := by
  classical
  have hEz1 : ∀ z ∈ Z0, E z = 1 := fun z hz => by simpa [hE1] using hEz 1 z hz
  have hDz : ∀ z ∈ Z0, ∀ y, D z y = 1 := by
    intro z hz y
    have h1 : E (z * y) = E y := by
      have : z * y = y * (y⁻¹ * z * y) := by group
      rw [this]; exact hEz y _ (by simpa using (inferInstance : Z0.Normal).conj_mem z hz y⁻¹)
    have h2 := hE z y
    rw [h1, hEz1 z hz, one_mul] at h2
    exact (mul_eq_left.mp h2.symm)
  have hDz' : ∀ x, ∀ z ∈ Z0, D x z = 1 := by
    intro x z hz
    have h2 := hE x z
    rw [hEz x z hz, hEz1 z hz, mul_one] at h2
    exact (mul_eq_left.mp h2.symm)
  have hDl' : ∀ x y, ∀ z ∈ Z0, D (x * z) y = D x y := fun x y z hz => by
    rw [hDl, hDz z hz, mul_one]
  have hDr' : ∀ x y, ∀ z ∈ Z0, D x (y * z) = D x y := fun x y z hz => by
    rw [hDr, hDz' x z hz, mul_one]
  letI : CommGroup (Γ ⧸ Z0) :=
    { (inferInstance : Group (Γ ⧸ Z0)) with
      mul_comm := fun a b => by
        induction a using QuotientGroup.induction_on with | _ x =>
        induction b using QuotientGroup.induction_on with | _ y =>
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        simpa [mul_assoc] using hcomm y⁻¹ x⁻¹ }
  have hout : ∀ a : Γ, ∃ z ∈ Z0, (QuotientGroup.mk a : Γ ⧸ Z0).out = a * z := fun a => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Z0 a
    exact ⟨h, h.2, hh⟩
  let E' : Γ ⧸ Z0 → W := fun q => E q.out
  let D' : Γ ⧸ Z0 → Γ ⧸ Z0 → W := fun q r => D q.out r.out
  have hE' : ∀ a : Γ, E' (QuotientGroup.mk a) = E a := fun a => by
    obtain ⟨z, hz, h⟩ := hout a
    simp only [E', h]; exact hEz a z hz
  have hD' : ∀ a b : Γ, D' (QuotientGroup.mk a) (QuotientGroup.mk b) = D a b := fun a b => by
    obtain ⟨z, hz, h⟩ := hout a
    obtain ⟨z', hz', h'⟩ := hout b
    simp only [D', h, h']; rw [hDl' _ _ _ hz, hDr' _ _ _ hz']
  have hDmul_l : ∀ q q' r, D' (q * q') r = D' q r * D' q' r := by
    intro q q' r
    induction q using QuotientGroup.induction_on with | _ a =>
    induction q' using QuotientGroup.induction_on with | _ a' =>
    induction r using QuotientGroup.induction_on with | _ b =>
    rw [← QuotientGroup.mk_mul, hD', hD', hD', hDl]
  have hDmul_r : ∀ q r r', D' q (r * r') = D' q r * D' q r' := by
    intro q r r'
    induction q using QuotientGroup.induction_on with | _ a =>
    induction r using QuotientGroup.induction_on with | _ b =>
    induction r' using QuotientGroup.induction_on with | _ b' =>
    rw [← QuotientGroup.mk_mul, hD', hD', hD', hDr]
  let Dh : Additive (Γ ⧸ Z0) →+ Additive (Γ ⧸ Z0) →+ Additive W :=
    AddMonoidHom.mk'
      (fun v => AddMonoidHom.mk' (fun w => Additive.ofMul (D' v.toMul w.toMul))
        (fun w w' => hDmul_r _ _ _))
      (fun v v' => by ext w; exact hDmul_l _ _ _)
  have key := quad_zeros (V := Additive (Γ ⧸ Z0)) (W := Additive W) p
    (fun x => by
      induction x using Additive.rec with | _ q =>
      induction q using QuotientGroup.induction_on with | _ a =>
      rw [← ofMul_pow, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).2 (hexp a)]; rfl)
    (fun w => by
      induction w using Additive.rec with | _ w =>
      rw [← ofMul_pow, hW]; rfl)
    (fun v => Additive.ofMul (E' v.toMul)) Dh
    (by simp only [E']; show Additive.ofMul (E' 1) = 0
        rw [show (1 : Γ ⧸ Z0) = QuotientGroup.mk 1 from rfl, hE', hE1]; rfl)
    (fun v w => by
      induction v using Additive.rec with | _ q =>
      induction w using Additive.rec with | _ r =>
      induction q using QuotientGroup.induction_on with | _ a =>
      induction r using QuotientGroup.induction_on with | _ b =>
      show Additive.ofMul (E' (QuotientGroup.mk a * QuotientGroup.mk b)) = _
      rw [← QuotientGroup.mk_mul, hE', hE]
      show _ = Additive.ofMul (E' _) + Additive.ofMul (E' _) + Additive.ofMul (D' _ _)
      simp only [toMul_ofMul]; rw [hE', hE', hD']; rfl)
  set S' := {v : Additive (Γ ⧸ Z0) // Additive.ofMul (E' v.toMul) = (0 : Additive W)}
  have hcardV : Nat.card (Additive (Γ ⧸ Z0)) = Nat.card (Γ ⧸ Z0) :=
    Nat.card_congr Additive.toMul
  have hcardW : Nat.card (Additive W) = Nat.card W := Nat.card_congr Additive.toMul
  have hmk : ∀ (q : Γ ⧸ Z0) (z : Z0), (QuotientGroup.mk (q.out * z.1) : Γ ⧸ Z0) = q := by
    intro q z
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq',
      (QuotientGroup.eq_one_iff _).2 z.2, mul_one]
  have hinj : Function.Injective (fun p : S' × Z0 => (⟨(p.1.1.toMul).out * p.2.1, by
      rw [hEz _ _ p.2.2]
      exact (p.1.2 : E' p.1.1.toMul = 1)⟩ : {x : Γ // E x = 1})) := by
    rintro ⟨⟨v, hv⟩, z⟩ ⟨⟨v', hv'⟩, z'⟩ h
    have h1 : v.toMul.out * z.1 = v'.toMul.out * z'.1 := congrArg Subtype.val h
    have h2 : v.toMul = v'.toMul := by
      rw [← hmk v.toMul z, ← hmk v'.toMul z', h1]
    have h3 : v = v' := h2
    subst h3
    have := mul_left_cancel h1
    rw [Subtype.ext this]
  have hle : Nat.card (S' × Z0) ≤ Nat.card {x : Γ // E x = 1} := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod] at hle
  have hΓ := Subgroup.card_eq_card_quotient_mul_card_subgroup Z0
  rw [hcardV, hcardW] at key
  calc Nat.card Γ = Nat.card (Γ ⧸ Z0) * Nat.card Z0 := hΓ
    _ ≤ (Nat.card W ^ 2 * Nat.card S') * Nat.card Z0 := Nat.mul_le_mul_right _ key
    _ = Nat.card W ^ 2 * (Nat.card S' * Nat.card Z0) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hle

end NikolovSegal.KeyThm
