module

public import CFSG.LieType.Ree.SuzukiBruhatNormalForm
public import CFSG.LieType.Ree.SuzukiFrobeniusExponents
public import CFSG.LieType.Ree.SuzukiNorm

/-!
# Sz(K): Gauss decomposition with torus part (core)

Inside `Sz(K) ⊂ GL₄(K)`: `x₀ · (W S(s,w) W) = (W S(p,P) W) · D(L) · S(q,r)` and the torus
parameter `L` is read off the `(3,3)` matrix entry
`F(u,v,s,w) = N(u,v)·N(s,w) + (u^(θ+1)+v)·w + u·s + 1`.
-/

public section

namespace CFSG.LeanEval.Ore.SzTorus

open CFSG.Blueprint CFSG.LieType.Ree Matrix

variable {a : ℕ} {K : Type} [Field K]

/-- The `(3,3)` entry of `S(u,v) · (W S(s,w) W)`. -/
@[expose] def szF (a : ℕ) (u v s w : K) : K :=
  suzukiN a u v * suzukiN a s w + (u ^ (2 ^ (a + 1) + 1) + v) * w + u * s + 1

theorem entry33_S_WSW (u v s w : K) :
    ((suzukiSElt a K u v * (suzukiWElt a K * suzukiSElt a K s w * suzukiWElt a K) :
      suzukiGroup a K) : GL (Fin 4) K).1 3 3 = szF a u v s w := by
  simp only [Subgroup.coe_mul, Units.val_mul, coe_suzukiSElt, coe_suzukiWElt, szF]
  simp [Matrix.mul_apply, Fin.sum_univ_four, suzukiS, suzukiW]

theorem entry33_YDS (p P q r : K) (L : Kˣ) :
    ((suzukiWElt a K * suzukiSElt a K p P * suzukiWElt a K * suzukiDElt a K L *
      suzukiSElt a K q r : suzukiGroup a K) : GL (Fin 4) K).1 3 3 =
      ((L ^ (-1 - (2 ^ a : ℤ)) : Kˣ) : K) := by
  simp only [Subgroup.coe_mul, Units.val_mul, coe_suzukiSElt, coe_suzukiWElt, coe_suzukiDElt]
  simp [Matrix.mul_apply, Fin.sum_univ_four, suzukiS, suzukiW, suzukiD, Matrix.diagonal_apply]

/-- `(3,3)` entry of `W S D` is `0`. -/
theorem entry33_WSD (p P : K) (L : Kˣ) :
    ((suzukiWElt a K * suzukiSElt a K p P * suzukiDElt a K L : suzukiGroup a K) :
      GL (Fin 4) K).1 3 3 = 0 := by
  simp only [Subgroup.coe_mul, Units.val_mul, coe_suzukiSElt, coe_suzukiWElt, coe_suzukiDElt]
  simp [Matrix.mul_apply, Fin.sum_univ_four, suzukiS, suzukiW, suzukiD, Matrix.diagonal_apply]

variable [Finite K] (hK : Nat.card K = 2 ^ (2 * a + 1))

theorem W_W_mul (g : suzukiGroup a K) : suzukiWElt a K * (suzukiWElt a K * g) = g := by
  rw [← mul_assoc, suzukiWElt_mul_self, one_mul]

include hK in
theorem decomp (u v s w : K) (huv : (u, v) ≠ (0, 0)) (hF : szF a u v s w ≠ 0) :
    ∃ p P q r : K, ∃ L : Kˣ,
      suzukiSElt a K u v * (suzukiWElt a K * suzukiSElt a K s w * suzukiWElt a K) =
        suzukiWElt a K * suzukiSElt a K p P * suzukiWElt a K * suzukiDElt a K L *
          suzukiSElt a K q r := by
  obtain ⟨u₁, v₁, l, c, d, h1⟩ := exists_W_S_W hK huv
  have hx : suzukiSElt a K u v * (suzukiWElt a K * suzukiSElt a K s w * suzukiWElt a K) =
      suzukiWElt a K * suzukiSElt a K u₁ v₁ * suzukiDElt a K l *
        (suzukiWElt a K * (suzukiSElt a K c d * suzukiSElt a K s w) * suzukiWElt a K) := by
    have : suzukiSElt a K u v = suzukiWElt a K * (suzukiSElt a K u₁ v₁ * suzukiDElt a K l *
        suzukiWElt a K * suzukiSElt a K c d) * suzukiWElt a K := by
      rw [← h1]; simp only [mul_assoc, W_W_mul, suzukiWElt_mul_self, mul_one]
    rw [this]
    simp only [mul_assoc, W_W_mul, suzukiWElt_mul_self, mul_one]
  rw [suzukiSElt_mul hK] at hx
  by_cases h0 : (c + s, d + w + c ^ 2 ^ (a + 1) * s) = (0, 0)
  · exfalso
    obtain ⟨h0a, h0b⟩ := Prod.mk.inj h0
    rw [h0a, h0b, suzukiSElt_zero_zero hK] at hx
    have e := entry33_S_WSW (a := a) u v s w
    rw [hx] at e
    have e2 : ((suzukiWElt a K * suzukiSElt a K u₁ v₁ * suzukiDElt a K l *
        (suzukiWElt a K * 1 * suzukiWElt a K) : suzukiGroup a K) : GL (Fin 4) K).1 3 3 = 0 := by
      have : suzukiWElt a K * suzukiSElt a K u₁ v₁ * suzukiDElt a K l *
        (suzukiWElt a K * 1 * suzukiWElt a K) = suzukiWElt a K * suzukiSElt a K u₁ v₁ *
          suzukiDElt a K l := by
        simp only [mul_one, suzukiWElt_mul_self]
      rw [this]; exact entry33_WSD _ _ _
    exact hF (e.symm.trans e2)
  · obtain ⟨u₂, v₂, l₂, c₂, d₂, h2⟩ := exists_W_S_W hK h0
    rw [h2] at hx
    have hc := suzukiDElt_conj' hK l u₂ v₂
    set S3 := suzukiSElt a K ((l⁻¹ : Kˣ) * u₂) (((l⁻¹ : Kˣ) : K) ^ (2 ^ (a + 1) + 1) * v₂) with hS3
    have hDS : suzukiDElt a K l * suzukiSElt a K u₂ v₂ = S3 * suzukiDElt a K l := by
      rw [← hc]; group
    obtain ⟨p', P', hp'⟩ : ∃ p' P' : K, suzukiSElt a K u₁ v₁ * S3 = suzukiSElt a K p' P' := by
      rw [hS3, suzukiSElt_mul hK]; exact ⟨_, _, rfl⟩
    refine ⟨p', P', c₂, d₂, (l * l₂)⁻¹, ?_⟩
    rw [hx]
    have hWD : suzukiWElt a K * suzukiDElt a K (l * l₂) * suzukiWElt a K =
        suzukiDElt a K (l * l₂)⁻¹ := suzukiWElt_D_W hK _
    calc suzukiWElt a K * suzukiSElt a K u₁ v₁ * suzukiDElt a K l *
          (suzukiSElt a K u₂ v₂ * suzukiDElt a K l₂ * suzukiWElt a K * suzukiSElt a K c₂ d₂)
        = suzukiWElt a K * (suzukiSElt a K u₁ v₁ * (suzukiDElt a K l * suzukiSElt a K u₂ v₂) *
            suzukiDElt a K l₂ * suzukiWElt a K * suzukiSElt a K c₂ d₂) := by simp only [mul_assoc]
      _ = suzukiWElt a K * (suzukiSElt a K p' P' * (suzukiDElt a K l * suzukiDElt a K l₂) *
            suzukiWElt a K * suzukiSElt a K c₂ d₂) := by
          rw [hDS, ← hp']; simp only [mul_assoc]
      _ = suzukiWElt a K * suzukiSElt a K p' P' * suzukiWElt a K *
            (suzukiWElt a K * suzukiDElt a K (l * l₂) * suzukiWElt a K) *
            suzukiSElt a K c₂ d₂ := by
          rw [suzukiDElt_mul]; simp only [mul_assoc, W_W_mul]
      _ = _ := by rw [hWD]

include hK in
theorem exists_szF_eq (s w : K) (hsw : (s, w) ≠ (0, 0)) (c₀ : K) :
    ∃ u v : K, szF a u v s w = c₀ := by
  obtain ⟨hchar, ⟨φ, hφ⟩, -⟩ := suzuki_frobenius_exponents a K hK
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hNs : suzukiN a s w ≠ 0 := fun h => hsw (Prod.ext
    ((suzuki_norm_nonzero a K hK s w).1 h).1 ((suzuki_norm_nonzero a K hK s w).1 h).2)
  set Ns := suzukiN a s w with hNsdef
  set u := w / Ns with hu
  have huN : Ns * u = w := by rw [hu]; field_simp
  set R := Ns * u ^ (2 ^ (a + 1) + 2) + u ^ (2 ^ (a + 1) + 1) * w + u * s + 1 with hR
  refine ⟨u, φ.symm ((c₀ - R) / Ns), ?_⟩
  have hv : (φ.symm ((c₀ - R) / Ns)) ^ 2 ^ (a + 1) = (c₀ - R) / Ns := by
    rw [← hφ, RingEquiv.apply_symm_apply]
  set v := φ.symm ((c₀ - R) / Ns)
  have key : szF a u v s w = Ns * v ^ 2 ^ (a + 1) + (Ns * u + w) * v + R := by
    simp only [szF, suzukiN, hR, hNsdef]; ring
  rw [key, hv, huN]
  have : w + w = 0 := by linear_combination w * h2
  rw [this]
  field_simp
  ring

include hK in
theorem lemmaA (s w : K) (hsw : (s, w) ≠ (0, 0)) (l₀ : Kˣ) (t v : K) :
    ∃ u v₀ A B : K, ∃ x₂ ∈ suzukiU a K,
      suzukiSElt a K u v₀ *
          (suzukiWElt a K * suzukiSElt a K s w * suzukiWElt a K * suzukiDElt a K l₀ *
            suzukiSElt a K t v) * (suzukiSElt a K u v₀)⁻¹ =
        (suzukiWElt a K * suzukiSElt a K A B * suzukiWElt a K) * x₂ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hbij⟩ := suzuki_frobenius_exponents a K hK
  obtain ⟨u, v₀, hF⟩ := exists_szF_eq hK s w hsw (((l₀ ^ (1 + 2 ^ a : ℤ) : Kˣ) : K))
  by_cases h00 : (u, v₀) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h00
    have hF1 : szF a (0 : K) 0 s w = 1 := by
      have hN0 : suzukiN a (0 : K) 0 = 0 := (suzuki_norm_nonzero a K hK 0 0).2 ⟨rfl, rfl⟩
      simp [szF, hN0]
    have hl : l₀ ^ (1 + 2 ^ a : ℤ) = 1 := by
      apply Units.ext; rw [← hF, hF1]; rfl
    have hl1 : l₀ = 1 := hbij.1 (by simpa using hl)
    subst hl1
    refine ⟨0, 0, s, w, suzukiSElt a K t v, suzukiSElt_mem_suzukiU a K t v, ?_⟩
    rw [suzukiSElt_zero_zero hK, suzukiDElt_one]
    simp
  · have hF0 : szF a u v₀ s w ≠ 0 := by
      rw [hF]; exact Units.ne_zero _
    obtain ⟨p, P, q, r, L, hdec⟩ := decomp hK u v₀ s w h00 hF0
    have e1 := entry33_S_WSW (a := a) u v₀ s w
    rw [hdec, entry33_YDS] at e1
    have hL : L⁻¹ = l₀ := by
      apply hbij.1
      apply Units.ext
      simp only
      rw [← hF, ← e1]
      rw [_root_.inv_zpow']; congr 2; ring
    have hL' : L = l₀⁻¹ := by rw [← hL, inv_inv]
    subst hL'
    have hDS := suzukiDElt_conj hK l₀ q r
    obtain ⟨u', v', hS'⟩ : ∃ u' v' : K, (suzukiDElt a K l₀)⁻¹ * suzukiSElt a K q r *
        suzukiDElt a K l₀ = suzukiSElt a K u' v' := ⟨_, _, hDS⟩
    refine ⟨u, v₀, p, P, suzukiSElt a K u' v' * suzukiSElt a K t v * (suzukiSElt a K u v₀)⁻¹,
      mul_mem (mul_mem (suzukiSElt_mem_suzukiU a K u' v') (suzukiSElt_mem_suzukiU a K t v))
        (inv_mem (suzukiSElt_mem_suzukiU a K u v₀)), ?_⟩
    have e3 : suzukiSElt a K u v₀ *
          (suzukiWElt a K * suzukiSElt a K s w * suzukiWElt a K * suzukiDElt a K l₀ *
            suzukiSElt a K t v) * (suzukiSElt a K u v₀)⁻¹ =
        (suzukiSElt a K u v₀ * (suzukiWElt a K * suzukiSElt a K s w * suzukiWElt a K)) *
          suzukiDElt a K l₀ * suzukiSElt a K t v * (suzukiSElt a K u v₀)⁻¹ := by
      simp only [mul_assoc]
    rw [e3, hdec]
    have e4 : (suzukiDElt a K l₀⁻¹) = (suzukiDElt a K l₀)⁻¹ := (suzukiDElt_inv l₀).symm
    rw [e4, ← hS']
    group

include hK in
theorem D_W (l : Kˣ) : suzukiDElt a K l * suzukiWElt a K = suzukiWElt a K * suzukiDElt a K l⁻¹ := by
  have h := suzukiWElt_D_W hK l⁻¹
  rw [inv_inv] at h
  rw [← h]
  simp only [mul_assoc, suzukiWElt_mul_self, mul_one]

include hK in
theorem D_conj_WSW (l : Kˣ) (u v : K) :
    suzukiDElt a K l * (suzukiWElt a K * suzukiSElt a K u v * suzukiWElt a K) *
        (suzukiDElt a K l)⁻¹ =
      suzukiWElt a K * suzukiSElt a K ((l : K) * u) ((l : K) ^ (2 ^ (a + 1) + 1) * v) *
        suzukiWElt a K := by
  have h1 := suzukiDElt_conj hK l u v
  have h2 : suzukiWElt a K * (suzukiDElt a K l)⁻¹ = suzukiDElt a K l * suzukiWElt a K := by
    rw [D_W hK l, suzukiDElt_inv]
  calc suzukiDElt a K l * (suzukiWElt a K * suzukiSElt a K u v * suzukiWElt a K) *
        (suzukiDElt a K l)⁻¹
      = (suzukiDElt a K l * suzukiWElt a K) * suzukiSElt a K u v *
          (suzukiWElt a K * (suzukiDElt a K l)⁻¹) := by simp only [mul_assoc]
    _ = (suzukiWElt a K * (suzukiDElt a K l)⁻¹) * suzukiSElt a K u v *
          (suzukiDElt a K l * suzukiWElt a K) := by
        rw [h2]
    _ = suzukiWElt a K * ((suzukiDElt a K l)⁻¹ * suzukiSElt a K u v * suzukiDElt a K l) *
          suzukiWElt a K := by simp only [mul_assoc]
    _ = _ := by rw [h1]

include hK in
theorem unit_add_one_ne {l₀ : Kˣ} (hl : l₀ ≠ 1) : (l₀ : K) + 1 ≠ 0 := by
  have h2 : (2 : K) = 0 := by
    obtain ⟨hchar, -⟩ := suzuki_frobenius_exponents a K hK
    exact_mod_cast CharP.cast_eq_zero K 2
  intro h
  apply hl
  apply Units.ext
  show (l₀ : K) = 1
  linear_combination h - h2

include hK in
theorem fpf (l₀ : Kˣ) (hl : l₀ ≠ 1) (t v : K) :
    ∃ a' b' : K, suzukiSElt a K a' b' * (suzukiDElt a K l₀ * suzukiSElt a K t v) *
      (suzukiSElt a K a' b')⁻¹ = suzukiDElt a K l₀ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbij, -⟩ := suzuki_frobenius_exponents a K hK
  have h2 : (2 : K) = 0 := by
    obtain ⟨hchar, -⟩ := suzuki_frobenius_exponents a K hK
    exact_mod_cast CharP.cast_eq_zero K 2
  have hl1 : (l₀ : K) + 1 ≠ 0 := unit_add_one_ne hK hl
  have hlθ : (l₀ : K) ^ (2 ^ (a + 1) + 1) + 1 ≠ 0 := by
    intro h
    have hu : l₀ ^ (2 ^ (a + 1) + 1 : ℤ) = 1 := by
      apply Units.ext
      rw [show (2 ^ (a + 1) + 1 : ℤ) = ((2 ^ (a + 1) + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        Units.val_pow_eq_pow_val]
      show (l₀ : K) ^ (2 ^ (a + 1) + 1) = 1
      linear_combination h - h2
    exact hl (hbij.1 (by simpa using hu))
  refine ⟨t / ((l₀ : K) + 1), (v + (t / ((l₀ : K) + 1)) ^ (2 ^ (a + 1) + 1) *
      ((l₀ : K) ^ (2 ^ (a + 1) + 1) + (l₀ : K) ^ 2 ^ (a + 1))) / ((l₀ : K) ^ (2 ^ (a + 1) + 1) + 1),
    ?_⟩
  set a' := t / ((l₀ : K) + 1) with ha'
  set b' := (v + a' ^ (2 ^ (a + 1) + 1) *
      ((l₀ : K) ^ (2 ^ (a + 1) + 1) + (l₀ : K) ^ 2 ^ (a + 1))) / ((l₀ : K) ^ (2 ^ (a + 1) + 1) + 1)
    with hb'
  have hX : ((l₀ : K) + 1) * a' = t := by rw [ha']; field_simp
  have hY : b' * ((l₀ : K) ^ (2 ^ (a + 1) + 1) + 1) = v + a' ^ (2 ^ (a + 1) + 1) *
      ((l₀ : K) ^ (2 ^ (a + 1) + 1) + (l₀ : K) ^ 2 ^ (a + 1)) := by rw [hb']; field_simp
  clear_value a' b'
  have key : (suzukiDElt a K l₀)⁻¹ * (suzukiSElt a K a' b')⁻¹ * suzukiDElt a K l₀ *
      suzukiSElt a K a' b' = suzukiSElt a K t v := by
    rw [suzukiSElt_inv hK, suzukiDElt_conj hK, suzukiSElt_mul hK]
    rw [suzukiSElt_inj]
    constructor
    · linear_combination hX
    · linear_combination hY + (a' ^ (2 ^ (a + 1) + 1) * ((l₀ : K) ^ (2 ^ (a + 1) + 1) +
        (l₀ : K) ^ 2 ^ (a + 1))) * h2
  rw [← key]
  group

include hK in
theorem WSW_inv (u v : K) :
    (suzukiWElt a K * suzukiSElt a K u v * suzukiWElt a K)⁻¹ =
      suzukiWElt a K * (suzukiSElt a K u v)⁻¹ * suzukiWElt a K := by
  have : (suzukiWElt a K)⁻¹ = suzukiWElt a K := inv_eq_of_mul_eq_one_right suzukiWElt_mul_self
  simp only [_root_.mul_inv_rev, this, mul_assoc]

include hK in
/-- Sz-level `sz_torus_gauss`. -/
theorem sz_final (s w : K) (l₀ : Kˣ) (t v : K) :
    ∃ x₀ ∈ suzukiU a K, ∃ P Q : K, ∃ x₂ ∈ suzukiU a K, ∃ A B : K, ∃ x₃ ∈ suzukiU a K,
      (x₀ * (suzukiWElt a K * suzukiSElt a K P Q * suzukiWElt a K) * x₂) *
          (suzukiWElt a K * suzukiSElt a K s w * suzukiWElt a K * suzukiDElt a K l₀ *
            suzukiSElt a K t v) *
        (x₀ * (suzukiWElt a K * suzukiSElt a K P Q * suzukiWElt a K) * x₂)⁻¹ =
        (suzukiWElt a K * suzukiSElt a K A B * suzukiWElt a K) * x₃ := by
  have hW1 : suzukiWElt a K * suzukiSElt a K 0 0 * suzukiWElt a K = 1 := by
    rw [suzukiSElt_zero_zero hK, mul_one, suzukiWElt_mul_self]
  by_cases hsw : (s, w) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsw
    by_cases hl : l₀ = 1
    · subst hl
      refine ⟨1, one_mem _, 0, 0, 1, one_mem _, 0, 0, suzukiSElt a K t v,
        suzukiSElt_mem_suzukiU a K t v, ?_⟩
      rw [hW1, suzukiDElt_one]; simp
    · obtain ⟨a', b', hfpf⟩ := fpf hK l₀ hl t v
      set ŷ := suzukiWElt a K * suzukiSElt a K 1 0 * suzukiWElt a K with hŷ
      have hD : suzukiDElt a K l₀ * ŷ * (suzukiDElt a K l₀)⁻¹ =
          suzukiWElt a K * suzukiSElt a K ((l₀ : K) * 1) ((l₀ : K) ^ (2 ^ (a + 1) + 1) * 0) *
            suzukiWElt a K := D_conj_WSW hK l₀ 1 0
      rw [mul_zero, mul_one] at hD
      set Z := suzukiWElt a K * suzukiSElt a K (l₀ : K) 0 * suzukiWElt a K with hZ
      -- y₄ = ŷ * Z⁻¹
      obtain ⟨s₄, w₄, hy₄, hs₄⟩ : ∃ s₄ w₄ : K, ŷ * Z⁻¹ =
          suzukiWElt a K * suzukiSElt a K s₄ w₄ * suzukiWElt a K ∧ s₄ = 1 + (l₀ : K) := by
        refine ⟨1 + (l₀ : K), (l₀ : K) ^ (2 ^ (a + 1) + 1) + 1 ^ 2 ^ (a + 1) * (l₀ : K), ?_, rfl⟩
        have e1 : ∀ x y : suzukiGroup a K, (suzukiWElt a K * x * suzukiWElt a K) *
            (suzukiWElt a K * y * suzukiWElt a K) = suzukiWElt a K * (x * y) * suzukiWElt a K :=
          fun x y => by simp only [mul_assoc, W_W_mul]
        rw [hŷ, hZ, WSW_inv hK, suzukiSElt_inv hK, e1, suzukiSElt_mul hK]
        congr 3 <;> first | rfl | simp | ring
      have hsw₄ : (s₄, w₄) ≠ (0, 0) := by
        intro h
        obtain ⟨h1, -⟩ := Prod.mk.inj h
        apply unit_add_one_ne hK hl
        rw [hs₄] at h1
        linear_combination h1
      obtain ⟨u, v₀, A, B, x₂', hx₂', hh⟩ := lemmaA hK s₄ w₄ hsw₄ l₀ 0 0
      refine ⟨suzukiSElt a K u v₀, suzukiSElt_mem_suzukiU a K u v₀, 1, 0, suzukiSElt a K a' b',
        suzukiSElt_mem_suzukiU a K a' b', A, B, x₂', hx₂', ?_⟩
      rw [hW1, one_mul, ← hŷ]
      have hc : ŷ * suzukiDElt a K l₀ * ŷ⁻¹ = (ŷ * Z⁻¹) * suzukiDElt a K l₀ := by
        rw [← hD]; group
      rw [suzukiSElt_zero_zero hK, mul_one] at hh
      calc _ = suzukiSElt a K u v₀ * (ŷ * (suzukiSElt a K a' b' *
              (suzukiDElt a K l₀ * suzukiSElt a K t v) * (suzukiSElt a K a' b')⁻¹) * ŷ⁻¹) *
            (suzukiSElt a K u v₀)⁻¹ := by group
        _ = suzukiSElt a K u v₀ * (ŷ * suzukiDElt a K l₀ * ŷ⁻¹) * (suzukiSElt a K u v₀)⁻¹ := by
            rw [hfpf]
        _ = _ := by rw [hc, hy₄]; exact hh
  · obtain ⟨u, v₀, A, B, x₂, hx₂, h⟩ := lemmaA hK s w hsw l₀ t v
    refine ⟨suzukiSElt a K u v₀, suzukiSElt_mem_suzukiU a K u v₀, 0, 0, 1, one_mem _, A, B, x₂, hx₂,
      ?_⟩
    rw [hW1]; simpa using h

end CFSG.LeanEval.Ore.SzTorus
