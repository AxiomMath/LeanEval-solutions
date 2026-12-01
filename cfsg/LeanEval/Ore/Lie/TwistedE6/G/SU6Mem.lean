module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Block
public import CFSG.ClassicalGroups.SpecialLinear.CyclicRootGroups
public import CFSG.LieType.Steinberg.Minuscule.ChevExtras

/-!
# `φ₆ : SL₆(k) →* minGroup k` (the `SU₆` embedding)

`φ₆` takes the simple elementary matrices to `slHom`-images, hence into `minGroup`; the other
elementary matrices are commutators of simple ones.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley Matrix
open scoped MatrixGroups commutatorElement

variable {k : Type*} [Field k]

theorem comm_tv6 (i m j : Fin 6) (him : i ≠ m) (hmj : m ≠ j) (hij : i ≠ j) (c d : k) :
    ⁅tv6 i m him c, tv6 m j hmj d⁆ = tv6 i j hij (c * d) := by
  classical
  apply Subtype.ext
  rw [commutatorElement_def]
  have hinv1 : ((tv6 i m him c)⁻¹ : SL(6, k)) = tv6 i m him (-c) := tv6_inv _ _ _ _
  have hinv2 : ((tv6 m j hmj d)⁻¹ : SL(6, k)) = tv6 m j hmj (-d) := tv6_inv _ _ _ _
  simp only [Matrix.SpecialLinearGroup.coe_mul, hinv1, hinv2, coe_tv6]
  have e1 : Matrix.single i m c * Matrix.single m j d = Matrix.single i j (c * d) :=
    Matrix.single_mul_single_same c i m j d
  have e2 : ∀ (a b : k), Matrix.single i m a * Matrix.single i m b = (0 : Matrix (Fin 6) (Fin 6) k) :=
    fun a b => Matrix.single_mul_single_of_ne a i m i him.symm b
  have e3 : ∀ (a b : k), Matrix.single m j a * Matrix.single m j b = (0 : Matrix (Fin 6) (Fin 6) k) :=
    fun a b => Matrix.single_mul_single_of_ne a m j m hmj.symm b
  have e4 : ∀ (a b : k), Matrix.single m j a * Matrix.single i m b = (0 : Matrix (Fin 6) (Fin 6) k) :=
    fun a b => Matrix.single_mul_single_of_ne a m j i hij.symm b
  have e1' : ∀ (a b : k), Matrix.single i m a * Matrix.single m j b = Matrix.single i j (a * b) :=
    fun a b => Matrix.single_mul_single_same a i m j b
  have hn : Matrix.single i j (-(c * d)) = -Matrix.single i j (c * d) := by
    rw [← Matrix.single_neg]
  have s1 : Matrix.single i m (-c) = -Matrix.single i m c := by rw [← Matrix.single_neg]
  have s2 : Matrix.single m j (-d) = -Matrix.single m j d := by rw [← Matrix.single_neg]
  rw [s1, s2]
  have e5 := e1' c d
  have e6 := e4 d c
  have e7 := e2 c c
  have e8 := e3 d d
  have key : ∀ (X Y : Matrix (Fin 6) (Fin 6) k), X * X = 0 → Y * Y = 0 → Y * X = 0 →
      (1 + X) * (1 + Y) * (1 + -X) * (1 + -Y) = 1 + X * Y := by
    intro X Y hX hY hYX
    have h1 : X * Y * X = 0 := by rw [mul_assoc, hYX, mul_zero]
    have h2 : X * Y * Y = 0 := by rw [mul_assoc, hY, mul_zero]
    have h3 : X * X * Y = 0 := by rw [hX, zero_mul]
    have h4 : X * Y * X * Y = 0 := by rw [h1, zero_mul]
    have h5 : Y * X * Y = 0 := by rw [hYX, zero_mul]
    have a1 : X * (Y * X) = 0 := by rw [hYX, mul_zero]
    have a2 : X * (Y * Y) = 0 := by rw [hY, mul_zero]
    have a3 : X * (X * Y) = 0 := by rw [← mul_assoc, hX, zero_mul]
    have a4 : Y * (X * Y) = 0 := by rw [← mul_assoc, hYX, zero_mul]
    have a5 : X * (Y * (X * Y)) = 0 := by rw [a4, mul_zero]
    noncomm_ring
    simp [hX, hY, hYX, a1, a2, a3, a4, a5]
  rw [key _ _ e7 e8 e6, e5]

/-- `φ₆` into the units of `End V₂₇` -/
@[expose] def phiU6 (k : Type*) [Field k] : SL(6, k) →* (Module.End k (Fin e6Data.d →₀ k))ˣ :=
  MonoidHom.toHomUnits (phi6 k)

theorem phiU6_val (g : SL(6, k)) :
    ((phiU6 k g : (Module.End k (Fin e6Data.d →₀ k))ˣ) : Module.End k (Fin e6Data.d →₀ k)) =
      phi6 k g := rfl

theorem phiU6_upper (i : Fin 5) (c : k) :
    phiU6 k (tv6 i.castSucc i.succ Fin.castSucc_lt_succ.ne c) =
      e6Data_valid.slHom k (su6Node i) (MinData.Valid.slUpper k c) :=
  Units.ext (phi6_upper i c)

theorem phiU6_lower (i : Fin 5) (c : k) :
    phiU6 k (tv6 i.succ i.castSucc Fin.castSucc_lt_succ.ne' c) =
      e6Data_valid.slHom k (su6Node i) (MinData.Valid.slLower k c) :=
  Units.ext (phi6_lower i c)

/-- a subgroup of `SL₆` containing the simple elementary matrices is everything -/
theorem eq_top_of_simple (H : Subgroup SL(6, k))
    (hs : ∀ (i : Fin 5) (c : k), tv6 i.castSucc i.succ Fin.castSucc_lt_succ.ne c ∈ H ∧
      tv6 i.succ i.castSucc Fin.castSucc_lt_succ.ne' c ∈ H) : H = ⊤ := by
  have hcomm : ∀ x y : SL(6, k), x ∈ H → y ∈ H → ⁅x, y⁆ ∈ H := by
    intro x y hx hy
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  have step1 : ∀ (a b : Fin 6) (hab : a ≠ b), (a.val + 1 = b.val ∨ b.val + 1 = a.val) → ∀ c : k,
      tv6 a b hab c ∈ H := by
    intro a b hab h c
    rcases h with h | h
    · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin 5, a = i.castSucc ∧ b = i.succ :=
        ⟨⟨a.val, by omega⟩, Fin.ext rfl, Fin.ext (by simp; omega)⟩
      exact (hs i c).1
    · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin 5, b = i.castSucc ∧ a = i.succ :=
        ⟨⟨b.val, by omega⟩, Fin.ext rfl, Fin.ext (by simp; omega)⟩
      exact (hs i c).2
  have main : ∀ n : ℕ, ∀ (a b : Fin 6) (hab : a ≠ b),
      (a.val + n + 1 = b.val ∨ b.val + n + 1 = a.val) → ∀ c : k, tv6 a b hab c ∈ H := by
    intro n
    induction n with
    | zero => intro a b hab h c; exact step1 a b hab (by simpa using h) c
    | succ n ih =>
      intro a b hab h c
      rcases h with h | h
      · have hm : a.val + 1 < 6 := by omega
        let m : Fin 6 := ⟨a.val + 1, hm⟩
        have h1 : a ≠ m := fun e => by have := congrArg Fin.val e; simp [m] at this
        have h2 : m ≠ b := fun e => by have := congrArg Fin.val e; simp [m] at this; omega
        have := comm_tv6 a m b h1 h2 hab c 1
        rw [mul_one] at this
        rw [← this]
        exact hcomm _ _ (step1 a m h1 (Or.inl rfl) c) (ih m b h2 (Or.inl (by simp [m]; omega)) 1)
      · have hm : 0 < a.val := by omega
        let m : Fin 6 := ⟨a.val - 1, by omega⟩
        have h1 : a ≠ m := fun e => by have := congrArg Fin.val e; simp [m] at this; omega
        have h2 : m ≠ b := fun e => by have := congrArg Fin.val e; simp [m] at this; omega
        have := comm_tv6 a m b h1 h2 hab c 1
        rw [mul_one] at this
        rw [← this]
        exact hcomm _ _ (step1 a m h1 (Or.inr (by simp [m]; omega)) c)
          (ih m b h2 (Or.inr (by simp [m]; omega)) 1)
  exact CFSG.ClassicalGroups.SpecialLinear.eq_top_of_forall_transvection_mem _ fun a b hab c => by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact main (b.val - a.val - 1) a b hab (Or.inl (by omega)) c
    · exact main (a.val - b.val - 1) a b hab (Or.inr (by omega)) c

theorem phiU6_mem (g : SL(6, k)) : phiU6 k g ∈ e6Data_valid.minGroup k := by
  have hall : (e6Data_valid.minGroup k).comap (phiU6 k) = ⊤ := by
    refine eq_top_of_simple _ fun i c => ⟨?_, ?_⟩
    · rw [Subgroup.mem_comap, phiU6_upper]; exact e6Data_valid.slHom_mem k _ _
    · rw [Subgroup.mem_comap, phiU6_lower]; exact e6Data_valid.slHom_mem k _ _
  exact Subgroup.mem_comap.1 (hall ▸ Subgroup.mem_top g)

/-- `φ₆ : SL₆(k) →* minGroup k`, the `A₅` on the `E₆` nodes `5, 4, 3, 2, 0` -/
@[expose] def su6phi (k : Type*) [Field k] : SL(6, k) →* e6Data_valid.minGroup k :=
  (phiU6 k).codRestrict _ phiU6_mem

theorem su6phi_val (g : SL(6, k)) :
    ((su6phi k g : e6Data_valid.minGroup k) : (Module.End k (Fin e6Data.d →₀ k))ˣ) = phiU6 k g :=
  rfl

theorem endo_su6phi (g : SL(6, k)) : e6Data_valid.endo k (su6phi k g) = phi6 k g := rfl

end CFSG.LeanEval.Ore.TwistedE6Core
