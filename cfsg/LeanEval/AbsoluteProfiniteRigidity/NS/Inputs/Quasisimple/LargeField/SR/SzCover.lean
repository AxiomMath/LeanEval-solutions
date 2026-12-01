module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.SzBasic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur

/-!
# Node `lf-SR-sz-cover`: the Suzuki unipotent radical `U` is `StdCover`ed

Two layers: `U/Z` (`α`-coordinate, `sur_a` with exponent `1`) and `Z = {S(0,v)}` (exponent `θ+1`,
re-parametrised through the bijection `x ↦ x^{θ+1}` of `Kˣ`, `gcd(θ+1, q-1) = 1`).
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.Blueprint CFSG.LieType.Ree NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.A NikolovSegal.Quasisimple.LargeField.E
  CFSG.SignalizerFunctorTheorem.NearModels.Suzuki

variable {a : ℕ} {K : Type} [Field K] [Finite K]

theorem sr_coprime_theta_succ (a : ℕ) : Nat.Coprime (2 ^ (a + 1) + 1) (2 ^ (2 * a + 1) - 1) := by
  have h2 : 2 ≤ 2 ^ (a + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : 1 ≤ 2 ^ (2 * a + 1) := Nat.one_le_two_pow
  have hsq : 2 ^ (a + 1) * 2 ^ (a + 1) = 2 * 2 ^ (2 * a + 1) := by
    rw [← pow_add, show a + 1 + (a + 1) = 1 + (2 * a + 1) by ring, pow_add]; norm_num
  refine Nat.coprime_of_mul_modEq_one (2 ^ (a + 1) - 1) ?_
  have : (2 ^ (a + 1) + 1) * (2 ^ (a + 1) - 1) = 2 * (2 ^ (2 * a + 1) - 1) + 1 := by
    have h1' : 1 ≤ 2 ^ (a + 1) := by omega
    zify [h2, hq, h1']
    have := congrArg (fun n : ℕ => (n : ℤ)) hsq
    push_cast at this
    nlinarith
  rw [this]
  show (2 * (2 ^ (2 * a + 1) - 1) + 1) % (2 ^ (2 * a + 1) - 1) = 1 % (2 ^ (2 * a + 1) - 1)
  rw [mul_comm]
  exact Nat.mul_add_mod _ 2 1

theorem sr_exists_pow (hK : Nat.card K = 2 ^ (2 * a + 1)) (lam : Kˣ) :
    ∃ n : Kˣ, n ^ (2 ^ (a + 1) + 1) = lam := by
  have hinj : Function.Injective fun x : Kˣ => x ^ (2 ^ (a + 1) + 1) := by
    intro x y h
    simp only at h
    have h1 : (x / y) ^ (2 ^ (a + 1) + 1) = 1 := by rw [div_pow, h, div_self']
    have h2 : (x / y) ^ (2 ^ (2 * a + 1) - 1) = 1 := by
      have := pow_card_eq_one' (G := Kˣ) (x := x / y)
      rwa [Nat.card_units, hK] at this
    have h3 := pow_gcd_eq_one.2 ⟨h1, h2⟩
    rw [(sr_coprime_theta_succ a), pow_one] at h3
    exact div_eq_one.1 h3
  exact (Finite.injective_iff_surjective.1 hinj) lam

theorem sr_prod_zero (hK : Nat.card K = 2 ^ (2 * a + 1)) : ∀ {n : ℕ} (f : Fin n → K),
    prodFin (fun i => suzukiSElt a K 0 (f i)) = suzukiSElt a K 0 (∑ i, f i)
  | 0, f => by simp [prodFin, suzukiSElt_zero_zero hK]
  | n + 1, f => by
    have ih := sr_prod_zero hK (fun i : Fin n => f i.succ)
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ] at ih ⊢
    rw [ih, suzukiSElt_mul hK]
    simp

theorem sr_sz_cover (hK : Nat.card K = 2 ^ (2 * a + 1)) (hKc : 1 * (1 + 1) < Nat.card K) :
    StdCover (Set.range fun p : K × K => suzukiSElt a K p.1 p.2)
      (Set.range (szFieldAut a K)) (3 + 3) := by
  intro γ hγ
  have h2 := sr_two hK
  choose σ hσ using hγ
  obtain ⟨lam1, hne1, hs1⟩ := sur_a (M := 3) (c := 1) (by omega) hKc
    (fun l => σ (Fin.castAdd 3 l)) (fun _ => 1) (fun _ => one_ne_zero) (fun _ => 1)
    (fun _ => ⟨one_pos, le_rfl⟩)
  obtain ⟨lam2, hne2, hs2⟩ := sur_a (M := 3) (c := 1) (by omega) hKc
    (fun l => σ (Fin.natAdd 3 l)) (fun _ => 1) (fun _ => one_ne_zero) (fun _ => 1)
    (fun _ => ⟨one_pos, le_rfl⟩)
  choose n hn using fun l => sr_exists_pow hK (Units.mk0 (lam2 l) (hne2 l))
  let m1 : Fin 3 → Kˣ := fun l => (Units.mk0 (lam1 l) (hne1 l))⁻¹
  let m2 : Fin 3 → Kˣ := fun l => (n l)⁻¹
  refine ⟨Fin.append (fun l => suzukiDElt a K (m1 l)) (fun l => suzukiDElt a K (m2 l)), ?_⟩
  rintro _ ⟨⟨u, v⟩, rfl⟩
  -- layer 1
  obtain ⟨t, ht⟩ := hs1 u
  choose w1 hw1 using fun l => sr_comm_layer1 hK (σ (Fin.castAdd 3 l)) (m1 l) (t l)
  obtain ⟨w, hw⟩ := sr_prod_alpha hK (fun l : Fin 3 => t l + ((m1 l)⁻¹ : Kˣ) * σ (Fin.castAdd 3 l) (t l))
    w1
  have hα : ∑ l : Fin 3, (t l + (((m1 l)⁻¹ : Kˣ) : K) * σ (Fin.castAdd 3 l) (t l)) = u := by
    rw [ht]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [m1, inv_inv, Units.val_mk0]
    linear_combination (t l) * h2
  -- layer 2
  obtain ⟨s, hs⟩ := hs2 (w + v)
  have hP2 : prodFin (fun l : Fin 3 => twComm (MulAut.conj (suzukiDElt a K (m2 l)) *
      szFieldAut a K (σ (Fin.natAdd 3 l))) (suzukiSElt a K 0 (s l))) =
      suzukiSElt a K 0 (w + v) := by
    simp only [sr_comm_layer2 hK]
    rw [sr_prod_zero hK]
    congr 1
    rw [hs]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : (((m2 l)⁻¹ : Kˣ) : K) ^ (2 ^ (a + 1) + 1) = lam2 l := by
      simp only [m2, inv_inv]
      have := congrArg Units.val (hn l)
      simpa [Units.val_pow_eq_pow_val] using this
    rw [this]
    linear_combination (s l) * h2
  refine ⟨Fin.append (fun l => suzukiSElt a K (t l) 0) (fun l => suzukiSElt a K 0 (s l)),
    fun _ => Set.mem_univ _, ?_⟩
  have hf : (fun i : Fin (3 + 3) => twComm (MulAut.conj (Fin.append (fun l => suzukiDElt a K (m1 l))
      (fun l => suzukiDElt a K (m2 l)) i) * γ i)
      (Fin.append (fun l => suzukiSElt a K (t l) 0) (fun l => suzukiSElt a K 0 (s l)) i)) =
      Fin.append (fun l : Fin 3 => twComm (MulAut.conj (suzukiDElt a K (m1 l)) *
          szFieldAut a K (σ (Fin.castAdd 3 l))) (suzukiSElt a K (t l) 0))
        (fun l : Fin 3 => twComm (MulAut.conj (suzukiDElt a K (m2 l)) *
          szFieldAut a K (σ (Fin.natAdd 3 l))) (suzukiSElt a K 0 (s l))) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left, Fin.append_left, ← hσ]
    · rw [Fin.append_right, Fin.append_right, Fin.append_right, ← hσ]
  rw [hf, prodFin_append, hP2]
  have e1 : prodFin (fun l : Fin 3 => twComm (MulAut.conj (suzukiDElt a K (m1 l)) *
      szFieldAut a K (σ (Fin.castAdd 3 l))) (suzukiSElt a K (t l) 0)) =
      suzukiSElt a K u w := by
    simp only [hw1]
    rw [hw, hα]
  rw [e1, suzukiSElt_mul hK]
  refine congrArg₂ _ ?_ ?_
  · simp
  · simp only [mul_zero, add_zero]
    linear_combination (-w) * h2
  
end NikolovSegal.Quasisimple.LargeField.SR
