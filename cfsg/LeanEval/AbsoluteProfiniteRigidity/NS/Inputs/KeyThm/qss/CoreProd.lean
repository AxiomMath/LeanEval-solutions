module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface

/-! # Product lemmas (node `kt-qss`) -/

public section

namespace NikolovSegal.KeyThm.QSS

universe u

variable {S : Type u} [Group S]

theorem prodFin_update (n : ℕ) (g : Fin n → S) (j : Fin n) :
    ∃ L R : S, ∀ c : S, prodFin (Function.update g j c) = L * c * R := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    simp only [prodFin, List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun j' => ?_) j
    · refine ⟨1, prodFin fun i : Fin n => g i.succ, fun c => ?_⟩
      simp [prodFin, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
    · obtain ⟨L, R, h⟩ := ih (fun i => g i.succ) j'
      refine ⟨g 0 * L, R, fun c => ?_⟩
      have h0 : Function.update g j'.succ c 0 = g 0 :=
        Function.update_of_ne (Fin.succ_ne_zero _).symm _ _
      have h1 : (fun i : Fin n => Function.update g j'.succ c i.succ) =
          Function.update (fun i => g i.succ) j' c := by
        funext i
        by_cases hi : i = j'
        · subst hi; simp
        · simp [Function.update_of_ne hi, Function.update_of_ne (fun h => hi (Fin.succ_injective _ h))]
      rw [h0, h1]
      have := h c
      simp only [prodFin] at this
      rw [this]; group

theorem prodFin_update_bijective (n : ℕ) (g : Fin n → S) (j : Fin n) :
    Function.Bijective (fun c : S => prodFin (Function.update g j c)) := by
  obtain ⟨L, R, h⟩ := prodFin_update n g j
  have : (fun c : S => prodFin (Function.update g j c)) = fun c => L * c * R := funext h
  rw [this]
  constructor
  · intro a b hab; simpa using hab
  · intro y; exact ⟨L⁻¹ * y * R⁻¹, by group⟩

theorem prodFin_conj (n : ℕ) (f : Fin n → S) (g : S) :
    g * prodFin f * g⁻¹ = prodFin (fun i => g * f i * g⁻¹) := by
  have := map_list_prod (MulAut.conj g).toMonoidHom (List.ofFn f)
  simpa [prodFin, List.map_ofFn, Function.comp_def] using this

/-- Conjugating the factors of a product by suitable partial products. -/
theorem prodFin_mul_eq (n : ℕ) (W : Fin n → S) :
    ∃ P : Fin n → S, ∀ t : Fin n → S, prodFin (fun i => t i * W i) =
      prodFin (fun i => P i * t i * (P i)⁻¹) * prodFin W := by
  induction n with
  | zero => exact ⟨fun _ => 1, by simp [prodFin]⟩
  | succ n ih =>
    obtain ⟨P', h'⟩ := ih (fun i => W i.succ)
    refine ⟨Fin.cons 1 (fun i => W 0 * P' i), fun t => ?_⟩
    have h := h' (fun i => t i.succ)
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ] at *
    have hc := prodFin_conj n (fun i => P' i * t i.succ * (P' i)⁻¹) (W 0)
    simp only [prodFin] at hc
    have e : (List.ofFn fun i : Fin n => W 0 * P' i * t i.succ * (W 0 * P' i)⁻¹) =
        List.ofFn fun i : Fin n => W 0 * (P' i * t i.succ * (P' i)⁻¹) * (W 0)⁻¹ := by
      congr 1; funext i; group
    rw [e, ← hc, h]; group

theorem conj_twistComm (P : S) (a b : MulAut S) (x y : S) :
    P * twistComm a b x y * P⁻¹ =
      twistComm (MulAut.conj P * a * (MulAut.conj P)⁻¹) (MulAut.conj P * b * (MulAut.conj P)⁻¹)
        (P * x * P⁻¹) (P * y * P⁻¹) := by
  simp only [twistComm, MulAut.mul_apply, MulAut.conj_apply, MulAut.inv_apply, MulAut.conj_symm_apply,
    map_mul, map_inv, mul_inv_rev, inv_inv]
  group

/-- Solving the root equation `g = ∏ᵢ (T_{aᵢ,bᵢ}(ξᵢ,ηᵢ) · Wᵢ)` from `TwistedCoverQS`. -/
theorem root_solve {D : ℕ}
    (hS : ∀ (α β : Fin D → MulAut S) (g : S), ∃ x y : Fin D → S,
      g = prodFin fun i => (x i)⁻¹ * (y i)⁻¹ * α i (x i) * β i (y i))
    (a b : Fin D → MulAut S) (W : Fin D → S) (g : S) :
    ∃ ξ η : Fin D → S, g = prodFin fun i => twistComm (a i) (b i) (ξ i) (η i) * W i := by
  obtain ⟨P, hP⟩ := prodFin_mul_eq D W
  obtain ⟨x, y, hxy⟩ := hS (fun i => MulAut.conj (P i) * a i * (MulAut.conj (P i))⁻¹)
    (fun i => MulAut.conj (P i) * b i * (MulAut.conj (P i))⁻¹) (g * (prodFin W)⁻¹)
  refine ⟨fun i => (P i)⁻¹ * x i * P i, fun i => (P i)⁻¹ * y i * P i, ?_⟩
  rw [hP]
  have : (fun i => P i * twistComm (a i) (b i) ((P i)⁻¹ * x i * P i) ((P i)⁻¹ * y i * P i) * (P i)⁻¹)
      = fun i => (x i)⁻¹ * (y i)⁻¹ * (MulAut.conj (P i) * a i * (MulAut.conj (P i))⁻¹) (x i) *
        (MulAut.conj (P i) * b i * (MulAut.conj (P i))⁻¹) (y i) := by
    funext i
    rw [conj_twistComm]
    simp only [twistComm, MulAut.mul_apply, MulAut.conj_apply, MulAut.inv_apply, MulAut.conj_symm_apply,
      map_mul, map_inv, mul_inv_rev, inv_inv]
    group
  rw [this, ← hxy]; group

end NikolovSegal.KeyThm.QSS
