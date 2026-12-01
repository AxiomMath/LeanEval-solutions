module

public import LeanEval.Ore.Lie.POmegaPlus.Piv.Stage1

/-!
# Coordinates `mk a b v = a e₀ + b f₀ + v` (with `v` in the sub-model)
-/

public section

namespace CFSG.LeanEval.Ore.Piv

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `mk a b v = a e₀ + b f₀ + extV v`. -/
@[expose] def mk (n : ℕ) (a b : K) (v : Fin n ⊕ Fin n → K) : Fin (n + 1) ⊕ Fin (n + 1) → K :=
  a • e0 n + b • f0 n + extV n v

theorem mk_inl0 (a b : K) (v : Fin n ⊕ Fin n → K) : mk n a b v (.inl 0) = a := by
  simp [mk, e0, f0, extV_e0, Pi.single_apply]

theorem mk_inr0 (a b : K) (v : Fin n ⊕ Fin n → K) : mk n a b v (.inr 0) = b := by
  simp [mk, e0, f0, extV_f0, Pi.single_apply]

theorem mk_eps (a b : K) (v : Fin n ⊕ Fin n → K) (i : Fin n ⊕ Fin n) : mk n a b v (epsP n i) = v i := by
  have h1 : (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (epsP n i) = 0 := by
    simp [e0, Pi.single_apply, epsP_ne_e0 n i]
  have h2 : (f0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (epsP n i) = 0 := by
    simp [f0, Pi.single_apply, epsP_ne_f0 n i]
  simp [mk, h1, h2, extV_eps]

theorem mk_ext (u : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    u = mk n (u (.inl 0)) (u (.inr 0)) (fun i => u (epsP n i)) := by
  funext a
  obtain ⟨s, rfl⟩ := (splitP n).symm.surjective a
  rcases s with b | c
  · have : (splitP n).symm (Sum.inl b) = epsP n b := rfl
    rw [this, mk_eps]
  · cases c
    · have : (splitP n).symm (Sum.inr false) = Sum.inl 0 := rfl
      rw [this, mk_inl0]
    · have : (splitP n).symm (Sum.inr true) = Sum.inr 0 := rfl
      rw [this, mk_inr0]

theorem mk_add (a b a' b' : K) (v v' : Fin n ⊕ Fin n → K) :
    mk n a b v + mk n a' b' v' = mk n (a + a') (b + b') (v + v') := by
  funext x
  rw [mk_ext (mk n a b v + mk n a' b' v'), mk_ext (mk n (a + a') (b + b') (v + v'))]
  simp [mk_inl0, mk_inr0, mk_eps]

theorem mk_smul (c a b : K) (v : Fin n ⊕ Fin n → K) :
    c • mk n a b v = mk n (c * a) (c * b) (c • v) := by
  funext x
  rw [mk_ext (c • mk n a b v), mk_ext (mk n (c * a) (c * b) (c • v))]
  simp [mk_inl0, mk_inr0, mk_eps]

theorem mk_neg (a b : K) (v : Fin n ⊕ Fin n → K) : - mk n a b v = mk n (-a) (-b) (-v) := by
  have := mk_smul (-1 : K) a b v
  simpa using this

theorem mk_sub (a b a' b' : K) (v v' : Fin n ⊕ Fin n → K) :
    mk n a b v - mk n a' b' v' = mk n (a - a') (b - b') (v - v') := by
  rw [sub_eq_add_neg, mk_neg, mk_add]; simp [sub_eq_add_neg]

theorem mk_zero : mk n (0 : K) 0 (0 : Fin n ⊕ Fin n → K) = 0 := by
  funext x
  simp only [mk, extV, Pi.add_apply, Pi.smul_apply, zero_smul, zero_add, Pi.zero_apply]
  rcases splitP n x with b | c <;> rfl

theorem mk_e0 : (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) = mk n 1 0 0 := by
  funext x; rw [mk_ext (mk n (1:K) 0 0), mk_ext (e0 n)]
  simp [mk_inl0, mk_inr0, mk_eps, e0, Pi.single_apply, epsP_ne_e0]

theorem mk_f0 : (f0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) = mk n 0 1 0 := by
  funext x; rw [mk_ext (mk n (0:K) 1 0), mk_ext (f0 n)]
  simp [mk_inl0, mk_inr0, mk_eps, f0, Pi.single_apply, epsP_ne_f0]

theorem mk_extV (v : Fin n ⊕ Fin n → K) : extV n v = mk n 0 0 v := by
  funext x; rw [mk_ext (extV n v), mk_ext (mk n (0:K) 0 v)]
  simp [mk_inl0, mk_inr0, mk_eps, extV_e0, extV_f0, extV_eps]

/-- Splitting of the polar form. -/
theorem Bp_split (u v : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    Bp u v = u (.inl 0) * v (.inr 0) + u (.inr 0) * v (.inl 0) + Bp (fun i => u (epsP n i)) (fun i => v (epsP n i)) := by
  simp only [Bp]
  rw [Fin.sum_univ_succ]
  simp [epsP_inl, epsP_inr]

theorem Bp_mk (a b a' b' : K) (v v' : Fin n ⊕ Fin n → K) :
    Bp (mk n a b v) (mk n a' b' v') = a * b' + b * a' + Bp v v' := by
  rw [Bp_split (n := n)]
  simp only [mk_inl0, mk_inr0, mk_eps]

theorem quad_mk (a b : K) (v : Fin n ⊕ Fin n → K) :
    StatedQuadPlus (n + 1) K (mk n a b v) = a * b + StatedQuadPlus n K v := by
  rw [quadP_split]
  simp only [mk_inl0, mk_inr0, mk_eps]

end CFSG.LeanEval.Ore.Piv
