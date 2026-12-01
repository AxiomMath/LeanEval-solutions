module

public import LeanEval.Ore.Sporadic.MLoc.X25.Fifth
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.T5
public import LeanEval.Ore.Sporadic.MLoc.C5B.Nondeg

/-!
# X25, Step C: `𝔽₅`-linear algebra bridge for the certificate

List-matrices / list-vectors (entries `ℕ`, taken mod 5) are mapped to `Matrix (Fin 6) (Fin 6) (ZMod 5)`
and `Fin 6 → ZMod 5`; `mv`, `mmul`, `mpow`, `mvp`, `vshift`, `qA` become the corresponding matrix operations.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

namespace X25

open scoped Matrix

/-- `v + u (B - 1)` (entries mod 5) -/
@[expose] def vshift (B : List (List ℕ)) (v u : List ℕ) : List ℕ :=
  List.zipWith (fun a b => (a + b) % 5) v (List.zipWith (fun x y => (x + 4 * y) % 5) (mv B u) u)

/-- list vector as a vector over `𝔽₅` -/
@[expose] def zv (v : List ℕ) : Fin 6 → ZMod 5 := fun k => ((vec v k : ℕ) : ZMod 5)

/-- list matrix as a matrix over `𝔽₅` -/
@[expose] def Mz (A : List (List ℕ)) : Matrix (Fin 6) (Fin 6) (ZMod 5) := fun i k => ((Amat A i k : ℕ) : ZMod 5)

theorem zv_mv (A : List (List ℕ)) (v : List ℕ) : zv (mv A v) = Matrix.vecMul (zv v) (Mz A) := by
  funext k
  simp only [zv, vec_mv, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul, Matrix.vecMul, dotProduct, Mz]

theorem Mz_mmul (X Y : List (List ℕ)) : Mz (mmul X Y) = Mz X * Mz Y := by
  ext i k
  simp only [Mz, Amat_mmul, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul, Matrix.mul_apply]

theorem Mz_idM : Mz idM = 1 := by
  ext i k
  simp only [Mz, Amat_idM, Matrix.one_apply]
  split_ifs <;> simp

theorem Mz_mpow (A : List (List ℕ)) (n : ℕ) : Mz (mpow A n) = Mz A ^ n := by
  induction n with
  | zero => simp [mpow, Mz_idM]
  | succ n ih => rw [mpow, Mz_mmul, ih, pow_succ']

theorem zv_mvp (A : List (List ℕ)) (n : ℕ) (v : List ℕ) :
    zv (mvp A n v) = Matrix.vecMul (zv v) (Mz A ^ n) := by
  induction n with
  | zero => simp [mvp]
  | succ n ih => rw [mvp, zv_mv, ih, Matrix.vecMul_vecMul, pow_succ]

theorem norm_ext {a b : List ℕ} (ha : Norm a) (hb : Norm b) (h : zv a = zv b) : a = b := by
  obtain ⟨hal, hax⟩ := ha
  obtain ⟨hbl, hbx⟩ := hb
  apply List.ext_getElem (by rw [hal, hbl])
  intro k hk _
  have hk6 : k < 6 := by omega
  have hk' : k < b.length := by omega
  have := congrFun h ⟨k, hk6⟩
  simp only [zv, vec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hk', Option.getD_some] at this
  have h1 := hax _ (List.getElem_mem hk)
  have h2 := hbx _ (List.getElem_mem hk')
  have := (ZMod.natCast_eq_natCast_iff' _ _ 5).1 this
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this

theorem norm_vshift {B : List (List ℕ)} {v u : List ℕ} (hv : Norm v) (hu : Norm u) :
    Norm (vshift B v u) := by
  obtain ⟨hvl, -⟩ := hv
  obtain ⟨hul, -⟩ := hu
  refine ⟨by simp [vshift, hvl, hul, mv], ?_⟩
  intro x hx
  simp only [vshift, List.mem_iff_getElem, List.getElem_zipWith] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact Nat.mod_lt _ (by norm_num)

theorem zv_vshift (B : List (List ℕ)) {v u : List ℕ} (hv : Norm v) (hu : Norm u) :
    zv (vshift B v u) = zv v + (Matrix.vecMul (zv u) (Mz B) - zv u) := by
  obtain ⟨hvl, -⟩ := hv
  obtain ⟨hul, -⟩ := hu
  funext k
  have hk := k.2
  have h1 : (k : ℕ) < v.length := by omega
  have h2 : (k : ℕ) < u.length := by omega
  have h3 : (k : ℕ) < (mv B u).length := by simp [mv]
  have h4 := congrFun (zv_mv B u) k
  simp only [zv, vec, List.getD_eq_getElem?_getD, vshift, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.map_some, Option.getD_some,
    Option.bind_some, Pi.add_apply, Pi.sub_apply, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul] at h4 ⊢
  rw [h4]
  have : ((4 : ℕ) : ZMod 5) = -1 := by decide
  rw [this]; ring

/-- the commutator form over `𝔽₅` -/
@[expose] def Omz : Matrix (Fin 6) (Fin 6) (ZMod 5) := fun i j => ((Inst.omegaF i j : ℕ) : ZMod 5)

/-- the quadratic form matrix of `qA` -/
@[expose] def Qmat (M : Matrix (Fin 6) (Fin 6) (ZMod 5)) : Matrix (Fin 6) (Fin 6) (ZMod 5) :=
  (3 : ZMod 5) • ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
    if i < j then M ^ i * Omz * (M ^ j)ᵀ else 0

/-- quadratic form with matrix `Q` -/
@[expose] def qf (Q : Matrix (Fin 6) (Fin 6) (ZMod 5)) (x : Fin 6 → ZMod 5) : ZMod 5 :=
  Matrix.vecMul x Q ⬝ᵥ x

theorem qf_eq (Q : Matrix (Fin 6) (Fin 6) (ZMod 5)) (x : Fin 6 → ZMod 5) :
    qf Q x = ∑ a, ∑ b, x a * x b * Q a b := by
  simp only [qf, Matrix.vecMul, dotProduct, Fin.sum_univ_six]
  ring

theorem bil_aux (x : Fin 6 → ZMod 5) (P B Ω : Matrix (Fin 6) (Fin 6) (ZMod 5)) :
    ∑ k, ∑ l, Matrix.vecMul x P k * Matrix.vecMul x B l * Ω k l =
      ∑ a, ∑ b, x a * x b * (P * Ω * Bᵀ) a b := by
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six]
  ring

theorem form_cast {A : List (List ℕ)} {v : List ℕ} (i j : ℕ) :
    ((form Inst.omegaF (mvp A i v) (mvp A j v) : ℕ) : ZMod 5) =
      ∑ a, ∑ b, zv v a * zv v b * (Mz A ^ i * Omz * (Mz A ^ j)ᵀ) a b := by
  rw [← bil_aux, ← zv_mvp, ← zv_mvp]
  simp [form, zv, vec, Omz]

theorem qf_smul (c : ZMod 5) (Q : Matrix (Fin 6) (Fin 6) (ZMod 5)) (x : Fin 6 → ZMod 5) :
    qf (c • Q) x = c * qf Q x := by
  simp only [qf_eq, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem qf_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 6) (Fin 6) (ZMod 5)) (x : Fin 6 → ZMod 5) :
    qf (∑ i ∈ s, f i) x = ∑ i ∈ s, qf (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qf_eq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [qf_eq, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem qf_zero (x : Fin 6 → ZMod 5) : qf 0 x = 0 := by simp [qf_eq]

theorem qA_cast (A : List (List ℕ)) (v : List ℕ) :
    ((qA Inst.omegaF A v : ℕ) : ZMod 5) = qf (Qmat (Mz A)) (zv v) := by
  have key : ∀ i j : ℕ, ((if i < j then form Inst.omegaF (mvp A i v) (mvp A j v) else 0 : ℕ) : ZMod 5) =
      qf (if i < j then Mz A ^ i * Omz * (Mz A ^ j)ᵀ else 0) (zv v) := by
    intro i j
    split_ifs
    · rw [form_cast, qf_eq]
    · rw [qf_zero]; simp
  simp only [Qmat, qf_smul, qf_sum, ← key]
  simp only [qA, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sum]
  norm_num

end X25

end CFSG.LeanEval.Ore.M.C5B
