module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Core5

/-!
# X25, Step S: the symmetric section of `Q/Z`

Abstract setting: a group `G`, `D : HeisData G` (`Q = ⟨q i, z⟩`, `Q/Z = 𝔽₅⁶`), and an involution `w`
centralising `z` and acting on `Q/Z` by `-1` (`Act D w negM`).  Every coset `Pp q v · ⟨z⟩` contains a unique
`w`-symmetric element (`w x w⁻¹ = x⁻¹`); `sec D w v` is this element.  Then

* `sec u * sec v = sec (u+v) * z ^ (½ ω(u,v))`,
* an element `x` commuting with `w` and acting on `Q/Z` by `A` conjugates `sec v` to `sec (v A)`.

(Row-vector convention of `Act`: `g q_i g⁻¹ ≡ Pp (row i of A)`, so `v ↦ mv A v`.)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

namespace X25

variable {G : Type*} [Group G]

/-- `x` is inverted by `w` -/
@[expose] def IsSym (w x : G) : Prop := w * x * w⁻¹ = x⁻¹

/-- the hypotheses of Step S -/
structure SymHyp (D : HeisData G) (w : G) : Prop where
  sq : w * w = 1
  comm_z : w * D.z = D.z * w
  neg : Act D w negM

/-- the bilinear form `ω(u,v) = Σ uᵢ vⱼ ωᵢⱼ` on list-vectors (a natural number; only its value mod 5 matters) -/
@[expose] def form (ω : Fin 6 → Fin 6 → ℕ) (u v : List ℕ) : ℕ :=
  ∑ i : Fin 6, ∑ j : Fin 6, u.getD i 0 * v.getD j 0 * ω i j

/-- sum of list vectors -/
@[expose] def vadd (u v : List ℕ) : List ℕ := List.zipWith (· + ·) u v

/-- the symmetric section: the `w`-symmetric element of the coset `Pp q v · ⟨z⟩` (junk if none exists) -/
@[expose] noncomputable def sec (D : HeisData G) (w : G) (v : List ℕ) : G := by
  classical
  exact Pp D.q (vec v) * D.z ^ (if h : ∃ k : ℕ, k < 5 ∧ IsSym w (Pp D.q (vec v) * D.z ^ k)
    then Nat.find h else 0)

section Aux

variable (D : HeisData G)

theorem zpow_eq_one_iff (n : ℕ) : D.z ^ n = 1 ↔ n % 5 = 0 := by
  rw [← orderOf_dvd_iff_pow_eq_one, D.orderOf_z]; omega

theorem zpow_eq_iff (a b : ℕ) : D.z ^ a = D.z ^ b ↔ a % 5 = b % 5 := by
  rw [pow_eq_pow_iff_modEq, D.orderOf_z]; rfl

/-- elements with the same image in `G/⟨z⟩` differ by a power of `z` -/
theorem exists_pow_of_piQ_eq {x y : G} (h : piQ D x = piQ D y) : ∃ n : ℕ, x = y * D.z ^ n := by
  have h2 : ((x : G) : G ⧸ Subgroup.zpowers D.z) = ((y : G) : G ⧸ Subgroup.zpowers D.z) := h
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq).1 h2)
  obtain ⟨n, hn⟩ := D.zpow_exists_nat (-k)
  refine ⟨n, ?_⟩
  rw [← hn, zpow_neg, hk]; group

theorem piQ_mul_zpow (y : G) (n : ℕ) : piQ D (y * D.z ^ n) = piQ D y := by
  rw [map_mul, map_pow, piQ_z D, one_pow, mul_one]

theorem piQ_P (v : List ℕ) : piQ D (Pp D.q (vec v)) = pt D v := piQ_Pp D _

theorem vec_map (f : ℕ → ℕ) (hf : f 0 = 0) (v : List ℕ) (k : Fin 6) :
    vec (v.map f) k = f (vec v k) := by
  unfold vec
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v[(k : ℕ)]? <;> simp [hf]

theorem vec_vadd (u v : List ℕ) (hu : 6 ≤ u.length) (hv : 6 ≤ v.length) :
    vec (vadd u v) = vec u + vec v := by
  funext k
  have hk : (k : ℕ) < 6 := k.2
  have h1 : (k : ℕ) < u.length := lt_of_lt_of_le hk hu
  have h2 : (k : ℕ) < v.length := lt_of_lt_of_le hk hv
  simp [vec, vadd, List.getD_eq_getElem?_getD, List.getElem?_zipWith, h1, h2]

theorem Pp_pq_pow5 (u : Fin 6 → ℕ) : Pp (pq D) u ^ 5 = 1 := by
  rw [← Pp_pow_pq, Pp_mod_pq]
  have : (fun k : Fin 6 => 5 * u k % 5) = fun _ => 0 := by funext k; omega
  rw [this, Pp_zero_pq]

theorem Pp_inv_pq (u : Fin 6 → ℕ) : (Pp (pq D) u)⁻¹ = Pp (pq D) (fun k => 4 * u k) := by
  rw [Pp_pow_pq]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_succ']; exact Pp_pq_pow5 D u

/-- every element of `Qb` is a point -/
theorem exists_pt_of_mem_Qb {y : Qt D} (hy : y ∈ Qb (pq D)) : ∃ v : List ℕ, Norm v ∧ y = pt D v := by
  have key : ∃ u : Fin 6 → ℕ, y = Pp (pq D) u := by
    induction hy using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨fun j => if j = i then 1 else 0, ?_⟩
      fin_cases i <;> simp [Pp, pq]
    | one => exact ⟨fun _ => 0, (Pp_zero_pq D).symm⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨u, rfl⟩ := ihx
      obtain ⟨u', rfl⟩ := ihy
      exact ⟨u + u', (Pp_add_pq D u u').symm⟩
    | inv x _ ihx =>
      obtain ⟨u, rfl⟩ := ihx
      exact ⟨_, Pp_inv_pq D u⟩
  obtain ⟨u, rfl⟩ := key
  refine ⟨List.ofFn (fun k : Fin 6 => u k % 5), ⟨by simp, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    omega
  · unfold pt
    rw [Pp_mod_pq D u]
    congr 1
    funext k
    simp [vec, List.getD_eq_getElem?_getD]
    fin_cases k <;> simp

/-- `A X = z^a X A`, `B X = z^b X B` ⟹ same for `A B` -/
theorem cl_mul {A B X : G} {a b : ℕ} (hA : A * X = D.z ^ a * (X * A))
    (hB : B * X = D.z ^ b * (X * B)) : A * B * X = D.z ^ (a + b) * (X * (A * B)) := by
  calc A * B * X = A * (B * X) := mul_assoc _ _ _
    _ = A * (D.z ^ b * (X * B)) := by rw [hB]
    _ = D.z ^ b * (A * (X * B)) := by rw [← mul_assoc, D.zpow_comm b A, mul_assoc]
    _ = D.z ^ b * ((A * X) * B) := by rw [mul_assoc A X B]
    _ = D.z ^ b * ((D.z ^ a * (X * A)) * B) := by rw [hA]
    _ = D.z ^ b * (D.z ^ a * ((X * A) * B)) := by rw [mul_assoc (D.z ^ a)]
    _ = D.z ^ (a + b) * (X * (A * B)) := by
        rw [← mul_assoc, ← pow_add, add_comm b a, mul_assoc X A B]

theorem lpow {g X : G} {a : ℕ} (hg : g * X = D.z ^ a * (X * g)) (n : ℕ) :
    g ^ n * X = D.z ^ (n * a) * (X * g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact cl_mul D ih hg

/-- commutation of two `Pp`'s -/
theorem comm_Pp (u v : Fin 6 → ℕ) :
    Pp D.q u * Pp D.q v = D.z ^ (∑ i, u i * D.phi v i) * (Pp D.q v * Pp D.q u) := by
  have h := fun i : Fin 6 => lpow D (D.sw_Pp i v) (u i)
  rw [Fin.sum_univ_six]
  exact cl_mul D (cl_mul D (cl_mul D (cl_mul D (cl_mul D (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)

theorem zmul_zmul (A B : G) (a b : ℕ) :
    (A * D.z ^ a) * (B * D.z ^ b) = (A * B) * D.z ^ (a + b) := by
  calc (A * D.z ^ a) * (B * D.z ^ b) = A * (D.z ^ a * (B * D.z ^ b)) := mul_assoc _ _ _
    _ = A * ((D.z ^ a * B) * D.z ^ b) := by rw [mul_assoc]
    _ = A * ((B * D.z ^ a) * D.z ^ b) := by rw [D.zpow_comm a B]
    _ = (A * B) * D.z ^ (a + b) := by rw [mul_assoc B, ← pow_add, ← mul_assoc]

theorem form_eq (u v : List ℕ) :
    form D.ω u v = ∑ i, vec u i * D.phi (vec v) i := by
  unfold form HeisData.phi vec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Aux

section Main

variable {D : HeisData G} {w : G}

theorem Qb_comm' (x y : Qt D) (hx : x ∈ Qb (pq D)) (hy : y ∈ Qb (pq D)) : x * y = y * x := by
  haveI : Fact (CommHyp (pq D)) := ⟨commHyp D⟩
  letI : CommGroup (Qb (pq D)) := qbCommGroup (pq D)
  exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : Qb (pq D)) ⟨y, hy⟩)

theorem pt_mem_Qb' (v : List ℕ) : pt D v ∈ Qb (pq D) := by
  unfold pt Pp
  have hp : ∀ j, pq D j ∈ Qb (pq D) := fun j => Subgroup.subset_closure ⟨j, rfl⟩
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (Subgroup.pow_mem _ (hp 0) _)
    (Subgroup.pow_mem _ (hp 1) _)) (Subgroup.pow_mem _ (hp 2) _))
    (Subgroup.pow_mem _ (hp 3) _)) (Subgroup.pow_mem _ (hp 4) _))
    (Subgroup.pow_mem _ (hp 5) _)

theorem Pp_negM' (i : Fin 6) : Pp (pq D) (Amat negM i) = (pq D i)⁻¹ := by
  have h5 := pq_pow5 D
  have hinv : ∀ j, pq D j ^ 4 = (pq D j)⁻¹ := fun j => by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]; exact h5 j
  fin_cases i <;> simp [Pp, Amat, negM, hinv]

theorem inv_on_Qb' (X : Qt D) (hX : ∀ i, X * pq D i * X⁻¹ = (pq D i)⁻¹) :
    ∀ y ∈ Qb (pq D), X * y * X⁻¹ = y⁻¹ := by
  intro y hy
  induction hy using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hX i
  | one => simp
  | mul x y hx hy ihx ihy =>
    have hxy := Qb_comm' (D := D) x y hx hy
    calc X * (x * y) * X⁻¹ = (X * x * X⁻¹) * (X * y * X⁻¹) := by group
      _ = x⁻¹ * y⁻¹ := by rw [ihx, ihy]
      _ = (x * y)⁻¹ := by
          rw [mul_inv_rev]; exact (Commute.inv_inv (show Commute x y from hxy)).eq
  | inv x hx ihx =>
    calc X * x⁻¹ * X⁻¹ = (X * x * X⁻¹)⁻¹ := by group
      _ = (x⁻¹)⁻¹ := by rw [ihx]

/-- `w` conjugates `P v` to `(P v)⁻¹ z^d` -/
theorem conj_P_exists (h : SymHyp D w) (v : List ℕ) :
    ∃ d : ℕ, w * Pp D.q (vec v) * w⁻¹ = (Pp D.q (vec v))⁻¹ * D.z ^ d := by
  have hX : ∀ i, piQ D w * pq D i * (piQ D w)⁻¹ = (pq D i)⁻¹ := by
    intro i; rw [← Pp_negM' i]; exact h.neg i
  have h1 := inv_on_Qb' (piQ D w) hX (pt D v) (pt_mem_Qb' v)
  have h2 : piQ D (w * Pp D.q (vec v) * w⁻¹) = piQ D ((Pp D.q (vec v))⁻¹) := by
    rw [map_mul, map_mul, map_inv, map_inv, piQ_P]
    exact h1
  obtain ⟨n, hn⟩ := exists_pow_of_piQ_eq D h2
  exact ⟨n, hn⟩

theorem w_zpow (h : SymHyp D w) (k : ℕ) : w * D.z ^ k * w⁻¹ = D.z ^ k := by
  have : w * D.z ^ k = D.z ^ k * w := (Commute.pow_right (show Commute w D.z from h.comm_z) k).eq
  rw [this]; group

theorem inv_zpow (k : ℕ) : (D.z ^ k)⁻¹ = D.z ^ (4 * k) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add, show k + 4 * k = 5 * k by ring, pow_mul, D.hz5, one_pow]

theorem isSym_iff (h : SymHyp D w) (v : List ℕ) {d : ℕ}
    (hd : w * Pp D.q (vec v) * w⁻¹ = (Pp D.q (vec v))⁻¹ * D.z ^ d) (k : ℕ) :
    IsSym w (Pp D.q (vec v) * D.z ^ k) ↔ (d + 2 * k) % 5 = 0 := by
  unfold IsSym
  have e1 : w * (Pp D.q (vec v) * D.z ^ k) * w⁻¹ =
      (w * Pp D.q (vec v) * w⁻¹) * (w * D.z ^ k * w⁻¹) := by group
  rw [e1, hd, w_zpow h, mul_inv_rev, inv_zpow, ← D.zpow_comm (4 * k), mul_assoc, ← pow_add,
    mul_right_inj, zpow_eq_iff]
  omega

/-- existence of a symmetric element in each coset of `Z` -/
theorem exists_sym_mul_zpow (h : SymHyp D w) (v : List ℕ) :
    ∃ k : ℕ, k < 5 ∧ IsSym w (Pp D.q (vec v) * D.z ^ k) := by
  obtain ⟨d, hd⟩ := conj_P_exists h v
  refine ⟨(2 * d) % 5, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [isSym_iff h v hd]
  omega

theorem sec_eq_Pp_mul_zpow (h : SymHyp D w) (v : List ℕ) :
    ∃ k : ℕ, sec D w v = Pp D.q (vec v) * D.z ^ k := by
  unfold sec
  exact ⟨_, rfl⟩

/-- `sec` is symmetric -/
theorem isSym_sec (h : SymHyp D w) (v : List ℕ) : IsSym w (sec D w v) := by
  classical
  have hex := exists_sym_mul_zpow h v
  unfold sec
  rw [dif_pos hex]
  exact (Nat.find_spec hex).2

/-- uniqueness of the symmetric element of a coset -/
theorem sec_unique (h : SymHyp D w) {v : List ℕ} {x : G} (hx : ∃ k : ℕ, x = Pp D.q (vec v) * D.z ^ k)
    (hs : IsSym w x) : x = sec D w v := by
  obtain ⟨d, hd⟩ := conj_P_exists h v
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨k', hk'⟩ := sec_eq_Pp_mul_zpow h v
  have h2 := isSym_sec h v
  rw [hk'] at h2 ⊢
  rw [isSym_iff h v hd] at hs h2
  have : D.z ^ k = D.z ^ k' := by rw [zpow_eq_iff]; omega
  rw [this]

theorem piQ_sec (h : SymHyp D w) (v : List ℕ) : piQ D (sec D w v) = Pp (pq D) (vec v) := by
  obtain ⟨k, hk⟩ := sec_eq_Pp_mul_zpow h v
  rw [hk, piQ_mul_zpow, piQ_Pp]

/-- a symmetric element with the right image in `G/Z` is the section -/
theorem sec_of_piQ (h : SymHyp D w) {v : List ℕ} {x : G} (hs : IsSym w x)
    (hx : piQ D x = Pp (pq D) (vec v)) : x = sec D w v := by
  have : piQ D x = piQ D (Pp D.q (vec v)) := by rw [hx, piQ_Pp]
  obtain ⟨n, hn⟩ := exists_pow_of_piQ_eq D this
  exact sec_unique h ⟨n, hn⟩ hs

/-- `sec` depends only on `v` mod 5 -/
theorem sec_mod (h : SymHyp D w) (v : List ℕ) : sec D w (v.map (· % 5)) = sec D w v := by
  refine (sec_of_piQ h (isSym_sec h _) ?_).symm
  rw [piQ_sec h]
  rw [Pp_mod_pq D (vec v)]
  congr 1
  funext k
  exact (vec_map (· % 5) (by simp) v k).symm

theorem isSym_inv {x : G} (h : SymHyp D w) (hx : IsSym w x) : IsSym w x⁻¹ := by
  unfold IsSym at *
  have : w * x⁻¹ * w⁻¹ = (w * x * w⁻¹)⁻¹ := by group
  rw [this, hx]

theorem sec_inv (h : SymHyp D w) (v : List ℕ) :
    (sec D w v)⁻¹ = sec D w (v.map (4 * ·)) := by
  refine sec_of_piQ h (isSym_inv h (isSym_sec h v)) ?_
  rw [map_inv, piQ_sec h, Pp_inv_pq]
  congr 1
  funext k
  exact (vec_map (4 * ·) (by simp) v k).symm

/-- **product formula**: `s u * s v = s (u + v) * z ^ (½ ω(u,v))`, `½ = 3 (mod 5)`
(for `u`, `v` of length at least `6`; otherwise `vadd` truncates) -/
theorem sec_mul (h : SymHyp D w) (u v : List ℕ) (hu : 6 ≤ u.length) (hv : 6 ≤ v.length) :
    sec D w u * sec D w v = sec D w (vadd u v) * D.z ^ ((3 * form D.ω u v) % 5) := by
  have hAs := isSym_sec h u
  have hBs := isSym_sec h v
  have hTs := isSym_sec h (vadd u v)
  have hpi : piQ D (sec D w u * sec D w v) = piQ D (sec D w (vadd u v)) := by
    rw [map_mul, piQ_sec h, piQ_sec h, piQ_sec h, vec_vadd u v hu hv, Pp_add_pq]
  obtain ⟨f, hf⟩ := exists_pow_of_piQ_eq D hpi
  obtain ⟨a, ha⟩ := sec_eq_Pp_mul_zpow h u
  obtain ⟨b, hb⟩ := sec_eq_Pp_mul_zpow h v
  have hφ : sec D w u * sec D w v = D.z ^ (form D.ω u v) * (sec D w v * sec D w u) := by
    have c := comm_Pp D (vec u) (vec v)
    rw [← form_eq] at c
    rw [ha, hb]
    calc Pp D.q (vec u) * D.z ^ a * (Pp D.q (vec v) * D.z ^ b)
        = (Pp D.q (vec u) * Pp D.q (vec v)) * D.z ^ (a + b) := zmul_zmul D _ _ _ _
      _ = D.z ^ (form D.ω u v) * (Pp D.q (vec v) * Pp D.q (vec u)) * D.z ^ (a + b) := by rw [c]
      _ = D.z ^ (form D.ω u v) * ((Pp D.q (vec v) * Pp D.q (vec u)) * D.z ^ (b + a)) := by
          rw [mul_assoc, add_comm b a]
      _ = _ := by rw [zmul_zmul D]
  set A := sec D w u with hA
  set B := sec D w v with hB
  set T := sec D w (vadd u v) with hT
  unfold IsSym at hAs hBs hTs
  have hw : A⁻¹ * B⁻¹ = T⁻¹ * D.z ^ f := by
    have e : w * (A * B) * w⁻¹ = (w * A * w⁻¹) * (w * B * w⁻¹) := by group
    rw [hf] at e
    have e2 : w * (T * D.z ^ f) * w⁻¹ = (w * T * w⁻¹) * (w * D.z ^ f * w⁻¹) := by group
    rw [e2, hTs, w_zpow h, hAs, hBs] at e
    exact e.symm
  have hBA : B * A * D.z ^ f = T := by
    have := congrArg (·⁻¹) hw
    simp only [mul_inv_rev, inv_inv] at this
    rw [this, inv_zpow]
    calc D.z ^ (4 * f) * T * D.z ^ f = D.z ^ (4 * f) * (T * D.z ^ f) := mul_assoc _ _ _
      _ = D.z ^ (4 * f) * (D.z ^ f * T) := by rw [D.zpow_comm f T]
      _ = D.z ^ (4 * f + f) * T := by rw [← mul_assoc, ← pow_add]
      _ = T := by
          rw [show 4 * f + f = 5 * f by ring, pow_mul, D.hz5, one_pow, one_mul]
  have h2 : A * B = B * A * D.z ^ (f + f) := by
    rw [hf, ← hBA, mul_assoc, ← pow_add]
  have h3 : B * A * D.z ^ (form D.ω u v) = B * A * D.z ^ (f + f) := by
    rw [← h2, hφ, D.zpow_comm]
  have h4 := (zpow_eq_iff D _ _).1 (mul_left_cancel h3)
  rw [hf]
  congr 1
  rw [zpow_eq_iff]
  omega

/-- an element commuting with `w` and acting by `A` maps `sec v` to `sec (v A)` -/
theorem conj_sec (h : SymHyp D w) {x : G} {A : List (List ℕ)} (hx : x * w = w * x)
    (hA : Act D x A) (v : List ℕ) : x * sec D w v * x⁻¹ = sec D w (mv A v) := by
  refine sec_of_piQ h ?_ ?_
  · have hs := isSym_sec h v
    unfold IsSym at *
    have e : w * (x * sec D w v * x⁻¹) * w⁻¹ = x * (w * sec D w v * w⁻¹) * x⁻¹ := by
      have : w * x = x * w := hx.symm
      calc w * (x * sec D w v * x⁻¹) * w⁻¹ = (w * x) * sec D w v * (x⁻¹ * w⁻¹) := by group
        _ = (x * w) * sec D w v * (w⁻¹ * x⁻¹) := by
            rw [this]
            have : x⁻¹ * w⁻¹ = w⁻¹ * x⁻¹ := by
              rw [← mul_inv_rev, ← mul_inv_rev, hx]
            rw [this]
        _ = _ := by group
    rw [e, hs]; group
  · have hr := rep_of_Act D hA v
    rw [map_mul, map_mul, map_inv, piQ_sec h]
    have := hr
    rw [smul_def] at this
    exact this

/-- every element of `Q` is `sec v * z^c` -/
theorem exists_sec_of_mem_Qfull (h : SymHyp D w) {x : G} (hx : x ∈ Qfull D) :
    ∃ (v : List ℕ) (c : ℕ), Norm v ∧ x = sec D w v * D.z ^ c := by
  obtain ⟨v, hv, e⟩ := exists_pt_of_mem_Qb (D := D) (y := piQ D x) hx
  have : piQ D x = piQ D (sec D w v) := by rw [piQ_sec h]; exact e
  obtain ⟨n, hn⟩ := exists_pow_of_piQ_eq D this
  exact ⟨v, n, hv, hn⟩

end Main

end X25

end CFSG.LeanEval.Ore.M.C5B
