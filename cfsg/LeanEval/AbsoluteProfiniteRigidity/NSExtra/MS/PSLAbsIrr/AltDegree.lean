module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.Rank

/-!
# Degree bound for alternating sections of linear groups (`alt_degree_le_lin`)

If a finite group `T ≤ SL_n(K)` (`K` finite) has `T / Z(T) ≅ A_m`, then `m ≤ 5 n + 4`.

Proof: take `k = ⌊m/5⌋` disjoint blocks of five points; `A_5` acting on each block is perfect and
centralises the other blocks, so lifts to `T` of an element of order `r ∈ {2, 3}` in the `i`-th
block commute pairwise (`commute_of_perfect`).  They generate, together with `Z(T)`, an abelian
group `A` with `A / Z ⊇ (ℤ/r)^k` and `A^r ≤ Z`; the rank bound `LieC.card_le_pow_of_exponent`
for `A[r]` gives `r^k ≤ r^n`.

## Blueprint

BLUEPRINT.md node **NS** (Nikolov–Segal), in the absolutely irreducible scheme of `BLUEPRINT-AbsIrr.md` (§6: the sorry-free replacement of the leaves of `PSL.exists_reps`)

## References

* Nikolov–Segal, *On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. 165 (2007), 171–238 (the `PSL_n(K)` absolutely irreducible case of the class-number / isomorphism-type bounds)
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open Equiv Equiv.Perm Subgroup
open scoped commutatorElement

section Commute

variable {G G' : Type*} [Group G] [Group G']

/-- Commutators are unchanged on multiplying the arguments by central elements. -/
theorem commutator_conj_central {c1 c2 : G} (a b : G) (h1 : c1 ∈ center G) (h2 : c2 ∈ center G) :
    (c1 * a) * (c2 * b) * (c1 * a)⁻¹ * (c2 * b)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have s1 : ∀ c ∈ center G, ∀ Y : G, c * Y * c⁻¹ = Y := fun c hc Y => by
    rw [← Subgroup.mem_center_iff.1 hc Y]; group
  have e2 : c2 * a = a * c2 := (Subgroup.mem_center_iff.1 h2 a).symm
  calc _ = c1 * (a * (c2 * b) * a⁻¹) * c1⁻¹ * (b⁻¹ * c2⁻¹) := by group
    _ = a * (c2 * b) * a⁻¹ * (b⁻¹ * c2⁻¹) := by rw [s1 c1 h1]
    _ = c2 * (a * b * a⁻¹ * b⁻¹) * c2⁻¹ := by
      rw [show a * (c2 * b) * a⁻¹ * (b⁻¹ * c2⁻¹) = (a * c2) * b * a⁻¹ * b⁻¹ * c2⁻¹ by group,
        ← e2]; group
    _ = _ := s1 c2 h2 _

/-- Lifts of commuting elements commute if one of them lies in a perfect subgroup centralised by the
image of the other (central kernel). -/
theorem commute_of_perfect (f : G →* G') (hf : Function.Surjective f) (hker : f.ker ≤ center G)
    (H : Subgroup G') (hH : ⁅H, H⁆ = H) (x y : G) (hy : f y ∈ H)
    (hx : ∀ h ∈ H, f x * h = h * f x) : Commute x y := by
  have hc : ∀ g : G, f g ∈ H → x * g * x⁻¹ * g⁻¹ ∈ center G := by
    intro g hg
    refine hker ?_
    rw [MonoidHom.mem_ker]
    simp only [map_mul, map_inv, hx _ hg]
    group
  have hcomm : ∀ a b : G, f a ∈ H → f b ∈ H → x * (a * b * a⁻¹ * b⁻¹) = (a * b * a⁻¹ * b⁻¹) * x := by
    intro a b ha hb
    have h1 := hc a ha
    have h2 := hc b hb
    have := commutator_conj_central (c1 := x * a * x⁻¹ * a⁻¹) (c2 := x * b * x⁻¹ * b⁻¹) a b h1 h2
    have e1 : (x * a * x⁻¹ * a⁻¹) * a = x * a * x⁻¹ := by group
    have e2 : (x * b * x⁻¹ * b⁻¹) * b = x * b * x⁻¹ := by group
    rw [e1, e2] at this
    calc x * (a * b * a⁻¹ * b⁻¹) = (x * a * x⁻¹) * (x * b * x⁻¹) * (x * a * x⁻¹)⁻¹ *
          (x * b * x⁻¹)⁻¹ * x := by group
      _ = _ := by rw [this]
  set Cx := Subgroup.centralizer ({x} : Set G) with hCx
  have hmem : ∀ g : G, g ∈ Cx ↔ x * g = g * x := fun g => by
    rw [hCx, Subgroup.mem_centralizer_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
  have hcom : ⁅H.comap f, H.comap f⁆ ≤ Cx := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    rw [hmem]
    exact hcomm a b ha hb
  have hy' : y ∈ Cx := by
    have : f y ∈ ⁅H, H⁆ := by rw [hH]; exact hy
    have hm : (⁅H.comap f, H.comap f⁆).map f = ⁅H, H⁆ := by
      rw [Subgroup.map_commutator, Subgroup.map_comap_eq_self_of_surjective hf]
    rw [← hm] at this
    obtain ⟨c, hc', hcy⟩ := this
    have : c⁻¹ * y ∈ f.ker := by simp [MonoidHom.mem_ker, hcy]
    have hz := Subgroup.mem_center_iff.1 (hker this) x
    have : y = c * (c⁻¹ * y) := by group
    rw [this]
    refine Cx.mul_mem (hcom hc') ?_
    rw [hmem]; exact hz
  exact ((hmem y).1 hy')

end Commute

section Rank

open Matrix

/-- **Counting bound.**  If `a₀, …, a_{k-1} ∈ T ≤ SL_n(K)` pairwise commute, `f(a_i)^r = 1` and the
image under `f` of the group they generate has at least `r^k` elements, then `k ≤ n`
(`r` a prime invertible in `K`). -/
theorem rank_bound_aux {K : Type*} [Field K] [Finite K] {n : ℕ}
    {T : Subgroup (SpecialLinearGroup (Fin n) K)} {Q : Type*} [Group Q] (f : T →* Q)
    {r : ℕ} (hr : r.Prime) (hrK : (r : K) ≠ 0) {k : ℕ} (a : Fin k → T)
    (hc : Pairwise fun i j => Commute (a i) (a j)) (hexp : ∀ i, f (a i) ^ r = 1)
    (hcard : r ^ k ≤ Nat.card ((closure (Set.range a)).map f)) : k ≤ n := by
  set A := closure (Set.range a) with hAdef
  haveI hA : IsMulCommutative A := Subgroup.isMulCommutative_closure (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hc (fun h => hij (by rw [h])))
  have hAcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (hA.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hfr : ∀ x ∈ A, f x ^ r = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hexp i
    | one => simp
    | mul x y hx hy ihx ihy =>
      rw [map_mul, Commute.mul_pow, ihx, ihy, one_mul]
      show f x * f y = f y * f x
      rw [← map_mul, ← map_mul, hAcomm x hx y hy]
    | inv x hx ihx => rw [map_inv, inv_pow, ihx, inv_one]
  let g : A →* Q := f.comp A.subtype
  let P : A →* A :=
    { toFun := fun x => x ^ r
      map_one' := one_pow r
      map_mul' := fun x y => Commute.mul_pow (show Commute x y from hA.is_comm.comm x y) r }
  haveI : Finite A := inferInstance
  have h1 : Nat.card g.ker * Nat.card g.range = Nat.card A := card_ker_mul_card_range g
  have h2 : Nat.card P.ker * Nat.card P.range = Nat.card A := card_ker_mul_card_range P
  have hrange : g.range = A.map f := by
    ext y; simp [g, MonoidHom.mem_range, Subgroup.mem_map]
  have h3 : Nat.card P.range ≤ Nat.card g.ker := by
    apply Subgroup.card_le_of_le
    rintro _ ⟨y, rfl⟩
    rw [MonoidHom.mem_ker]
    change f ((y ^ r : A) : T) = 1
    rw [Subgroup.coe_pow, map_pow]
    exact hfr y y.2
  have h4 : Nat.card P.ker ≤ r ^ n := by
    let ψ : A →* GL (Fin n) K :=
      (SpecialLinearGroup.toGL).comp (T.subtype.comp A.subtype)
    have hψ : Function.Injective ψ := by
      intro x y hxy
      exact Subtype.ext (Subtype.ext (SpecialLinearGroup.toGL_injective hxy))
    have hE : Nat.card (P.ker.map ψ) = Nat.card P.ker := Subgroup.card_map_of_injective hψ
    haveI : Finite (P.ker.map ψ) := inferInstance
    have := NikolovSegal.MS.LieC.card_le_pow_of_exponent hr hrK (P.ker.map ψ) inferInstance (by
      rintro _ ⟨x, hx, rfl⟩
      rw [← map_pow]
      have : x ^ r = 1 := hx
      rw [this, map_one])
    rwa [hE] at this
  have hpos : 0 < Nat.card g.ker := Nat.card_pos
  have h5 : Nat.card g.ker * r ^ k ≤ r ^ n * Nat.card g.ker := by
    calc Nat.card g.ker * r ^ k ≤ Nat.card g.ker * Nat.card g.range := by
          rw [hrange]; exact Nat.mul_le_mul_left _ hcard
      _ = Nat.card P.ker * Nat.card P.range := by rw [h1, h2]
      _ ≤ r ^ n * Nat.card g.ker := Nat.mul_le_mul h4 h3
  have h6 : r ^ k ≤ r ^ n := by
    rw [mul_comm (r ^ n)] at h5
    exact Nat.le_of_mul_le_mul_left h5 hpos
  exact (Nat.pow_le_pow_iff_right hr.one_lt).1 h6

end Rank

section Blocks

/-- The commutator subgroup of `A₅` is everything. -/
theorem commutator_alternatingGroup_five : commutator (alternatingGroup (Fin 5)) = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator (alternatingGroup (Fin 5))) with h | h
  · exfalso
    let c1 : alternatingGroup (Fin 5) := ⟨swap 0 1 * swap 1 2, by rw [mem_alternatingGroup]; decide⟩
    let c2 : alternatingGroup (Fin 5) := ⟨swap 0 1 * swap 1 3, by rw [mem_alternatingGroup]; decide⟩
    have hne : c1 * c2 ≠ c2 * c1 := by
      intro h'
      have := congrArg Subtype.val h'
      revert this
      decide
    apply hne
    have : ⁅c1, c2⁆ ∈ commutator (alternatingGroup (Fin 5)) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact this
  · exact h

/-- Embedding of `k` blocks of five points into `Fin m`. -/
def blockEmb (m k : ℕ) (h : 5 * k ≤ m) : Fin k × Fin 5 ↪ Fin m where
  toFun p := ⟨5 * p.1 + p.2, by have := p.1.2; have := p.2.2; omega⟩
  inj' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hh
    have := congrArg Fin.val hh
    simp only at this
    have hb := b.2; have hb' := b'.2
    have ha : (a : ℕ) = a' := by omega
    have hb2 : (b : ℕ) = b' := by omega
    rw [Prod.mk.injEq]
    exact ⟨Fin.ext ha, Fin.ext hb2⟩

/-- `Perm (Fin 5)^k → Perm (Fin k × Fin 5)`. -/
def pcr (k : ℕ) : (Fin k → Perm (Fin 5)) →* Perm (Fin k × Fin 5) where
  toFun := Equiv.prodCongrRight
  map_one' := rfl
  map_mul' _ _ := by ext ⟨a, b⟩ <;> rfl

/-- The block-product map `pcr k` is injective. -/
theorem pcr_injective (k : ℕ) : Function.Injective (pcr k) := by
  intro u v h
  funext i
  refine Equiv.ext fun t => ?_
  have h' : Equiv.prodCongrRight u = Equiv.prodCongrRight v := h
  have := congrArg (fun p : Perm (Fin k × Fin 5) => (p (i, t)).2) h'
  simpa [prodCongrRight_apply] using this

/-- `Perm (Fin 5)^k → Perm (Fin m)`: act blockwise. -/
noncomputable def Theta (m k : ℕ) (h : 5 * k ≤ m) : (Fin k → Perm (Fin 5)) →* Perm (Fin m) :=
  (viaEmbeddingHom (blockEmb m k h)).comp (pcr k)

/-- `Theta m k h`, the action of `S₅^k` on `k` disjoint blocks of five points of `Fin m`, is injective. -/
theorem Theta_injective (m k : ℕ) (h : 5 * k ≤ m) : Function.Injective (Theta m k h) :=
  (viaEmbeddingHom_injective _).comp (pcr_injective k)

/-- The sign of a blockwise permutation is the product of the signs of its components. -/
theorem sign_Theta (m k : ℕ) (h : 5 * k ≤ m) (v : Fin k → Perm (Fin 5)) :
    sign (Theta m k h v) = ∏ i, sign (v i) := by
  classical
  have : Theta m k h v = viaEmbedding (pcr k v) (blockEmb m k h) := rfl
  rw [this, viaEmbedding, sign_extendDomain]
  exact sign_prodCongrRight v


/-- Blockwise action of `(A₅)^k` on `Fin m`, as permutations. -/
noncomputable def ThetaP (m k : ℕ) (h : 5 * k ≤ m) :
    (Fin k → alternatingGroup (Fin 5)) →* Perm (Fin m) :=
  (Theta m k h).comp (Pi.monoidHom fun i => (alternatingGroup (Fin 5)).subtype.comp
    (Pi.evalMonoidHom (fun _ => alternatingGroup (Fin 5)) i))

/-- `ThetaP` is `Theta` restricted to tuples of even permutations. -/
theorem ThetaP_apply (m k : ℕ) (h : 5 * k ≤ m) (v : Fin k → alternatingGroup (Fin 5)) :
    ThetaP m k h v = Theta m k h (fun i => (v i : Perm (Fin 5))) := rfl

/-- Blockwise action, landing in the alternating group. -/
noncomputable def ThetaA (m k : ℕ) (h : 5 * k ≤ m) :
    (Fin k → alternatingGroup (Fin 5)) →* alternatingGroup (Fin m) :=
  (ThetaP m k h).codRestrict (alternatingGroup (Fin m)) (fun v => by
      rw [mem_alternatingGroup, ThetaP_apply, sign_Theta]
      exact Finset.prod_eq_one fun i _ => (mem_alternatingGroup.1 (v i).2))

/-- The underlying permutation of `ThetaA` is `Theta` applied to the underlying permutations. -/
theorem ThetaA_coe (m k : ℕ) (h : 5 * k ≤ m) (v : Fin k → alternatingGroup (Fin 5)) :
    (ThetaA m k h v : Perm (Fin m)) = Theta m k h (fun i => (v i : Perm (Fin 5))) := rfl

/-- `ThetaA m k h : A₅^k →* A_m` is injective. -/
theorem ThetaA_injective (m k : ℕ) (h : 5 * k ≤ m) : Function.Injective (ThetaA m k h) := by
  intro u v huv
  have h2 : Theta m k h (fun i => (u i : Perm (Fin 5))) = Theta m k h (fun i => (v i : Perm (Fin 5))) := by
    rw [← ThetaA_coe, ← ThetaA_coe, huv]
  have := Theta_injective m k h h2
  funext i
  exact Subtype.ext (congrFun this i)

end Blocks

section Main

open Matrix

/-- The key bound: `⌊m/5⌋ ≤ n`. -/
theorem div_five_le_aux {K : Type*} [Field K] [Finite K] {n : ℕ}
    (T : Subgroup (SpecialLinearGroup (Fin n) K)) {m : ℕ}
    (e : (T ⧸ Subgroup.center T) ≃* alternatingGroup (Fin m)) {r : ℕ} (hr : r.Prime)
    (hrK : (r : K) ≠ 0) (σ : alternatingGroup (Fin 5)) (hσ : orderOf σ = r) : m / 5 ≤ n := by
  classical
  set k := m / 5 with hk
  have h5 : 5 * k ≤ m := by omega
  let f : T →* alternatingGroup (Fin m) := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center T))
  have hfs : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hker : f.ker ≤ Subgroup.center T := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have : e (x : T ⧸ Subgroup.center T) = 1 := hx
    rw [MulEquiv.map_eq_one_iff] at this
    exact (QuotientGroup.eq_one_iff x).1 this
  haveI : Group.IsPerfect (alternatingGroup (Fin 5)) := ⟨commutator_alternatingGroup_five⟩
  let φ : Fin k → (alternatingGroup (Fin 5) →* alternatingGroup (Fin m)) := fun j =>
    (ThetaA m k h5).comp (MonoidHom.mulSingle (fun _ => alternatingGroup (Fin 5)) j)
  choose a ha using fun i => hfs (φ i σ)
  have hσr : σ ^ r = 1 := hσ ▸ pow_orderOf_eq_one σ
  refine rank_bound_aux f hr hrK a ?_ ?_ ?_
  · intro i j hij
    haveI : Group.IsPerfect (φ j).range := Group.IsPerfect.range (φ j)
    refine commute_of_perfect f hfs hker (φ j).range ?_ (a i) (a j) ?_ ?_
    · exact Subgroup.commutator_eq_self (H := (φ j).range)
    · rw [ha]; exact ⟨σ, rfl⟩
    · rintro _ ⟨u, rfl⟩
      rw [ha]
      simp only [φ, MonoidHom.comp_apply]
      rw [← map_mul, ← map_mul]
      congr 1
      exact (Pi.mulSingle_commute (f := fun _ => alternatingGroup (Fin 5)) hij σ u).eq
  · intro i
    rw [ha, ← map_pow, hσr, map_one]
  · set M := (Subgroup.closure (Set.range a)).map f with hM
    have hle : Subgroup.pi Set.univ (fun _ : Fin k => Subgroup.zpowers σ) ≤ M.comap (ThetaA m k h5) := by
      rw [Subgroup.pi_le_iff]
      intro i
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
      rw [Subgroup.mem_comap]
      have : φ i (σ ^ z) = f (a i ^ z) := by
        rw [map_zpow f, ha, map_zpow]
      show φ i (σ ^ z) ∈ M
      rw [this]
      exact Subgroup.mem_map.2 ⟨a i ^ z, zpow_mem (Subgroup.subset_closure (Set.mem_range_self i)) z, rfl⟩
    let F : (Fin k → Fin r) → M := fun v => ⟨ThetaA m k h5 (fun i => σ ^ (v i : ℕ)), by
      have : (fun i => σ ^ (v i : ℕ)) ∈ Subgroup.pi Set.univ (fun _ : Fin k => Subgroup.zpowers σ) := by
        rw [Subgroup.mem_pi]
        intro i _
        exact Subgroup.mem_zpowers_iff.2 ⟨(v i : ℕ), by simp⟩
      exact hle this⟩
    have hF : Function.Injective F := by
      intro v w hvw
      have := ThetaA_injective m k h5 (congrArg Subtype.val hvw)
      funext i
      have h1 := congrFun this i
      apply Fin.ext
      refine pow_injOn_Iio_orderOf ?_ ?_ h1
      · simp only [Set.mem_Iio, hσ]; exact (v i).2
      · simp only [Set.mem_Iio, hσ]; exact (w i).2
    have := Nat.card_le_card_of_injective F hF
    simpa [Nat.card_eq_fintype_card] using this

end Main

section Final

open Matrix

/-- **N4a (embedding bound).**  If a subgroup `T` of `SL_n(K)` (`K` finite) has `T / Z(T) ≅ A_m`,
then `m ≤ 5 n + 4`.  (No hypothesis on `m`, quasisimplicity or irreducibility is needed; this is the
linear version of the vendored sorried `ClassS.alt_degree_le`, with constant `5` instead of `3`.) -/
theorem alt_degree_le_lin {K : Type*} [Field K] [Finite K] {n : ℕ}
    (T : Subgroup (SpecialLinearGroup (Fin n) K)) (m : ℕ)
    (e : (T ⧸ Subgroup.center T) ≃* alternatingGroup (Fin m)) : m ≤ 5 * n + 4 := by
  by_cases h2 : (2 : K) = 0
  · have h3 : ((3 : ℕ) : K) ≠ 0 := by
      have : ((3 : ℕ) : K) = 2 + 1 := by norm_num
      rw [this, h2, zero_add]; exact one_ne_zero
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let σ : alternatingGroup (Fin 5) := ⟨swap 0 1 * swap 1 2, by rw [mem_alternatingGroup]; decide⟩
    have hσ : orderOf σ = 3 := by
      apply orderOf_eq_prime
      · apply Subtype.ext; decide
      · intro h; have := congrArg Subtype.val h; revert this; decide
    have := div_five_le_aux T e Nat.prime_three h3 σ hσ
    omega
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let σ : alternatingGroup (Fin 5) :=
      ⟨swap 0 1 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩
    have hσ : orderOf σ = 2 := by
      apply orderOf_eq_prime
      · apply Subtype.ext; decide
      · intro h; have := congrArg Subtype.val h; revert this; decide
    have := div_five_le_aux T e Nat.prime_two (by exact_mod_cast h2) σ hσ
    omega

end Final

end NikolovSegal.MS.APR
