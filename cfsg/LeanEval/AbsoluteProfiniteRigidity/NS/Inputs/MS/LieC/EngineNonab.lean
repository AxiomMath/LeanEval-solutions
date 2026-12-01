module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.EngineDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Cases

/-!
# Bounded-dimension engine (a): non-abelian minimal normal subgroups

See `Engine.lean` and `BLUEPRINT-MSLie.md`.
-/

@[expose] public section

namespace NikolovSegal.MS.LieC

open NikolovSegal.RelComm

universe u

variable {A : Type u} [Group A] [Finite A] {S' : Subgroup A}

open NikolovSegal.MS.ONS in
/-- Rank bound for a product of commuting non-trivial subgroups of `S'`, with `r ∣ |T i|`. -/
theorem card_le_of_simpleProdIn {M L : Subgroup A} {m : ℕ} {T : Fin m → Subgroup A}
    (h : SimpleProdIn M L m T) (hLS : L ≤ S') {r : ℕ} (hr : r.Prime)
    (hdvd : ∀ i, r ∣ Nat.card (T i)) {N : ℕ} {K : Type*} [Field K] (hrK : (r : K) ≠ 0)
    (ρ : S' →* GL (Fin N) K) (hρ : Function.Injective ρ) : m ≤ N := by
  classical
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fintype A := Fintype.ofFinite A
  have hcomm : Pairwise fun i j : Fin m => ∀ x y : A, x ∈ T i → y ∈ T j → Commute x y :=
    fun i j hij x y hx hy => h.comm i j hij x hx y hy
  let φ : (∀ i, T i) →* A := Subgroup.noncommPiCoprod hcomm
  have hrange : φ.range = L := by
    rw [Subgroup.noncommPiCoprod_range]; exact h.sup
  have hφinj : Function.Injective φ := by
    have hsurj : Function.Surjective φ.rangeRestrict := φ.rangeRestrict_surjective
    have hcard : Nat.card (φ.range) = Nat.card (∀ i, T i) := by
      rw [hrange, h.card, Nat.card_pi]
    have hb := hsurj.bijective_of_nat_card_le (by rw [hcard])
    intro a b hab
    exact hb.1 (Subtype.ext hab)
  have hmem : ∀ u, φ u ∈ S' := fun u => hLS (hrange ▸ ⟨u, rfl⟩)
  let ψ : (∀ i, T i) →* GL (Fin N) K := ρ.comp (φ.codRestrict S' hmem)
  have hψinj : Function.Injective ψ := by
    intro a b hab
    apply hφinj
    have := hρ hab
    exact congrArg Subtype.val this
  have hx : ∀ i, ∃ x : T i, orderOf x = r := fun i => by
    haveI : Finite (T i) := inferInstance
    exact exists_prime_orderOf_dvd_card' r (hdvd i)
  choose x hxo using hx
  let U : Subgroup (∀ i, T i) := Subgroup.pi Set.univ (fun i => Subgroup.zpowers (x i))
  let E : Subgroup (GL (Fin N) K) := U.map ψ
  haveI : Finite E := Finite.of_surjective (fun u : U => (⟨ψ u, u, u.2, rfl⟩ : E))
    (by rintro ⟨_, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩)
  have hUc : ∀ u ∈ U, ∀ v ∈ U, u * v = v * u := by
    intro u hu v hv
    funext i
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hu i (Set.mem_univ i))
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hv i (Set.mem_univ i))
    show u i * v i = v i * u i
    rw [← ha, ← hb, ← zpow_add, ← zpow_add, add_comm]
  haveI : IsMulCommutative E := ⟨⟨by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    apply Subtype.ext
    show ψ a * ψ b = ψ b * ψ a
    rw [← map_mul, ← map_mul, hUc a ha b hb]⟩⟩
  have hexp : ∀ y ∈ E, y ^ r = 1 := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← map_pow]
    have : a ^ r = 1 := by
      funext i
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha i (Set.mem_univ i))
      show (a i) ^ r = 1
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hxo i,
        pow_orderOf_eq_one, one_zpow]
    rw [this, map_one]
  have hle := NikolovSegal.MS.LieC.card_le_pow_of_exponent hr hrK E inferInstance hexp
  -- the injection `(Fin m → Fin r) → E`
  let f : (Fin m → Fin r) → E := fun v =>
    ⟨ψ (fun i => (x i) ^ (v i : ℕ)), ⟨_, fun i _ => Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _, rfl⟩⟩
  have hf : Function.Injective f := by
    intro v w hvw
    have h1 := hψinj (congrArg Subtype.val hvw)
    funext i
    have h2 := congrFun h1 i
    have h3 : (x i) ^ (v i : ℕ) = (x i) ^ (w i : ℕ) := h2
    have := pow_injOn_Iio_orderOf (x := x i) (by rw [hxo i]; exact (v i).2)
      (by rw [hxo i]; exact (w i).2) h3
    exact Fin.ext this
  have hcardf : r ^ m ≤ Nat.card E := by
    have := Nat.card_le_card_of_injective f hf
    simpa using this
  exact (Nat.pow_le_pow_iff_right hr.one_lt).mp (hcardf.trans hle)

open NikolovSegal.MS.ONS in
/-- The factors of a `SimpleProdIn` for a minimal normal `L` of `M` are conjugate under `M`. -/
theorem simpleProdIn_conj_transitive {M L : Subgroup A} {m : ℕ} {T : Fin m → Subgroup A}
    (hL : IsMinNormalIn L M) (h : SimpleProdIn M L m T) (i0 i : Fin m) :
    ∃ x ∈ M, (T i0).map (MulAut.conj x).toMonoidHom = T i := by
  classical
  let Sg : Set A := {g | ∃ x ∈ M, ∃ a ∈ T i0, g = x * a * x⁻¹}
  let K : Subgroup A := Subgroup.closure Sg
  have hinv : ∀ k ∈ K, ∀ g ∈ M, g * k * g⁻¹ ∈ K := by
    intro k hk g hg
    induction hk using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨x, hx, a, ha, rfl⟩ := hy
      apply Subgroup.subset_closure
      exact ⟨g * x, M.mul_mem hg hx, a, ha, by group⟩
    | one => simp
    | mul a b _ _ ha hb =>
      have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [this]; exact K.mul_mem ha hb
    | inv a _ ha =>
      have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [this]; exact K.inv_mem ha
  have hKL : K ≤ L := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, hx, a, ha, rfl⟩
    have haL : a ∈ L := h.le i0 ha
    have := hL.2.2.1.conj_mem ⟨a, hL.1 haL⟩ (by simpa [Subgroup.mem_subgroupOf] using haL)
      ⟨x, hx⟩
    simpa [Subgroup.mem_subgroupOf] using this
  have hK0 : K ≠ ⊥ := by
    intro hK
    have : T i0 = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      have : a ∈ K := Subgroup.subset_closure ⟨1, M.one_mem, a, ha, by simp⟩
      rwa [hK] at this
    exact h.nonab i0 (by rw [this]; infer_instance)
  have hKn : (K.subgroupOf M).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hinv _ hn g g.2
  have hKeq : K = L := hL.2.2.2 K hKL hK0 hKn
  by_contra hno
  push Not at hno
  have hcen : K ≤ Subgroup.centralizer (T i : Set A) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, hx, a, ha, rfl⟩ b hb
    obtain ⟨j, hj⟩ := h.conj x hx i0
    have hji : j ≠ i := by
      rintro rfl
      exact hno x hx hj
    have hmem : x * a * x⁻¹ ∈ T j := by
      rw [← hj]; exact ⟨a, ha, by simp⟩
    exact (h.comm j i hji _ hmem b hb).symm
  apply h.nonab i
  refine ⟨⟨fun a b => ?_⟩⟩
  have haK : (a : A) ∈ K := hKeq ▸ h.le i a.2
  have := hcen haK b b.2
  exact Subtype.ext this.symm

/-- A non-abelian finite simple group has a prime divisor of its order different from any
given prime `p` (else it is a `p`-group, hence nilpotent, hence abelian). -/
theorem exists_prime_dvd_ne {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (hnc : ¬ IsMulCommutative T) {p : ℕ} (hp : p.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ∣ Nat.card T ∧ r ≠ p := by
  by_contra hcon
  push Not at hcon
  have hpos : Nat.card T ≠ 0 := Nat.card_pos.ne'
  have hcard := Nat.eq_prime_pow_of_unique_prime_dvd hpos (fun {d} hd hdd => hcon d hd hdd)
  haveI : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p T := IsPGroup.of_card hcard
  haveI : Group.IsNilpotent T := hP.isNilpotent
  haveI : CommGroup T := inferInstance
  exact hnc inferInstance

theorem natCast_ne_zero_of_ne_ringChar {K : Type*} [Field K] [Finite K] {r : ℕ} (hr : r.Prime)
    (hne : r ≠ ringChar K) : (r : K) ≠ 0 := by
  intro h
  have hd := (ringChar.spec K r).mp h
  have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd).symm

open NikolovSegal.MS.ONS in
/-- (a) Non-abelian `L ≅ T^k`: `k ≤ N` by the rank bound (`T` has a prime divisor `r ≠ p`, the
characteristic of `K`), and `T` is `c`-generated, so `L` is generated by `c N` elements of `S'`;
then `card_fam_gen_le` (with `L` padded / generators repeated to exactly `c * N`). -/
theorem card_fam_nonab_le {S : Type u} [Group S] {N : ℕ} {K : Type} [Field K] [Fintype K]
    (D : LinearModel S N K) (e : S' ≃* S) (hS : IsASSocle S') {c : ℕ}
    (hc : ∀ (T : Type u) [Group T] [Finite T], IsSimpleGroup T → ¬ IsMulCommutative T →
      ∃ x : Fin c → T, Subgroup.closure (Set.range x) = ⊤) (t : ℕ) :
    Nat.card {M : Subgroup A // M ∈ Fam S' t ∧ ∃ L : Subgroup A, IsMinNormalIn L M ∧ L ≤ S' ∧
      ¬ IsMulCommutative L} ≤ Nat.card S' ^ (c * N) := by
  classical
  let Q : Subgroup A → Prop := fun M => M ∈ Fam S' t ∧ ∃ x : Fin (c * N) → A, (∀ i, x i ∈ S') ∧
      Subgroup.closure (Set.range x) ≠ ⊥ ∧ Subgroup.closure (Set.range x) ≠ S' ∧
      M ≤ Subgroup.normalizer (Subgroup.closure (Set.range x) : Set A)
  have hQ : ∀ M : {M : Subgroup A // M ∈ Fam S' t ∧ ∃ L : Subgroup A, IsMinNormalIn L M ∧
      L ≤ S' ∧ ¬ IsMulCommutative L}, Q M.1 := by
    rintro ⟨M, hMF, L, hL, hLS, hnc⟩
    refine ⟨hMF, ?_⟩
    obtain ⟨m, T, hm, hP⟩ := exists_simpleProdIn hL hnc
    let i0 : Fin m := ⟨0, hm⟩
    haveI : IsSimpleGroup (T i0) := hP.simple i0
    obtain ⟨r, hr, hrd, hrp⟩ := exists_prime_dvd_ne (hP.nonab i0)
      (CharP.char_is_prime K (ringChar K))
    have hrK : (r : K) ≠ 0 := natCast_ne_zero_of_ne_ringChar hr hrp
    have hdvd : ∀ i, r ∣ Nat.card (T i) := by
      intro i
      obtain ⟨x, -, hx⟩ := simpleProdIn_conj_transitive hL hP i0 i
      have : Nat.card (T i0) = Nat.card (T i) := by
        rw [← hx]
        exact Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj x) (T i0)).toEquiv
      rwa [← this]
    have hmN : m ≤ N := card_le_of_simpleProdIn hP hLS hr hdvd hrK
      (D.ρ.comp e.toMonoidHom) (D.inj.comp e.injective)
    have hgen : ∀ i : Fin m, ∃ x : Fin c → T i, Subgroup.closure (Set.range x) = ⊤ := fun i => by
      haveI : IsSimpleGroup (T i) := hP.simple i
      exact hc (T i) inferInstance (hP.nonab i)
    choose xs hxs using hgen
    let y : Fin c × Fin N → A := fun p =>
      if h : p.2.1 < m then ((xs ⟨p.2.1, h⟩ p.1 : T _) : A) else 1
    have hy : ∀ p, y p ∈ L := by
      intro p
      simp only [y]
      split_ifs with h
      · exact hP.le _ (xs _ _).2
      · exact L.one_mem
    have hcl : Subgroup.closure (Set.range y) = L := by
      apply le_antisymm
      · rw [Subgroup.closure_le]; rintro _ ⟨p, rfl⟩; exact hy p
      · rw [← hP.sup]
        refine iSup_le fun i => ?_
        intro a ha
        have h1 : (⟨a, ha⟩ : T i) ∈ Subgroup.closure (Set.range (xs i)) := by
          rw [hxs i]; trivial
        have h2 : a ∈ (Subgroup.closure (Set.range (xs i))).map (T i).subtype := ⟨_, h1, rfl⟩
        rw [MonoidHom.map_closure] at h2
        refine Subgroup.closure_mono ?_ h2
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        refine ⟨(k, ⟨i.1, lt_of_lt_of_le i.2 hmN⟩), ?_⟩
        simp [y, i.2]
    refine ⟨y ∘ finProdFinEquiv.symm, fun j => hLS (hy _), ?_, ?_, ?_⟩
    · have : Set.range (y ∘ finProdFinEquiv.symm) = Set.range y := by
        rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      rw [this, hcl]; exact hL.2.1
    · have : Set.range (y ∘ finProdFinEquiv.symm) = Set.range y := by
        rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      rw [this, hcl]
      intro hLS'
      have hSM : S' ≤ M := hLS' ▸ hL.1
      have : M = ⊤ := by rw [← hMF.2.1]; exact (sup_eq_left.mpr hSM).symm
      exact hMF.1.1 this
    · have : Set.range (y ∘ finProdFinEquiv.symm) = Set.range y := by
        rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      rw [this, hcl]
      haveI := hL.2.2.1
      exact Subgroup.le_normalizer_of_normal_subgroupOf hL.1
  calc Nat.card {M : Subgroup A // M ∈ Fam S' t ∧ ∃ L : Subgroup A, IsMinNormalIn L M ∧ L ≤ S' ∧
        ¬ IsMulCommutative L}
      ≤ Nat.card {M : Subgroup A // Q M} :=
        Nat.card_le_card_of_injective (fun M => ⟨M.1, hQ M⟩) (fun a b h => by
          have := congrArg Subtype.val h
          exact Subtype.ext this)
    _ ≤ Nat.card S' ^ (c * N) := card_fam_gen_le hS (c * N) t

end NikolovSegal.MS.LieC
