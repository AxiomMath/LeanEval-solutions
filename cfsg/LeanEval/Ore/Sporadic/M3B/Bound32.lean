module

public import LeanEval.Ore.Sporadic.M3B.MaxAbelian
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# A 2-group bound

`card_le_32`: a finite 2-group of exponent dividing 8, in which three pairwise commuting
involutions `d ≠ e, f` always satisfy `f ∈ {d, e, de}`, and in which the centraliser of an
involution distinct from a central involution has order `≤ 16`, has order `≤ 32`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

open Subgroup

/-- A finite commutative group of exponent dividing `2^k` with at most two square roots of `1`
has order at most `2^k`. -/
theorem card_le_of_sq {A : Type*} [CommGroup A] [Finite A] (k : ℕ) (hk : ∀ x : A, x ^ (2 ^ k) = 1)
    (hinv : Nat.card (powMonoidHom 2 : A →* A).ker ≤ 2) : Nat.card A ≤ 2 ^ k := by
  induction k generalizing A with
  | zero =>
    have : Subsingleton A := ⟨fun x y => by
      have hx := hk x; have hy := hk y; simp at hx hy; rw [hx, hy]⟩
    simpa using Nat.card_le_one_iff_subsingleton.mpr this
  | succ k ih =>
    set f := (powMonoidHom 2 : A →* A)
    have hR : ∀ y : f.range, y ^ (2 ^ k) = 1 := by
      rintro ⟨_, x, rfl⟩
      apply Subtype.ext
      simp only [SubgroupClass.coe_pow, OneMemClass.coe_one, f, powMonoidHom_apply]
      rw [← pow_mul, ← pow_succ']; exact hk x
    have hRinv : Nat.card (powMonoidHom 2 : f.range →* f.range).ker ≤ 2 := by
      refine le_trans (Nat.card_le_card_of_injective
        (fun y => (⟨y.1.1, ?_⟩ : f.ker)) ?_) hinv
      · have := y.2
        rw [MonoidHom.mem_ker, powMonoidHom_apply] at this ⊢
        exact congrArg Subtype.val this
      · intro a b h
        have h' : ((a : A) : A) = b := by simpa using congrArg (fun z : f.ker => (z : A)) h
        exact Subtype.ext (Subtype.ext h')
    have h1 := ih hR hRinv
    have h2 : Nat.card A = Nat.card f.ker * Nat.card f.range := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, mul_comm]
      exact Subgroup.card_eq_card_quotient_mul_card_subgroup _
    rw [h2, pow_succ]
    calc Nat.card f.ker * Nat.card f.range ≤ 2 * 2 ^ k := Nat.mul_le_mul hinv h1
      _ = 2 ^ k * 2 := mul_comm _ _


variable {G : Type*} [Group G] [Finite G]

theorem exists_pow_orderOf_two (hp : IsPGroup 2 G) {z : G} (hz : z ≠ 1) :
    ∃ m : ℕ, orderOf (z ^ (2 ^ m)) = 2 := by
  obtain ⟨k, hk⟩ := hp z
  obtain ⟨j, -, hjo⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hz (orderOf_eq_one_iff.mp (by simpa using hjo))
  refine ⟨j - 1, ?_⟩
  rw [orderOf_pow' z (pow_ne_zero _ two_ne_zero), hjo]
  have : 2 ^ j = 2 ^ (j - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  rw [this, Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (pow_pos two_pos _)]

/-- If any two elements outside `Y` differ by an element of `Y`, then `|G| ≤ 2|Y|`. -/
theorem card_le_two_mul (Y : Subgroup G) (h : ∀ g k : G, g ∉ Y → k ∉ Y → g⁻¹ * k ∈ Y) :
    Nat.card G ≤ 2 * Nat.card Y := by
  have hY : (Y : Set G).ncard = Nat.card Y := Nat.card_coe_set_eq (Y : Set G) ▸ rfl
  rw [← Set.ncard_univ G]
  by_cases h0 : ∃ g0, g0 ∉ Y
  · obtain ⟨g0, hg0⟩ := h0
    have hsub : (Set.univ : Set G) ⊆ (Y : Set G) ∪ (fun t => g0 * t) '' (Y : Set G) := by
      intro g _
      by_cases hg : g ∈ Y
      · exact Or.inl hg
      · exact Or.inr ⟨g0⁻¹ * g, h g0 g hg0 hg, by simp⟩
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_union_le (Y : Set G) ((fun t => g0 * t) '' (Y : Set G))
    have h3 := Set.ncard_image_le (f := fun t => g0 * t) (Set.toFinite (Y : Set G))
    omega
  · push Not at h0
    have : (Set.univ : Set G) ⊆ (Y : Set G) := fun g _ => h0 g
    have := Set.ncard_le_ncard this (Set.toFinite _)
    omega

/-- **The 2-group bound.** -/
theorem card_le_32 (hp : IsPGroup 2 G) (h8 : ∀ g : G, g ^ 8 = 1)
    (hrank : ∀ d e f : G, orderOf d = 2 → orderOf e = 2 → orderOf f = 2 → Commute d e → d ≠ e →
      Commute d f → Commute e f → f = d ∨ f = e ∨ f = d * e)
    (h16 : ∀ d e : G, orderOf d = 2 → orderOf e = 2 → d ≠ e → d ∈ center G →
      Nat.card (centralizer ({e} : Set G)) ≤ 16) : Nat.card G ≤ 32 := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  obtain ⟨A, hA, hmax⟩ := exists_max_normalComm (G := G)
  have hC := centralizer_le_of_max hp hA hmax
  haveI := hA.1
  by_cases hbot : A = ⊥
  · have : Subsingleton G := ⟨fun x y => by
      have hx : x ∈ A := hC (mem_centralizer_iff.mpr fun h hh => by
        rw [hbot, SetLike.mem_coe, mem_bot] at hh; rw [hh, one_mul, mul_one])
      have hy : y ∈ A := hC (mem_centralizer_iff.mpr fun h hh => by
        rw [hbot, SetLike.mem_coe, mem_bot] at hh; rw [hh, one_mul, mul_one])
      rw [hbot, mem_bot] at hx hy; rw [hx, hy]⟩
    have := Finite.card_le_one_iff_subsingleton.mpr this
    omega
  haveI : Group.IsNilpotent G := hp.isNilpotent
  have hc := Group.IsNilpotent.inf_center_ne_bot_of_normal hbot
  obtain ⟨⟨z, hz⟩, hz1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hc
  have hz1 : z ≠ 1 := fun h => hz1' (Subtype.ext h)
  obtain ⟨m, hm⟩ := exists_pow_orderOf_two hp hz1
  set d0 := z ^ (2 ^ m) with hd0
  have hd0A : d0 ∈ A := A.pow_mem hz.1 _
  have hd0Z : d0 ∈ center G := (center G).pow_mem hz.2 _
  have cen : ∀ g : G, Commute d0 g := fun g => ((mem_center_iff.mp hd0Z) g).symm
  have conj_mem : ∀ g, ∀ x ∈ A, g * x * g⁻¹ ∈ A := fun g x hx => hA.1.conj_mem x hx g
  by_cases hcase : ∃ e ∈ A, orderOf e = 2 ∧ e ≠ d0
  · obtain ⟨e, heA, he2, hne⟩ := hcase
    have hY := h16 d0 e hm he2 (Ne.symm hne) hd0Z
    have he1 : e * e = 1 := by rw [← sq, ← he2, pow_orderOf_eq_one]
    have key : ∀ g : G, g * e * g⁻¹ = e ∨ g * e * g⁻¹ = d0 * e := by
      intro g
      have hf : g * e * g⁻¹ ∈ A := conj_mem g e heA
      have hf1 : g * e * g⁻¹ ≠ 1 := by
        intro h
        have : e = 1 := by
          calc e = g⁻¹ * (g * e * g⁻¹) * g := by group
            _ = 1 := by rw [h]; group
        rw [this, orderOf_one] at he2; omega
      have hf2 : orderOf (g * e * g⁻¹) = 2 := orderOf_eq_prime (by
        rw [sq]
        calc g * e * g⁻¹ * (g * e * g⁻¹) = g * (e * e) * g⁻¹ := by group
          _ = 1 := by rw [he1]; group) hf1
      rcases hrank d0 e _ hm he2 hf2 (cen e) (Ne.symm hne) (cen _)
        (hA.2 e heA _ hf) with h | h | h
      · exfalso; apply hne
        calc e = g⁻¹ * (g * e * g⁻¹) * g := by group
          _ = g⁻¹ * (d0 * g) := by rw [h, mul_assoc]
          _ = d0 := by rw [(cen g).eq]; group
      · exact Or.inl h
      · exact Or.inr h
    have hmem : ∀ g : G, g * e * g⁻¹ = e ↔ g ∈ centralizer ({e} : Set G) := by
      intro g
      rw [mem_centralizer_singleton_iff]
      constructor
      · intro h
        calc g * e = g * e * g⁻¹ * g := by group
          _ = e * g := by rw [h]
      · intro h; rw [h]; group
    have := card_le_two_mul (centralizer ({e} : Set G)) (fun g k hg hk => by
      have hg' := (key g).resolve_left (fun h => hg ((hmem g).mp h))
      have hk' := (key k).resolve_left (fun h => hk ((hmem k).mp h))
      rw [← hmem]
      calc g⁻¹ * k * e * (g⁻¹ * k)⁻¹ = g⁻¹ * (k * e * k⁻¹) * g := by group
        _ = g⁻¹ * (g * e * g⁻¹) * g := by rw [hk', hg']
        _ = e := by group)
    omega
  · push Not at hcase
    -- `A` has a unique involution, hence is cyclic of order `≤ 8`
    letI : CommGroup A := { (inferInstance : Group A) with
      mul_comm := fun a b => Subtype.ext (hA.2 a a.2 b b.2) }
    have hker : Nat.card (powMonoidHom 2 : A →* A).ker ≤ 2 := by
      have hsub : ((powMonoidHom 2 : A →* A).ker : Set A) ⊆ {1, ⟨d0, hd0A⟩} := by
        intro x hx
        rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply] at hx
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · right
          have h2 : orderOf (x : G) = 2 := by
            rw [Subgroup.orderOf_coe]; exact orderOf_eq_prime hx hx1
          exact Subtype.ext (hcase x x.2 h2)
      rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans ?_)
      rw [Set.ncard_singleton]
    have hexp : Monoid.exponent A ∣ 2 ^ 3 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (fun x => Subtype.ext (by simpa using h8 x))
    obtain ⟨j, hj3, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hexp
    have hcardA : Nat.card A ≤ 2 ^ j :=
      card_le_of_sq j (fun x => hj ▸ Monoid.pow_exponent_eq_one x) hker
    have hA8 : Nat.card A ≤ 8 :=
      hcardA.trans ((Nat.pow_le_pow_right two_pos hj3).trans (by norm_num))
    obtain ⟨a, ha⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := A))
    have htop : zpowers a = ⊤ := Subgroup.eq_top_of_card_eq _ (le_antisymm
      (card_le_card_group _) (by rw [Nat.card_zpowers, ha, hj]; exact hcardA))
    have hpow : ∀ x : A, ∃ k : ℤ, a ^ k = x := fun x =>
      mem_zpowers_iff.mp (by rw [htop]; exact mem_top x)
    have ha1 : (a : G) ≠ 1 := by
      intro h1
      apply hbot
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨k, hk⟩ := hpow ⟨x, hx⟩
      have : a = 1 := Subtype.ext h1
      rw [this, one_zpow] at hk
      rw [mem_bot]
      exact (congrArg Subtype.val hk).symm
    -- the stabiliser of `a` under conjugation lies in `A`
    have hstab : ∀ c : ConjAct G, c • (a : G) = a → ConjAct.ofConjAct c ∈ A := by
      intro c hc
      rw [ConjAct.smul_def] at hc
      apply hC
      rw [mem_centralizer_iff]
      intro h hh
      obtain ⟨k, hk⟩ := hpow ⟨h, hh⟩
      have hcomm : Commute (ConjAct.ofConjAct c) (a : G) := by
        show _ * _ = _ * _
        calc ConjAct.ofConjAct c * a
            = ConjAct.ofConjAct c * a * (ConjAct.ofConjAct c)⁻¹ * ConjAct.ofConjAct c := by group
          _ = a * ConjAct.ofConjAct c := by rw [hc]
      have : h = (a : G) ^ k := by
        have := congrArg Subtype.val hk
        simp only [SubgroupClass.coe_zpow] at this
        exact this.symm
      rw [this]
      exact ((hcomm.zpow_right k).eq).symm
    have hos := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) (a : G))
    rw [Nat.card_prod] at hos
    have hG : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
    have hs : Nat.card (MulAction.stabilizer (ConjAct G) (a : G)) ≤ Nat.card A := by
      refine Nat.card_le_card_of_injective
        (fun c => (⟨ConjAct.ofConjAct c.1, hstab c.1 c.2⟩ : A)) (fun c c' h => ?_)
      have h' := congrArg (fun z : A => (z : G)) h
      exact Subtype.ext (ConjAct.ofConjAct.injective h')
    have ho : Nat.card (MulAction.orbit (ConjAct G) (a : G)) ≤ Nat.card A - 1 := by
      have hsub : MulAction.orbit (ConjAct G) (a : G) ⊆ (A : Set G) \ {1} := by
        rintro _ ⟨c, rfl⟩
        refine ⟨?_, ?_⟩
        · show c • (a : G) ∈ A
          rw [ConjAct.smul_def]; exact conj_mem _ _ a.2
        · rw [Set.mem_singleton_iff]
          show ¬ c • (a : G) = 1
          rw [ConjAct.smul_def]
          intro h
          apply ha1
          calc (a : G) = (ConjAct.ofConjAct c)⁻¹ * (ConjAct.ofConjAct c * a *
                (ConjAct.ofConjAct c)⁻¹) * ConjAct.ofConjAct c := by group
            _ = 1 := by rw [h]; group
      have hAc : (A : Set G).ncard = Nat.card A := Nat.card_coe_set_eq (A : Set G) ▸ rfl
      rw [Nat.card_coe_set_eq, ← hAc]
      calc _ ≤ ((A : Set G) \ {1}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = (A : Set G).ncard - 1 := Set.ncard_diff_singleton_of_mem A.one_mem
    have hprod : Nat.card G ≤ 7 * 8 := by
      rw [← hG, ← hos]
      exact Nat.mul_le_mul (by omega) (by omega)
    by_contra hlt
    rw [hn] at hprod hlt
    have : 6 ≤ n := by
      by_contra h'
      have := Nat.pow_le_pow_right two_pos (show n ≤ 5 by omega)
      norm_num at this; omega
    have := Nat.pow_le_pow_right two_pos this
    norm_num at this; omega

end CFSG.LeanEval.Ore.M3B
