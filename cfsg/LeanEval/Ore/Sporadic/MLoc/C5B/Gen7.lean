module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gen6

/-!
# C(5B), generic group theory VII: odd divisibility transfers across a hom with a 2-group kernel
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {G H : Type*} [Group G] [Group H]

/-- If `ker φ` is a 2-group and an odd `m` divides `|C(k)|`, then `m` divides `|C(φ k)|`. -/
theorem dvd_card_centralizer_image [Finite G] (φ : G →* H) (hker : IsPGroup 2 φ.ker) (k : G)
    {m : ℕ} (hm : Nat.Coprime m 2)
    (hdvd : m ∣ Nat.card (Subgroup.centralizer ({k} : Set G))) :
    m ∣ Nat.card (Subgroup.centralizer ({φ k} : Set H)) := by
  let ψ : Subgroup.centralizer ({k} : Set G) →* Subgroup.centralizer ({φ k} : Set H) :=
    { toFun := fun x => ⟨φ (x : G), by
        rw [Subgroup.mem_centralizer_singleton_iff]
        have := Subgroup.mem_centralizer_singleton_iff.1 x.2
        rw [← map_mul, ← map_mul, this]⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y => Subtype.ext (map_mul φ (x : G) (y : G)) }
  have hk : IsPGroup 2 ψ.ker := by
    intro x
    have hmem : (x.1.1 : G) ∈ φ.ker := by
      have := x.2
      rw [MonoidHom.mem_ker] at this ⊢
      have h2 := congrArg Subtype.val this
      exact h2
    obtain ⟨n, hn⟩ := hker ⟨x.1.1, hmem⟩
    refine ⟨n, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    have := congrArg (fun z : φ.ker => (z : G)) hn
    simpa using this
  obtain ⟨a, ha⟩ := hk.exists_card_eq
  have hcard := Subgroup.card_ker_mul_card_range ψ
  rw [ha] at hcard
  rw [← hcard] at hdvd
  have h1 : m ∣ Nat.card ψ.range :=
    (Nat.Coprime.pow_right a hm).dvd_of_dvd_mul_left hdvd
  exact h1.trans (Subgroup.card_subgroup_dvd_card ψ.range)

/-- If `P` is a normal 2-subgroup, `G/P ≃ H` and an odd `m` divides `|C(k)|`, then `m` divides the order of the centraliser of the image of `k` in `H`. -/
theorem dvd_card_centralizer_quotient [Finite G] (P : Subgroup G) [P.Normal] (hP : IsPGroup 2 P)
    (e : G ⧸ P ≃* H) (k : G) {m : ℕ} (hm : Nat.Coprime m 2)
    (hdvd : m ∣ Nat.card (Subgroup.centralizer ({k} : Set G))) :
    m ∣ Nat.card (Subgroup.centralizer ({e (QuotientGroup.mk k)} : Set H)) := by
  have hker : IsPGroup 2 (e.toMonoidHom.comp (QuotientGroup.mk' P)).ker := by
    have : (e.toMonoidHom.comp (QuotientGroup.mk' P)).ker = P := by
      ext g
      simp [MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    rw [this]; exact hP
  exact dvd_card_centralizer_image (e.toMonoidHom.comp (QuotientGroup.mk' P)) hker k hm hdvd

/-- An element of order 5 keeps order 5 in the quotient by a normal 2-subgroup. -/
theorem orderOf_quotient_image (P : Subgroup G) [P.Normal] (hP : IsPGroup 2 P)
    (e : G ⧸ P ≃* H) (k : G) (hk : orderOf k = 5) :
    orderOf (e (QuotientGroup.mk k)) = 5 := by
  have hd : orderOf (e (QuotientGroup.mk k)) ∣ 5 := by
    refine (orderOf_map_dvd e.toMonoidHom _).trans ?_
    rw [← hk]
    exact orderOf_map_dvd (QuotientGroup.mk' P) k
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).1 hd with h1 | h1
  · exfalso
    have h2 : e (QuotientGroup.mk k) = 1 := orderOf_eq_one_iff.1 h1
    have h3 : (QuotientGroup.mk k : G ⧸ P) = 1 := by
      apply e.injective
      rw [h2, map_one]
    have hmem : k ∈ P := (QuotientGroup.eq_one_iff k).1 h3
    obtain ⟨n, hn⟩ := hP ⟨k, hmem⟩
    have h6 : orderOf (⟨k, hmem⟩ : P) = 5 := by
      rw [← Subgroup.orderOf_coe]; exact hk
    have h4 := orderOf_dvd_of_pow_eq_one hn
    rw [h6] at h4
    have h5 : (5 : ℕ) ∣ 2 ^ n := h4
    have := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) h5)
    omega
  · exact h1

end CFSG.LeanEval.Ore.M.C5B
