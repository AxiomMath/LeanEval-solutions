module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.Final

set_option maxSynthPendingDepth 3

/-!
# The kernel of `Bˣ → Cˣ` for a finite `k`-algebra `B` (book 8.8.2, algebra of `N`)

For a ring map `φ : B → C` with `B` a finite algebra over a field `k` of characteristic `0` and
`ker φ ≠ 0`, the group `N = ker (Bˣ → Cˣ) = {u | u - 1 ∈ ker φ}` either has infinite `ℚ`-rank, or
`k` is a number field and `N` is a nontrivial group of unipotent units.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace KLOS.Link.SLE

theorem mem_kerUnits_iff {B C : Type*} [CommRing B] [CommRing C] (φ : B →+* C) (b : Bˣ) :
    b ∈ (Units.map (φ : B →* C)).ker ↔ (b : B) - 1 ∈ RingHom.ker φ := by
  rw [MonoidHom.mem_ker, RingHom.mem_ker, map_sub, map_one, sub_eq_zero, Units.ext_iff]
  simp

variable {k B C : Type*} [Field k] [CharZero k] [CommRing B] [CommRing C] [Algebra k B]
  [Module.Finite k B]

include k

/-- (i) a non-nilpotent element of `ker φ` gives infinite rank. -/
theorem not_qRankFinite_ker_of_not_nil (φ : B →+* C) (x : B) (hx : x ∈ RingHom.ker φ)
    (hxn : ¬ IsNilpotent x) : ¬ QRankFinite (Units.map (φ : B →* C)).ker := by
  haveI : IsArtinianRing B := IsArtinianRing.of_finite k B
  obtain ⟨m, hm, hxm⟩ : ∃ m : Ideal B, m.IsMaximal ∧ x ∉ m := by
    by_contra hcon
    push Not at hcon
    apply hxn
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    haveI : P.IsPrime := hP
    exact hcon P (IsArtinianRing.isMaximal_of_isPrime P)
  set I := RingHom.ker φ with hI
  have hcop : m ⊔ I = ⊤ := by
    have hlt : m < m ⊔ I := lt_of_le_of_ne le_sup_left (fun h => hxm (by have : x ∈ m ⊔ I := Ideal.mem_sup_right hx; rwa [← h] at this))
    exact hm.out.2 _ hlt
  obtain ⟨a, ha, i, hi, hai⟩ : ∃ a ∈ m, ∃ i ∈ I, a + i = 1 := by
    have : (1 : B) ∈ m ⊔ I := hcop ▸ Submodule.mem_top
    exact Submodule.mem_sup.1 this
  let ψ : B →+* (B ⧸ m) × (B ⧸ I) := (Ideal.Quotient.mk m).prod (Ideal.Quotient.mk I)
  have hψ : Function.Surjective ψ := by
    rintro ⟨p, q⟩
    obtain ⟨p', rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨q', rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨p' * i + q' * a, Prod.ext ?_ ?_⟩
    · show Ideal.Quotient.mk m (p' * i + q' * a) = Ideal.Quotient.mk m p'
      rw [Ideal.Quotient.eq]
      have : p' * i + q' * a - p' = (q' - p') * a := by
        have : i = 1 - a := by rw [← hai]; ring
        rw [this]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ ha
    · show Ideal.Quotient.mk I (p' * i + q' * a) = Ideal.Quotient.mk I q'
      rw [Ideal.Quotient.eq]
      have : p' * i + q' * a - q' = (p' - q') * i := by
        have : a = 1 - i := by rw [← hai]; ring
        rw [this]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ hi
  have hψu := units_map_surjective_of_surjective ψ hψ
  let f : (Units.map (φ : B →* C)).ker →* (B ⧸ m)ˣ :=
    (Units.map (Ideal.Quotient.mk m : B →* B ⧸ m)).comp (Subgroup.subtype _)
  have hf : Function.Surjective f := by
    intro u
    obtain ⟨b, hb⟩ := hψu (MulEquiv.prodUnits.symm (u, 1))
    have h1 : (ψ (b : B)).1 = (u : B ⧸ m) := by
      have := congrArg (fun z => ((z : (B ⧸ m) × (B ⧸ I)).1)) (congrArg Units.val hb)
      simpa [MulEquiv.prodUnits] using this
    have h2 : (ψ (b : B)).2 = 1 := by
      have := congrArg (fun z => ((z : (B ⧸ m) × (B ⧸ I)).2)) (congrArg Units.val hb)
      simpa [MulEquiv.prodUnits] using this
    have hbN : b ∈ (Units.map (φ : B →* C)).ker := by
      rw [mem_kerUnits_iff, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      exact h2
    refine ⟨⟨b, hbN⟩, Units.ext h1⟩
  intro hfin
  have hK := QR.finite_of_surjective (MonoidHom.toAdditive f) hf hfin
  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  haveI : CharZero (B ⧸ m) := charZero_of_injective_algebraMap
    (R := k) (algebraMap k (B ⧸ m)).injective
  exact Red.units_not_finite (B ⧸ m) hK

/-- (ii) a nonzero nilpotent element of `ker φ` with `k` of infinite `ℚ`-dimension gives infinite
rank. -/
theorem not_qRankFinite_ker_of_nil (φ : B →+* C) (x : B) (hx : x ∈ RingHom.ker φ) (hx0 : x ≠ 0)
    (hxn : IsNilpotent x) (hk : ¬ Module.Finite ℚ k) :
    ¬ QRankFinite (Units.map (φ : B →* C)).ker := by
  classical
  letI : Algebra ℚ B := ((algebraMap k B).comp (algebraMap ℚ k)).toAlgebra
  haveI : IsScalarTower ℚ k B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold QRankFinite
  apply QR.not_finite_of_injective_pi
  intro m
  obtain ⟨c, hli⟩ := Fin.exists_li k hk m
  let lam : (Fin m → ℤ) →+ k :=
    { toFun := fun e => ∑ i, e i • c i
      map_zero' := by simp
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib] }
  have hnil : ∀ e, IsNilpotent (lam e • x) := fun e => by
    rw [Algebra.smul_def]; exact (Commute.all _ _).isNilpotent_mul_left hxn
  have hmemI : ∀ e, lam e • x ∈ RingHom.ker φ := fun e => by
    rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx
  let Λ : (Fin m → ℤ) →+ nilradical B :=
    { toFun := fun e => ⟨lam e • x, mem_nilradical.2 (hnil e)⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intros; apply Subtype.ext; simp [add_smul] }
  have hN : ∀ e, Additive.toMul (Fin.expHom (Λ e)) ∈ (Units.map (φ : B →* C)).ker := fun e => by
    rw [mem_kerUnits_iff]
    obtain ⟨w, hw⟩ := NilExp.exp_eq (lam e • x) (hnil e)
    have : ((Additive.toMul (Fin.expHom (Λ e)) : Bˣ) : B) - 1 =
        lam e • x + (lam e • x) ^ 2 * w := by
      rw [Fin.expHom_val]; show IsNilpotent.exp (lam e • x) - 1 = _
      rw [hw]; ring
    rw [this]
    exact add_mem (hmemI e) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hmemI e) 2 (by norm_num)))
  let F : (Fin m → ℤ) →+ Additive (Units.map (φ : B →* C)).ker :=
    { toFun := fun e => Additive.ofMul ⟨Additive.toMul (Fin.expHom (Λ e)), hN e⟩
      map_zero' := by
        apply Additive.toMul.injective; apply Subtype.ext
        simp
      map_add' := fun a b => by
        apply Additive.toMul.injective; apply Subtype.ext
        simp [map_add] }
  refine ⟨F, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro e he
  have h1 : Additive.toMul (Fin.expHom (Λ e)) = 1 := by
    have := congrArg (fun z => ((Additive.toMul z : (Units.map (φ : B →* C)).ker) : Bˣ)) he
    simpa [F] using this
  have h2 : IsNilpotent.exp (lam e • x) = 1 := by
    have := congrArg (fun z : Bˣ => (z : B)) h1
    rw [Fin.expHom_val] at this
    exact this
  have h3 := NilExp.exp_injOn _ (hnil e) h2
  have h4 : lam e = 0 := by
    by_contra h0
    apply hx0
    have := congrArg (fun z => (lam e)⁻¹ • z) h3
    simpa [smul_smul, inv_mul_cancel₀ h0] using this
  have h5 : ∑ i, (e i : ℚ) • c i = 0 := by
    have : lam e = ∑ i, (e i : ℚ) • c i := by
      simp [lam, Int.cast_smul_eq_zsmul]
    rw [← this, h4]
  funext i
  have := Fintype.linearIndependent_iff.1 hli (fun i => (e i : ℚ)) h5 i
  simpa using this

/-- **Algebra of `N`**: for `ker φ ≠ 0`, `N = ker(Bˣ → Cˣ)` has infinite `ℚ`-rank, or `k` is a
number field and `N` is a nontrivial group of unipotent units. -/
theorem kerUnits_algebra (φ : B →+* C) (hne : RingHom.ker φ ≠ ⊥) :
    ¬ QRankFinite (Units.map (φ : B →* C)).ker ∨
      (Module.Finite ℚ k ∧ (Units.map (φ : B →* C)).ker ≠ ⊥ ∧
        (Units.map (φ : B →* C)).ker ≤ nilUnits B) := by
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ RingHom.ker φ, x ≠ 0 := by
    by_contra h; push Not at h; exact hne (eq_bot_iff.2 fun y hy => by simpa using h y hy)
  by_cases hn : ∀ y ∈ RingHom.ker φ, IsNilpotent y
  · by_cases hk : Module.Finite ℚ k
    · refine Or.inr ⟨hk, ?_, ?_⟩
      · intro hbot
        have hu := (hn x hx).isUnit_one_add
        have : hu.unit ∈ (Units.map (φ : B →* C)).ker := by
          rw [mem_kerUnits_iff]; simpa using hx
        rw [hbot, Subgroup.mem_bot] at this
        apply hx0
        have := congrArg (fun z : Bˣ => (z : B)) this
        simpa using this
      · intro u hu
        rw [mem_kerUnits_iff] at hu
        exact mem_nilradical.2 (hn _ hu)
    · exact Or.inl (not_qRankFinite_ker_of_nil φ x hx hx0 (hn x hx) hk)
  · push Not at hn
    obtain ⟨y, hy, hyn⟩ := hn
    exact Or.inl (not_qRankFinite_ker_of_not_nil (k := k) φ y hy hyn)

end KLOS.Link.SLE

end
