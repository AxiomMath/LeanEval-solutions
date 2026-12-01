module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.NilExp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.QRank
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.Reduced

set_option maxSynthPendingDepth 3

/-!
# 10.4.9: finite rank / torsion cokernels
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace KLOS.Link.Fin

section exp

variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- `exp : nilradical B → Bˣ` as an additive homomorphism. -/
def expHom : nilradical B →+ Additive Bˣ where
  toFun x := Additive.ofMul
    ⟨IsNilpotent.exp (x : B), IsNilpotent.exp (-(x : B)),
      (mem_nilradical.1 x.2).exp_mul_exp_neg_self, (mem_nilradical.1 x.2).exp_neg_mul_exp_self⟩
  map_zero' := by
    apply Additive.toMul.injective
    ext
    simp [IsNilpotent.exp_zero]
  map_add' x y := by
    apply Additive.toMul.injective
    ext
    simp only [AddMemClass.coe_add, toMul_add, Units.val_mul, Units.val_mk, toMul_ofMul]
    exact IsNilpotent.exp_add_of_commute (Commute.all _ _) (mem_nilradical.1 x.2)
      (mem_nilradical.1 y.2)

theorem expHom_val (x : nilradical B) :
    ((Additive.toMul (expHom x) : Bˣ) : B) = IsNilpotent.exp (x : B) := rfl

variable {k : Type*} [Field k] [Algebra ℚ k] {A : Type*} [CommRing A] [Algebra k A] [Algebra k B]
  [IsScalarTower ℚ k B]

/-- If `exp x` is the image of a unit of `A`, then `x` lies in the image of `A`. -/
theorem mem_range_of_expHom (φ : A →ₐ[k] B) (x : nilradical B)
    (h : Additive.toMul (expHom x) ∈ (Units.map (φ : A →* B)).range) : (x : B) ∈ φ.range := by
  obtain ⟨v, hv⟩ := h
  let S : Subalgebra ℚ B := (φ.range).restrictScalars ℚ
  have hxn : IsNilpotent (x : B) := mem_nilradical.1 x.2
  have hu : IsNilpotent.exp (x : B) ∈ S := by
    have : ((Units.map (φ : A →* B) v : Bˣ) : B) = IsNilpotent.exp (x : B) := by
      rw [← expHom_val, ← hv]
    rw [← this]
    exact (Subalgebra.mem_restrictScalars ℚ).2 ⟨v, rfl⟩
  have hy : IsNilpotent.exp (x : B) - 1 ∈ S := S.sub_mem hu S.one_mem
  obtain ⟨m, hm⟩ := hxn.isNilpotent_exp_sub_one
  obtain ⟨x', hx'S, hx'n, hx'⟩ := NilExp.exists_exp_eq_mem S m _ hy hm
  have hxx : (x : B) = x' := by
    have he : IsNilpotent.exp x' = IsNilpotent.exp (x : B) := by rw [hx']; ring
    have h1 : IsNilpotent.exp ((x : B) + -x') = 1 := by
      rw [IsNilpotent.exp_add_of_commute (Commute.all _ _) hxn hx'n.neg, ← he]
      exact hx'n.exp_mul_exp_neg_self
    have h2 := NilExp.exp_injOn _ (Commute.isNilpotent_add (Commute.all _ _) hxn hx'n.neg) h1
    linear_combination h2
  rw [hxx]
  exact (Subalgebra.mem_restrictScalars ℚ).1 hx'S

end exp

section onto

variable {k : Type*} [Field k] [CharZero k] {A B : Type*} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B]

theorem onto_mod_nil (φ : A →ₐ[k] B) (hfin : Red.CokFin (φ : A →+* B)) :
    ∀ b : B, ∃ a : A, b - φ a ∈ nilradical B := by
  classical
  haveI : IsArtinianRing B := IsArtinianRing.of_finite k B
  have hle : nilradical A ≤ Ideal.comap φ (nilradical B) := by
    intro a ha
    obtain ⟨n, hn⟩ := mem_nilradical.1 ha
    exact mem_nilradical.2 ⟨n, by rw [← map_pow]; simp [hn]⟩
  let φb : (A ⧸ nilradical A) →ₐ[k] (B ⧸ nilradical B) := Ideal.quotientMapₐ (nilradical B) φ hle
  haveI : Module.Finite k (A ⧸ nilradical A) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k (nilradical A)).toLinearMap
      Ideal.Quotient.mk_surjective
  haveI : Module.Finite k (B ⧸ nilradical B) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k (nilradical B)).toLinearMap
      Ideal.Quotient.mk_surjective
  haveI : IsReduced (B ⧸ nilradical B) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨n, hn⟩ := hx
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
    obtain ⟨m, hm⟩ := mem_nilradical.1 hn
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact mem_nilradical.2 ⟨n * m, by rw [pow_mul]; exact hm⟩
  have hsurj : Function.Surjective φb := by
    by_contra hns
    refine Red.not_cokFin_of_reduced φb hns ?_
    refine QR.finite_quotient_of_surjective
      (Units.map (Ideal.Quotient.mk (nilradical B) : B →* B ⧸ nilradical B)) ?_ _ _ ?_ hfin
    · exact UnitsLift.units_map_surjective (Ideal.Quotient.mk (nilradical B))
        Ideal.Quotient.mk_surjective
    · rintro _ ⟨v, rfl⟩
      refine ⟨Units.map (Ideal.Quotient.mk (nilradical A) : A →* A ⧸ nilradical A) v, ?_⟩
      ext
      simp [φb]
  intro b
  obtain ⟨ab, hab⟩ := hsurj (Ideal.Quotient.mk (nilradical B) b)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ab
  refine ⟨a, ?_⟩
  have : Ideal.Quotient.mk (nilradical B) (φ a) = Ideal.Quotient.mk (nilradical B) b := by
    simpa [φb] using hab
  exact (Ideal.Quotient.eq.1 this.symm)

end onto

theorem exists_li (k : Type*) [Field k] [Algebra ℚ k] (hk : ¬ Module.Finite ℚ k) (m : ℕ) :
    ∃ c : Fin m → k, LinearIndependent ℚ c := by
  let b := Module.Free.chooseBasis ℚ k
  haveI : Infinite (Module.Free.ChooseBasisIndex ℚ k) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hk (Module.Finite.of_basis b)
  let f : Fin m ↪ Module.Free.ChooseBasisIndex ℚ k :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  exact ⟨fun i => b (f i), b.linearIndependent.comp f f.injective⟩

section exists_n

variable {k : Type*} [Field k] {A B : Type*} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

theorem exists_nil_not_range (φ : A →ₐ[k] B) (honto : ∀ b : B, ∃ a : A, b - φ a ∈ nilradical B)
    (hns : ¬ Function.Surjective φ) : ∃ n₀ : nilradical B, (n₀ : B) ∉ φ.range := by
  by_contra h
  push Not at h
  apply hns
  intro b
  obtain ⟨a, ha⟩ := honto b
  obtain ⟨a', ha'⟩ := h ⟨b - φ a, ha⟩
  refine ⟨a + a', ?_⟩
  have : φ a' = b - φ a := ha'
  rw [map_add, this]; ring

variable [Algebra ℚ B] [Algebra ℚ k] [IsScalarTower ℚ k B]

theorem not_torsion (φ : A →ₐ[k] B) [CharZero k] (n₀ : nilradical B) (hn₀ : (n₀ : B) ∉ φ.range) :
    ∃ u : Bˣ, ∀ n : ℕ, 0 < n → u ^ n ∉ (Units.map (φ : A →* B)).range := by
  refine ⟨Additive.toMul (expHom n₀), fun n hn hmem => hn₀ ?_⟩
  have h1 : (Additive.toMul (expHom n₀)) ^ n = Additive.toMul (expHom (n • n₀)) := by
    rw [map_nsmul]; rfl
  rw [h1] at hmem
  have h2 := mem_range_of_expHom φ _ hmem
  have h3 : ((n • n₀ : nilradical B) : B) = (n : k) • (n₀ : B) := by
    rw [Nat.cast_smul_eq_nsmul]; rfl
  rw [h3] at h2
  have := φ.range.smul_mem h2 ((n : k)⁻¹)
  rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul] at this

theorem not_cokFin_of_infinite (φ : A →ₐ[k] B) [CharZero k] (n₀ : nilradical B)
    (hn₀ : (n₀ : B) ∉ φ.range) (hk : ¬ Module.Finite ℚ k) :
    ¬ Red.CokFin (φ : A →+* B) := by
  classical
  apply QR.not_finite_of_injective_pi
  intro m
  obtain ⟨c, hli⟩ := exists_li k hk m
  let lam : (Fin m → ℤ) →+ k :=
    { toFun := fun e => ∑ i, e i • c i
      map_zero' := by simp
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib] }
  let Λ : (Fin m → ℤ) →+ nilradical B :=
    { toFun := fun e => ⟨lam e • (n₀ : B), by
        rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ n₀.2⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intros; apply Subtype.ext; simp [add_smul] }
  let Q : Additive Bˣ →+ Additive (Bˣ ⧸ (Units.map ((φ : A →+* B) : A →* B)).range) :=
    MonoidHom.toAdditive (QuotientGroup.mk' (Units.map ((φ : A →+* B) : A →* B)).range)
  refine ⟨Q.comp ((expHom).comp Λ), ?_⟩
  rw [injective_iff_map_eq_zero]
  intro e he
  have h1 : Additive.toMul (expHom (Λ e)) ∈ (Units.map ((φ : A →+* B) : A →* B)).range := by
    have : QuotientGroup.mk (Additive.toMul (expHom (Λ e))) =
        (1 : Bˣ ⧸ (Units.map ((φ : A →+* B) : A →* B)).range) := he
    exact (QuotientGroup.eq_one_iff _).1 this
  have h2 := mem_range_of_expHom φ _ h1
  have h3 : lam e • (n₀ : B) ∈ φ.range := h2
  have h4 : lam e = 0 := by
    by_contra h0
    apply hn₀
    have := φ.range.smul_mem h3 ((lam e)⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at this
  have h5 : ∑ i, (e i : ℚ) • c i = 0 := by
    have : lam e = ∑ i, (e i : ℚ) • c i := by
      simp [lam, Int.cast_smul_eq_zsmul]
    rw [← this, h4]
  funext i
  have := Fintype.linearIndependent_iff.1 hli (fun i => (e i : ℚ)) h5 i
  simpa using this

end exists_n

section fin

variable {k : Type*} [Field k] [CharZero k] {A B : Type*} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B]

theorem exists_unit_lift (φ : A →ₐ[k] B) (a : A) (h : IsUnit (φ a)) :
    ∃ v : Aˣ, φ (v : A) = φ a := by
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  haveI : Module.Finite k φ.range := inferInstance
  haveI : IsArtinianRing φ.range := IsArtinianRing.of_finite k φ.range
  have hu : IsUnit (⟨φ a, ⟨a, rfl⟩⟩ : φ.range) := by
    apply IsArtinianRing.isUnit_of_mem_nonZeroDivisors
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · apply Subtype.ext
      have : φ a * (y : B) = 0 := congrArg Subtype.val hy
      exact h.mul_right_eq_zero.1 this
    · apply Subtype.ext
      have : (y : B) * φ a = 0 := congrArg Subtype.val hy
      exact h.mul_left_eq_zero.1 this
  obtain ⟨v, hv⟩ := UnitsLift.units_map_surjective (φ.rangeRestrict : A →+* φ.range)
    φ.rangeRestrict_surjective hu.unit
  refine ⟨v, ?_⟩
  have := congrArg (fun z : φ.range ˣ => ((z : φ.range) : B)) hv
  simpa using this

theorem cokFin_of_onto_mod_nil [Algebra ℚ B] [Algebra ℚ k] [IsScalarTower ℚ k B]
    (φ : A →ₐ[k] B) (hk : Module.Finite ℚ k) (honto : ∀ b : B, ∃ a : A, b - φ a ∈ nilradical B) :
    Red.CokFin (φ : A →+* B) := by
  classical
  haveI : Module.Finite ℚ B := Module.Finite.trans k B
  let Q : Additive Bˣ →+ Additive (Bˣ ⧸ (Units.map ((φ : A →+* B) : A →* B)).range) :=
    MonoidHom.toAdditive (QuotientGroup.mk' (Units.map ((φ : A →+* B) : A →* B)).range)
  have hsurj : Function.Surjective (Q.comp (expHom (B := B))) := by
    intro g
    obtain ⟨u, rfl⟩ : ∃ u : Bˣ, g = Additive.ofMul (QuotientGroup.mk u) :=
      ⟨_, (QuotientGroup.mk_surjective (Additive.toMul g)).choose_spec.symm⟩
    obtain ⟨a, ha⟩ := honto u
    have hn : IsNilpotent ((u : B) - φ a) := mem_nilradical.1 ha
    have hw : IsUnit (φ a) := by
      have : φ a = u * (1 - (↑u⁻¹ : B) * ((u : B) - φ a)) := by
        have : (u : B) * ↑u⁻¹ = 1 := by simp
        linear_combination ((u : B) - φ a) * this
      rw [this]
      exact u.isUnit.mul ((Commute.isNilpotent_mul_left (Commute.all _ _) hn).isUnit_one_sub)
    obtain ⟨v, hv⟩ := exists_unit_lift φ a hw
    let W : Bˣ := Units.map ((φ : A →+* B) : A →* B) v
    have hW : (W : B) = φ a := hv
    have ht : IsNilpotent ((↑W⁻¹ : B) * ((u : B) - φ a)) :=
      Commute.isNilpotent_mul_left (Commute.all _ _) hn
    obtain ⟨m, hm⟩ := ht
    obtain ⟨x, hxn, hx⟩ := NilExp.exists_exp_eq m _ hm
    refine ⟨⟨x, mem_nilradical.2 hxn⟩, ?_⟩
    have hU : u = W * Additive.toMul (expHom (B := B) ⟨x, mem_nilradical.2 hxn⟩) := by
      apply Units.ext
      rw [Units.val_mul, expHom_val, hW]
      simp only [hx]
      have h2 : (W : B) * ↑W⁻¹ = 1 := by simp
      rw [← hW]
      linear_combination (-((u : B) - W)) * h2
    show Additive.ofMul (QuotientGroup.mk (Additive.toMul (expHom (B := B) ⟨x, mem_nilradical.2 hxn⟩))) = _
    congr 1
    have hWr : W ∈ (Units.map ((φ : A →+* B) : A →* B)).range := ⟨v, rfl⟩
    conv_rhs => rw [hU]
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff W).2 hWr, one_mul]
  have hN : Module.Finite ℚ (ℚ ⊗[ℤ] (nilradical B)) := by
    refine QR.finite_of_injective (nilradical B).subtype.toAddMonoidHom ?_
      (QR.finite_of_vector_space B)
    exact Subtype.val_injective
  exact QR.finite_of_surjective _ hsurj hN

end fin

end KLOS.Link.Fin

end
