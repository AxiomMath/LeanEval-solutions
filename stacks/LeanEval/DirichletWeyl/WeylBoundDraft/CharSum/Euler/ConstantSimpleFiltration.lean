module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.ConstantModuleFiltrationUnconditional

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The constant sheaf `Λₙ` is filtered by `n+1` copies of `const(𝔽_ℓ)`

Auxiliary lemmas for `constantSheaf_simple_filtration` (CS-E L2'):

* `ConstantSimpleFiltration.subobjectMap`: an exact functor transports a step of a chain of
  subobjects (quotient `Q`) to a step with quotient `F.obj Q`;
* `exists_residue_chain`: the chain `(ℓᵏ) ⊆ ℤ/ℓⁿ⁺¹` of ideals has successive quotients `𝔽_ℓ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DirichletWeylBound.CharSum.ConstantSimpleFiltration

/-! ### Transport of a chain along an exact functor -/

section Transport

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (F : C ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The image of a subobject under a functor preserving monomorphisms. -/
noncomputable def subobjectMap {N : C} (a : Subobject N) : Subobject (F.obj N) :=
  Subobject.mk (F.map a.arrow)

theorem subobjectMap_step {N : C} {a b : Subobject N} (h : a ≤ b) {Q : C}
    (e : cokernel (a.ofLE b h) ≅ Q) :
    ∃ h' : subobjectMap F a ≤ subobjectMap F b,
      Nonempty (cokernel ((subobjectMap F a).ofLE (subobjectMap F b) h') ≅ F.obj Q) := by
  obtain ⟨h', ⟨e'⟩⟩ := Stacks.EtaleCohomology.exists_cokernel_ofLE_iso_of_comm
    (u := F.map a.arrow) (v := F.map b.arrow) (F.map (a.ofLE b h))
    (by rw [← F.map_comp, Subobject.ofLE_arrow])
  exact ⟨h', ⟨e' ≪≫ (PreservesCokernel.iso F _).symm ≪≫ F.mapIso e⟩⟩

theorem isZero_subobjectMap {N : C} {a : Subobject N} (ha : IsZero (Subobject.underlying.obj a)) :
    IsZero (Subobject.underlying.obj (subobjectMap F a)) :=
  (F.map_isZero ha).of_iso (Subobject.underlyingIso _)

theorem isIso_subobjectMap_arrow {N : C} {a : Subobject N} (ha : IsIso a.arrow) :
    IsIso (subobjectMap F a).arrow := by
  have : IsIso (F.map a.arrow) := inferInstance
  unfold subobjectMap
  rw [← Subobject.underlyingIso_hom_comp_eq_mk]
  infer_instance

end Transport

/-! ### The chain of ideals `(ℓᵏ) ⊆ ℤ/ℓⁿ⁺¹` -/

section Modules

variable (ℓ n : ℕ) [Fact ℓ.Prime]

/-- `ℓᵏ x = ℓᵏ⁺¹ y` in `ℤ/ℓⁿ⁺¹` with `k ≤ n` forces `ℓ ∣ x`. -/
theorem dvd_of_pow_mul_eq {k : ℕ} (hk : k ≤ n) (x y : ZMod (ℓ ^ (n + 1)))
    (h : (ℓ : ZMod (ℓ ^ (n + 1))) ^ k * x = (ℓ : ZMod (ℓ ^ (n + 1))) ^ (k + 1) * y) :
    (ℓ : ZMod (ℓ ^ (n + 1))) ∣ x := by
  have hℓ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  have h0 : (((ℓ : ℤ) ^ k * (a - ℓ * b) : ℤ) : ZMod (ℓ ^ (n + 1))) = 0 := by
    push_cast
    linear_combination h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have h1 : (ℓ : ℤ) ^ k * (ℓ : ℤ) ^ (n + 1 - k) ∣ (ℓ : ℤ) ^ k * (a - ℓ * b) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    exact_mod_cast h0
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero k hℓ)).1 h1
  have h3 : (ℓ : ℤ) ∣ a - ℓ * b :=
    (dvd_pow_self _ (by omega : n + 1 - k ≠ 0)).trans h2
  have h4 : (ℓ : ℤ) ∣ a := by
    have := dvd_add h3 (dvd_mul_right (ℓ : ℤ) b)
    simpa using this
  obtain ⟨c, rfl⟩ := h4
  exact ⟨(c : ZMod (ℓ ^ (n + 1))), by push_cast; rfl⟩

local notation "Λ" => ZMod (ℓ ^ (n + 1))

/-- The submodule `(ℓᵏ)` of `Λₙ` (lifted to `ULift`). -/
def pw (k : ℕ) : Submodule Λ (ULift.{u + 1} Λ) :=
  LinearMap.range (LinearMap.lsmul Λ (ULift.{u + 1} Λ) ((ℓ : Λ) ^ k))

omit [Fact (Nat.Prime ℓ)] in
theorem pw_succ_le (k : ℕ) : pw.{u} ℓ n (k + 1) ≤ pw.{u} ℓ n k := by
  rintro _ ⟨y, rfl⟩
  exact ⟨(ℓ : Λ) • y, by simp [pow_succ, mul_smul, mul_comm]⟩

/-- The quotient `(ℓᵏ)/(ℓᵏ⁺¹)`. -/
abbrev Qt (k : ℕ) : Type (u + 1) :=
  ↥(pw.{u} ℓ n k) ⧸ LinearMap.range (Submodule.inclusion (pw_succ_le.{u} ℓ n k))

/-- Multiplication by `ℓᵏ` onto the quotient `(ℓᵏ)/(ℓᵏ⁺¹)`. -/
def psi (k : ℕ) : ULift.{u + 1} Λ →ₗ[Λ] Qt.{u} ℓ n k :=
  (LinearMap.range (Submodule.inclusion (pw_succ_le.{u} ℓ n k))).mkQ ∘ₗ
    (LinearMap.lsmul Λ (ULift.{u + 1} Λ) ((ℓ : Λ) ^ k)).codRestrict (pw.{u} ℓ n k)
      (fun x => ⟨x, rfl⟩)

theorem psi_eq_zero_iff {k : ℕ} (hk : k ≤ n) (y : ULift.{u + 1} Λ) :
    psi.{u} ℓ n k y = 0 ↔ (ℓ : Λ) ∣ y.down := by
  unfold psi
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    have h1 : (z : ULift.{u + 1} Λ) = (ℓ : Λ) ^ k • y := congrArg Subtype.val hz
    obtain ⟨y', hy'⟩ := z.2
    have h2 : (ℓ : Λ) ^ (k + 1) • y' = (ℓ : Λ) ^ k • y := by
      simpa [h1] using hy'
    refine dvd_of_pow_mul_eq ℓ n hk _ y'.down ?_
    have := congrArg ULift.down h2
    simpa using this.symm
  · rintro ⟨t, ht⟩
    refine ⟨⟨(ℓ : Λ) ^ (k + 1) • ULift.up t, ⟨ULift.up t, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    apply ULift.ext
    change ((ℓ : Λ) ^ (k + 1) • ULift.up.{u + 1} t).down = ((ℓ : Λ) ^ k • y).down
    simp only [ULift.smul_down, smul_eq_mul, ht]
    ring

theorem psi_surjective (k : ℕ) : Function.Surjective (psi.{u} ℓ n k) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H z =>
    obtain ⟨y, hy⟩ := z.2
    exact ⟨y, by
      unfold psi
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
      congr 1
      exact Subtype.ext hy⟩

/-- The map `𝔽_ℓ → (ℓᵏ)/(ℓᵏ⁺¹)`, `x ↦ ℓᵏ x`. -/
noncomputable def quotMap {k : ℕ} (hk : k ≤ n) :
    ULift.{u + 1} (Λ ⧸ Ideal.span {((ℓ : ℕ) : Λ)}) →ₗ[Λ] Qt.{u} ℓ n k :=
  (Submodule.liftQ (Ideal.span {((ℓ : ℕ) : Λ)}) ((psi.{u} ℓ n k) ∘ₗ
      (ULift.moduleEquiv (R := Λ) (M := Λ)).symm.toLinearMap) (by
    intro x hx
    rw [LinearMap.mem_ker]
    exact (psi_eq_zero_iff ℓ n hk (ULift.up x)).2 (Ideal.mem_span_singleton.1 hx))) ∘ₗ
    (ULift.moduleEquiv (R := Λ) (M := Λ ⧸ Ideal.span {((ℓ : ℕ) : Λ)})).toLinearMap

theorem quotMap_up_mk {k : ℕ} (hk : k ≤ n) (a : Λ) :
    quotMap.{u} ℓ n hk (ULift.up (Submodule.Quotient.mk a)) = psi.{u} ℓ n k (ULift.up a) := rfl

/-- `(ℓᵏ)/(ℓᵏ⁺¹) ≅ 𝔽_ℓ` as `Λₙ`-modules, for `k ≤ n`. -/
noncomputable def quotEquiv {k : ℕ} (hk : k ≤ n) :
    ULift.{u + 1} (Λ ⧸ Ideal.span {((ℓ : ℕ) : Λ)}) ≃ₗ[Λ] Qt.{u} ℓ n k :=
  LinearEquiv.ofBijective (quotMap.{u} ℓ n hk) (by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro q hq
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ q.down
      have hq' : quotMap.{u} ℓ n hk (ULift.up (Submodule.Quotient.mk a)) = 0 := by
        rw [ha]; exact hq
      rw [quotMap_up_mk] at hq'
      have h := (psi_eq_zero_iff ℓ n hk _).1 hq'
      have : (Submodule.Quotient.mk a : Λ ⧸ Ideal.span {((ℓ : ℕ) : Λ)}) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton.2 h)
      apply ULift.ext
      simpa [← ha] using this
    · intro q
      obtain ⟨y, rfl⟩ := psi_surjective.{u} ℓ n k q
      exact ⟨ULift.up (Submodule.Quotient.mk y.down), rfl⟩)

/-- `Λₙ` as a `Λₙ`-module (lifted to `Type (u + 1)`). -/
abbrev modN : ModuleCat.{u + 1} Λ := ModuleCat.of Λ (ULift.{u + 1} Λ)

/-- `𝔽_ℓ = Λₙ/(ℓ)` as a `Λₙ`-module. -/
abbrev modQ : ModuleCat.{u + 1} Λ :=
  ModuleCat.of Λ (ULift.{u + 1} (Λ ⧸ Ideal.span {((ℓ : ℕ) : Λ)}))

instance (k : ℕ) : Mono (ModuleCat.ofHom (pw.{u} ℓ n k).subtype :
    ModuleCat.of Λ (pw.{u} ℓ n k) ⟶ modN.{u} ℓ n) :=
  ConcreteCategory.mono_of_injective _ (Submodule.injective_subtype _)

/-- The subobject `(ℓᵏ)` of `Λₙ`. -/
noncomputable def sub (k : ℕ) : Subobject (modN.{u} ℓ n) :=
  Subobject.mk (ModuleCat.ofHom (pw.{u} ℓ n k).subtype :
    ModuleCat.of Λ (pw.{u} ℓ n k) ⟶ modN.{u} ℓ n)

theorem sub_step {k : ℕ} (hk : k ≤ n) :
    ∃ h : sub.{u} ℓ n (k + 1) ≤ sub.{u} ℓ n k,
      Nonempty (cokernel ((sub.{u} ℓ n (k + 1)).ofLE (sub.{u} ℓ n k) h) ≅ modQ.{u} ℓ n) := by
  unfold sub
  obtain ⟨h, ⟨e⟩⟩ := Stacks.EtaleCohomology.exists_cokernel_ofLE_iso_of_comm
    (u := (ModuleCat.ofHom (pw.{u} ℓ n (k + 1)).subtype :
      ModuleCat.of Λ (pw.{u} ℓ n (k + 1)) ⟶ modN.{u} ℓ n))
    (v := (ModuleCat.ofHom (pw.{u} ℓ n k).subtype :
      ModuleCat.of Λ (pw.{u} ℓ n k) ⟶ modN.{u} ℓ n))
    (ModuleCat.ofHom (Submodule.inclusion (pw_succ_le.{u} ℓ n k))) rfl
  refine ⟨h, ⟨e ≪≫ ModuleCat.cokernelIsoRangeQuotient
    (ModuleCat.ofHom (Submodule.inclusion (pw_succ_le.{u} ℓ n k))) ≪≫ ?_⟩⟩
  exact (quotEquiv.{u} ℓ n hk).symm.toModuleIso

omit [Fact (Nat.Prime ℓ)] in
theorem isZero_sub_top : IsZero (Subobject.underlying.obj (sub.{u} ℓ n (n + 1))) := by
  have : Subsingleton (pw.{u} ℓ n (n + 1)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have h0 : ∀ x ∈ pw.{u} ℓ n (n + 1), x = 0 := by
      rintro _ ⟨y, rfl⟩
      have : (ℓ : Λ) ^ (n + 1) = 0 := by
        rw [← Nat.cast_pow]; exact ZMod.natCast_self _
      simp [this]
    exact Subtype.ext ((h0 a ha).trans (h0 b hb).symm)
  unfold sub
  exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of Λ (pw.{u} ℓ n (n + 1)))).of_iso
    (Subobject.underlyingIso _)

omit [Fact (Nat.Prime ℓ)] in
theorem isIso_sub_zero {k : ℕ} (hk : k = 0) : IsIso (sub.{u} ℓ n k).arrow := by
  subst hk
  have h : IsIso (ModuleCat.ofHom (pw.{u} ℓ n 0).subtype :
      ModuleCat.of Λ (pw.{u} ℓ n 0) ⟶ modN.{u} ℓ n) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨Submodule.injective_subtype _, fun x => ?_⟩
    exact ⟨⟨x, ⟨x, by simp⟩⟩, rfl⟩
  unfold sub
  rw [← Subobject.underlyingIso_hom_comp_eq_mk]
  infer_instance

/-- The chain `(ℓⁿ⁺¹) = 0 ⊆ (ℓⁿ) ⊆ ⋯ ⊆ (ℓ⁰) = Λₙ`, as a function on `Fin (n + 2)`. -/
noncomputable def chain (i : Fin (n + 2)) : Subobject (modN.{u} ℓ n) := sub.{u} ℓ n (n + 1 - i)

/-- **The ideal chain of `Λₙ`, transported along an exact functor** `F`:
a chain of subobjects of `F Λₙ` from `0` to the whole object whose `n+1` successive quotients
are all `F 𝔽_ℓ`. -/
theorem exists_chain_map {D : Type*} [Category* D] [Abelian D]
    (F : ModuleCat.{u + 1} Λ ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] :
    ∃ S : Fin (n + 2) → Subobject (F.obj (modN.{u} ℓ n)),
      (∀ i : Fin (n + 1), ∃ h : S i.castSucc ≤ S i.succ,
        Nonempty (cokernel ((S i.castSucc).ofLE (S i.succ) h) ≅ F.obj (modQ.{u} ℓ n))) ∧
      IsZero (Subobject.underlying.obj (S 0)) ∧ IsIso (S (Fin.last _)).arrow := by
  refine ⟨fun i => subobjectMap F (chain.{u} ℓ n i), fun i => ?_, ?_, ?_⟩
  · have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.2
    obtain ⟨h, ⟨e⟩⟩ := sub_step.{u} ℓ n (k := n - i) (by omega)
    have e1 : n + 1 - (i.castSucc : ℕ) = n - i + 1 := by rw [Fin.val_castSucc]; omega
    have e2 : n + 1 - (i.succ : ℕ) = n - i := by rw [Fin.val_succ]; omega
    have key : ∀ a b : ℕ, a = n - i + 1 → b = n - i →
        ∃ h : subobjectMap F (sub.{u} ℓ n a) ≤ subobjectMap F (sub.{u} ℓ n b),
          Nonempty (cokernel ((subobjectMap F (sub.{u} ℓ n a)).ofLE
            (subobjectMap F (sub.{u} ℓ n b)) h) ≅ F.obj (modQ.{u} ℓ n)) := by
      rintro a b rfl rfl
      exact subobjectMap_step F h e
    exact key _ _ e1 e2
  · exact isZero_subobjectMap F (by simpa [chain] using isZero_sub_top.{u} ℓ n)
  · exact isIso_subobjectMap_arrow F (isIso_sub_zero.{u} ℓ n (by simp))

end Modules

end DirichletWeylBound.CharSum.ConstantSimpleFiltration
