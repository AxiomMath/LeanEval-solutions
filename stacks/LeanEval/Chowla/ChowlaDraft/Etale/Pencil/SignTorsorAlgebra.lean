module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Sign torsors: `Λ^Z / Λ ≅` anti-invariants of `Λ^Y`

Linear-algebra core of the stalk computation of `coordKummerMap`.

`Y` carries commuting (indexed by a finite type `ι`, e.g. `Fin r`) involutions `s i` which generate (starting from `y0`) all of `Y`
(for `r = 0`: `Y` is a point), `Z = {z0, σ z0}` has an involution `σ`, and `q : Y → Z` satisfies
`q (s i y) = σ (q y)`.  For an abelian group `M` we show that
`Φ f = fun y ↦ f (q y) - f (σ (q y))` has kernel the constants and range
`A = {F | ∀ i y, F (s i y) = -F y}`, hence `(Z → M) / const ≃+ A`; and if `2` is invertible on
the `Λ`-module `M`, `A` is the range of the idempotent `e = ∏ᵢ h • (1 - sᵢ^*)`, `h = 1/2`.

Only transitivity (not freeness) of the action is needed; `SignTorsorData.gen_of_surjective`
derives it from the simply-transitive formulation.
-/

@[expose] public section

namespace ChowlaDraft.Pencil.SignTorsor

/-- Data of a sign torsor `Y → Z` indexed by `ι` of commuting involutions. -/
structure SignTorsorData (Y Z : Type*) (ι : Type*) where
  /-- the involutions of `Y` -/
  s : ι → Equiv.Perm Y
  /-- the involution of `Z` -/
  σ : Equiv.Perm Z
  /-- the equivariant map -/
  q : Y → Z
  y0 : Y
  z0 : Z
  s_s : ∀ i y, s i (s i y) = y
  s_comm : ∀ i j y, s i (s j y) = s j (s i y)
  /-- transitivity: every subset containing `y0` and stable under all `s i` is everything -/
  gen : ∀ S : Set Y, y0 ∈ S → (∀ i y, y ∈ S → s i y ∈ S) → ∀ y, y ∈ S
  σ_σ : ∀ z, σ (σ z) = z
  z_ne : z0 ≠ σ z0
  z_cases : ∀ z, z = z0 ∨ z = σ z0
  q_s : ∀ i y, q (s i y) = σ (q y)

namespace SignTorsorData

variable {Y Z : Type*} {ι : Type*} (D : SignTorsorData Y Z ι)

/-- Transitivity from the simply-transitive formulation `v ↦ (∏ sᵢ^{vᵢ}) y0` surjective. -/
theorem gen_of_surjective [Fintype ι] (s : ι → Equiv.Perm Y) (y0 : Y)
    (h : Function.Surjective fun v : ι → ZMod 2 =>
      (((Finset.univ : Finset ι).toList).map fun i => s i ^ (v i).val).prod y0)
    (S : Set Y) (h0 : y0 ∈ S) (hS : ∀ i y, y ∈ S → s i y ∈ S) : ∀ y, y ∈ S := by
  have hpow : ∀ i (n : ℕ) y, y ∈ S → (s i ^ n) y ∈ S := by
    intro i n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [pow_succ]; exact ih _ (hS i y hy) |> fun h => by simpa using h
  have hlist : ∀ (L : List ι) (v : ι → ZMod 2),
      (L.map fun i => s i ^ (v i).val).prod y0 ∈ S := by
    intro L v
    induction L with
    | nil => simpa using h0
    | cons a L ih =>
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply]
      exact hpow a _ _ ih
  intro y
  obtain ⟨v, rfl⟩ := h y
  exact hlist _ v

/-- `Φ f = fun y ↦ f (q y) - f (σ (q y))`. -/
def Phi (M : Type*) [AddCommGroup M] : (Z → M) →+ (Y → M) :=
  AddMonoidHom.mk' (fun f y => f (D.q y) - f (D.σ (D.q y))) (by
    intro f g; ext y; simp only [Pi.add_apply]; abel)

/-- Pointwise formula for `Φ`. -/
theorem Phi_apply {M : Type*} [AddCommGroup M] (f : Z → M) (y : Y) :
    D.Phi M f y = f (D.q y) - f (D.σ (D.q y)) := rfl

/-- The anti-invariants `{F | F ∘ sᵢ = -F}`. -/
def antiInv (M : Type*) [AddCommGroup M] : AddSubgroup (Y → M) where
  carrier := {F | ∀ i y, F (D.s i y) = -F y}
  zero_mem' := by intro i y; simp
  add_mem' := by intro F G hF hG i y; simp [hF i y, hG i y, add_comm]
  neg_mem' := by intro F hF i y; simp [hF i y]

/-- Membership in the anti-invariants, unfolded. -/
theorem mem_antiInv {M : Type*} [AddCommGroup M] (F : Y → M) :
    F ∈ D.antiInv M ↔ ∀ i y, F (D.s i y) = -F y := Iff.rfl

/-- The constant functions `Z → M`. -/
def constSubgroup (Z M : Type*) [AddCommGroup M] : AddSubgroup (Z → M) where
  carrier := {f | ∃ m, f = fun _ => m}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩
  neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, rfl⟩

/-- Membership in the constant functions, unfolded. -/
theorem mem_constSubgroup {Z M : Type*} [AddCommGroup M] (f : Z → M) :
    f ∈ constSubgroup Z M ↔ ∃ m, f = fun _ => m := Iff.rfl

/-- `Φ f` is anti-invariant under every `sᵢ`. -/
theorem Phi_mem_antiInv {M : Type*} [AddCommGroup M] (f : Z → M) :
    D.Phi M f ∈ D.antiInv M := by
  intro i y
  simp only [Phi_apply, D.q_s, D.σ_σ]
  rw [neg_sub]

theorem q_ne : D.q D.y0 ≠ D.σ (D.q D.y0) := by
  rcases D.z_cases (D.q D.y0) with h | h
  · rw [h]; exact D.z_ne
  · rw [h, D.σ_σ]; exact D.z_ne.symm

theorem cases_of {w : Z} (hw : w = D.z0 ∨ w = D.σ D.z0) (z : Z) : z = w ∨ z = D.σ w := by
  rcases hw with h1 | h1 <;> rcases D.z_cases z with h2 | h2 <;> simp [h1, h2, D.σ_σ]

/-- (1) The kernel of `Φ` is the constants. -/
theorem ker_phi (M : Type*) [AddCommGroup M] :
    (D.Phi M).ker = constSubgroup Z M := by
  ext f
  rw [AddMonoidHom.mem_ker, mem_constSubgroup]
  constructor
  · intro h
    have h0 := congrFun h D.y0
    simp only [Phi_apply, Pi.zero_apply, sub_eq_zero] at h0
    refine ⟨f (D.q D.y0), ?_⟩
    ext z
    rcases D.cases_of (w := D.q D.y0) (D.z_cases _) z with hz | hz
    · simp [hz]
    · simp [hz, h0]
  · rintro ⟨m, rfl⟩
    ext y
    simp [Phi_apply]

/-- (2) The range of `Φ` is the anti-invariants. -/
theorem range_phi (M : Type*) [AddCommGroup M] :
    (D.Phi M).range = D.antiInv M := by
  classical
  ext F
  constructor
  · rintro ⟨f, rfl⟩; exact D.Phi_mem_antiInv f
  · intro hF
    refine ⟨fun z => if z = D.q D.y0 then F D.y0 else 0, ?_⟩
    funext y
    refine D.gen {y | D.Phi M (fun z => if z = D.q D.y0 then F D.y0 else 0) y = F y} ?_ ?_ y
    · simp [Phi_apply, D.q_ne.symm]
    · intro i y hy
      have h1 := D.Phi_mem_antiInv (fun z => if z = D.q D.y0 then F D.y0 else 0) i y
      simp only [Set.mem_setOf_eq] at hy ⊢
      rw [h1, hy, hF i y]

/-- (4) `(Z → M)/const ≃+ A`. -/
noncomputable def quotEquiv (M : Type*) [AddCommGroup M] :
    ((Z → M) ⧸ constSubgroup Z M) ≃+ D.antiInv M :=
  (QuotientAddGroup.quotientAddEquivOfEq (D.ker_phi M).symm).trans
    ((QuotientAddGroup.quotientKerEquivRange (D.Phi M)).trans
      (AddEquiv.addSubgroupCongr (D.range_phi M)))

section Idem

variable [Fintype ι] {Λ M : Type*} [CommRing Λ] [AddCommGroup M] [Module Λ M]

/-- `sᵢ^*F = F ∘ sᵢ`. -/
def sPull (i : ι) : Module.End Λ (Y → M) := LinearMap.funLeft Λ M (D.s i)

/-- The factor `h • (1 - sᵢ^*)`. -/
def factor (h : Λ) (i : ι) : Module.End Λ (Y → M) := h • (1 - D.sPull i)

/-- The idempotent `e = ∏ᵢ h • (1 - sᵢ^*)` (`h = 1/2`; cf. `coordIdem`). -/
noncomputable def e (h : Λ) : Module.End Λ (Y → M) := (((Finset.univ : Finset ι).toList).map (D.factor (M := M) h)).prod

/-- Pointwise formula for the factor `h • (1 - sᵢ^*)`. -/
theorem factor_apply (h : Λ) (i : ι) (F : Y → M) (y : Y) :
    D.factor h i F y = h • (F y - F (D.s i y)) := rfl

theorem sPull_factor_self (h : Λ) (i : ι) (G : Y → M) :
    D.sPull (Λ := Λ) i (D.factor h i G) = -D.factor h i G := by
  ext y
  simp [sPull, factor_apply, D.s_s, ← smul_neg]

theorem sPull_factor_comm (h : Λ) (i j : ι) (G : Y → M) :
    D.sPull (Λ := Λ) j (D.factor h i G) = D.factor h i (D.sPull (Λ := Λ) j G) := by
  ext y
  simp [sPull, factor_apply, D.s_comm]

theorem sPull_prod (h : Λ) (j : ι) (L : List ι) (hj : j ∈ L) (F : Y → M) :
    D.sPull (Λ := Λ) (M := M) j (((L.map (D.factor h)).prod : Module.End Λ (Y → M)) F) =
      -((L.map (D.factor h)).prod : Module.End Λ (Y → M)) F := by
  induction L with
  | nil => simp at hj
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rcases List.mem_cons.1 hj with rfl | hj
    · exact D.sPull_factor_self h _ _
    · rw [D.sPull_factor_comm, ih hj, map_neg]

theorem factor_fix {h : Λ} (hh : 2 * h = 1) {F : Y → M} (hF : F ∈ D.antiInv M) (i : ι) :
    D.factor h i F = F := by
  ext y
  rw [factor_apply, hF i y, sub_neg_eq_add, ← two_smul Λ (F y), smul_smul, mul_comm, hh,
    one_smul]

theorem prod_fix {h : Λ} (hh : 2 * h = 1) {F : Y → M} (hF : F ∈ D.antiInv M)
    (L : List ι) : ((L.map (D.factor h)).prod : Module.End Λ (Y → M)) F = F := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
    exact D.factor_fix hh hF a

/-- `e` fixes every anti-invariant (so is idempotent with range inside `A`). -/
theorem e_apply_of_mem {h : Λ} (hh : 2 * h = 1) {F : Y → M} (hF : F ∈ D.antiInv M) :
    D.e h F = F := D.prod_fix hh hF _

/-- `e F` is anti-invariant under every `sᵢ`. -/
theorem e_mem (h : Λ) (F : Y → M) : D.e h F ∈ D.antiInv M := by
  intro j y
  have := congrFun (D.sPull_prod (M := M) h j ((Finset.univ : Finset ι).toList) (Finset.mem_toList.2 (Finset.mem_univ j)) F) y
  exact this

/-- (3) With `2 * h = 1`, `A` is the range of `e = ∏ᵢ h • (1 - sᵢ^*)`. -/
theorem range_e {h : Λ} (hh : 2 * h = 1) :
    Set.range (D.e (M := M) h) = (D.antiInv M : Set (Y → M)) := by
  ext F
  constructor
  · rintro ⟨G, rfl⟩; exact D.e_mem h G
  · intro hF; exact ⟨F, D.e_apply_of_mem hh hF⟩

/-- For `2 * h = 1`, `e` is idempotent. -/
theorem e_idem {h : Λ} (hh : 2 * h = 1) :
    D.e (M := M) h * D.e h = D.e h := by
  ext1 F
  exact D.e_apply_of_mem hh (D.e_mem h F)

end Idem

end SignTorsorData

end ChowlaDraft.Pencil.SignTorsor
