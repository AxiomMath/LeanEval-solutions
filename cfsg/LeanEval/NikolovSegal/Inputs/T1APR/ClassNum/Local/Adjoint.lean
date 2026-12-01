module

public import LeanEval.NikolovSegal.Inputs.T1APR.ClassNum.Basic
public import LeanEval.NikolovSegal.Inputs.T1APR.ClassNum.Local.Algebra

/-!
# The commutative algebra `F[g]` and adjoints (step D2)

For an isometry `g` of an `ε`-hermitian form `B`, let `A = F[g] ⊆ End V`.  Every `a ∈ A` has an
adjoint `ā ∈ A` (`B (a u) w = B u (ā w)`); `g⁻¹ ∈ A`.  A `g`-stable subspace is `A`-stable, and
`twoGen g v w = A v + A w`.
-/

@[expose] public section

open Polynomial

namespace NikolovSegal.KeyThm.T1.ClassNum

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
variable {σ : F →+* F} {ε : F} {B : V →ₗ[F] V →ₛₗ[σ] F}

/-- `b` is an adjoint of `a` for `B`. -/
def IsAdj (B : V →ₗ[F] V →ₛₗ[σ] F) (a b : Module.End F V) : Prop :=
  ∀ u w, B (a u) w = B u (b w)

theorem IsAdj.mul {a b c d : Module.End F V} (h1 : IsAdj B a b) (h2 : IsAdj B c d) :
    IsAdj B (a * c) (d * b) := fun u w => by
  simp only [Module.End.mul_apply]; rw [h1, h2]

theorem IsAdj.add {a b c d : Module.End F V} (h1 : IsAdj B a b) (h2 : IsAdj B c d) :
    IsAdj B (a + c) (b + d) := fun u w => by
  simp only [LinearMap.add_apply, map_add, h1 u w, h2 u w]

theorem IsAdj.pow {a b : Module.End F V} (h : IsAdj B a b) (n : ℕ) : IsAdj B (a ^ n) (b ^ n) := by
  induction n with
  | zero => intro u w; simp
  | succ n ih => rw [pow_succ', pow_succ]; exact h.mul ih

theorem isAdj_algebraMap (hB : IsEpsHermitian σ ε B) (c : F) :
    IsAdj B (algebraMap F (Module.End F V) c) (algebraMap F (Module.End F V) (σ c)) :=
  fun u w => by
    simp [Algebra.algebraMap_eq_smul_one, hB.invol]

theorem IsAdj.symm (hB : IsEpsHermitian σ ε B) {a b : Module.End F V} (h : IsAdj B a b) :
    IsAdj B b a := fun u w => by
  rw [hB.symm, ← h, ← hB.symm]

variable (g : V ≃ₗ[F] V)

/-- The commutative algebra `F[g]` inside `End V`. -/
abbrev adjA : Subalgebra F (Module.End F V) := Algebra.adjoin F {(g : Module.End F V)}

variable [FiniteDimensional F V]

theorem isAdj_G (hg : IsIsometry B g) :
    IsAdj B (g : Module.End F V) (g.symm : Module.End F V) := fun u w => by
  have := hg u (g.symm w); simpa using this

theorem isAdj_Gi (hg : IsIsometry B g) :
    IsAdj B (g.symm : Module.End F V) (g : Module.End F V) := fun u w => by
  have := hg (g.symm u) w; simpa using this.symm

theorem G_mem_adjA : (g : Module.End F V) ∈ adjA g := Algebra.subset_adjoin rfl

theorem Gi_mem_adjA : (g.symm : Module.End F V) ∈ adjA g := inv_mem_adjoin g

theorem aeval_mem_adjA (p : F[X]) : aeval (g : Module.End F V) p ∈ adjA g :=
  Polynomial.aeval_mem_adjoin_singleton _ _

/-- Every element of `F[g]` has an adjoint in `F[g]`. -/
theorem exists_isAdj_mem (hB : IsEpsHermitian σ ε B) (hg : IsIsometry B g) {a : Module.End F V}
    (ha : a ∈ adjA g) : ∃ b ∈ adjA g, IsAdj B a b := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨_, Gi_mem_adjA g, isAdj_G g hg⟩
  | algebraMap c =>
    exact ⟨algebraMap F _ (σ c), Subalgebra.algebraMap_mem _ _, isAdj_algebraMap hB c⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, hb1, h1⟩ := hx
    obtain ⟨b2, hb2, h2⟩ := hy
    exact ⟨b1 + b2, add_mem hb1 hb2, h1.add h2⟩
  | mul x y _ _ hx hy =>
    obtain ⟨b1, hb1, h1⟩ := hx
    obtain ⟨b2, hb2, h2⟩ := hy
    exact ⟨b2 * b1, mul_mem hb2 hb1, h1.mul h2⟩

theorem adjA_comm {a b : Module.End F V} (ha : a ∈ adjA g) (hb : b ∈ adjA g) : a * b = b * a := by
  have ha' : a ∈ Algebra.adjoin F {(g : Module.End F V)} := ha
  have hb' : b ∈ Algebra.adjoin F {(g : Module.End F V)} := hb
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha' hb'
  obtain ⟨p, rfl⟩ := ha'
  obtain ⟨q, rfl⟩ := hb'
  rw [← map_mul, ← map_mul, mul_comm]

theorem adjA_eq_adjoin_symm : adjA g = Algebra.adjoin F {(g.symm : Module.End F V)} := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact inv_mem_adjoin g.symm
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact Gi_mem_adjA g

theorem mem_adjA_iff_symm (a : Module.End F V) :
    a ∈ adjA g ↔ ∃ p : F[X], aeval (g.symm : Module.End F V) p = a := by
  rw [adjA_eq_adjoin_symm]
  rw [Algebra.adjoin_singleton_eq_range_aeval]; rfl

theorem mem_adjA_iff (a : Module.End F V) :
    a ∈ adjA g ↔ ∃ p : F[X], aeval (g : Module.End F V) p = a := by
  show a ∈ Algebra.adjoin F {(g : Module.End F V)} ↔ _
  rw [Algebra.adjoin_singleton_eq_range_aeval]; rfl

/-- A `g`-stable subspace is stable under `F[g]`. -/
theorem mem_of_mem_adjA {U : Submodule F V} (hU : ∀ x ∈ U, g x ∈ U) {a : Module.End F V}
    (ha : a ∈ adjA g) {u : V} (hu : u ∈ U) : a u ∈ U := by
  have key : ∀ a, a ∈ adjA g → ∀ u, u ∈ U → a u ∈ U := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact fun u hu => hU u hu
    | algebraMap c =>
      intro u hu
      rw [Algebra.algebraMap_eq_smul_one]
      exact U.smul_mem c hu
    | add x y _ _ hx hy => intro u hu; simpa using U.add_mem (hx u hu) (hy u hu)
    | mul x y _ _ hx hy => intro u hu; exact hx _ (hy u hu)
  exact key a ha u hu

theorem NondegOn.right (hB : IsEpsHermitian σ ε B) {W : Submodule F V} (hW : NondegOn B W)
    {u : V} (hu : u ∈ W) (h : ∀ w ∈ W, B w u = 0) : u = 0 :=
  hW u hu fun w hw => by rw [hB.symm, h w hw]; simp

theorem coe_pow_apply (n : ℕ) (v : V) : ((g : Module.End F V) ^ n) v = (g ^ n) v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih]; rfl

theorem aeval_apply_mem_span (p : F[X]) (v : V) :
    aeval (g : Module.End F V) p v ∈ Submodule.span F (Set.range fun n : ℕ => (g ^ n) v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, coe_pow_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- `twoGen g v w = F[g] v + F[g] w`. -/
theorem mem_twoGen_iff (v w x : V) :
    x ∈ twoGen g v w ↔ ∃ a ∈ adjA g, ∃ b ∈ adjA g, x = a v + b w := by
  constructor
  · intro hx
    let S : Submodule F V :=
      { carrier := {x | ∃ a ∈ adjA g, ∃ b ∈ adjA g, x = a v + b w}
        add_mem' := by
          rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
          exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by simp; abel⟩
        zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, b, hb, rfl⟩
          exact ⟨c • a, Subalgebra.smul_mem _ ha c, c • b, Subalgebra.smul_mem _ hb c, by simp⟩ }
    have : twoGen g v w ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · exact ⟨(g : Module.End F V) ^ n, pow_mem (G_mem_adjA g) n, 0, zero_mem _,
          by simp [coe_pow_apply]⟩
      · exact ⟨0, zero_mem _, (g : Module.End F V) ^ n, pow_mem (G_mem_adjA g) n,
          by simp [coe_pow_apply]⟩
    exact this hx
  · rintro ⟨a, ha, b, hb, rfl⟩
    have := (mem_adjA_iff g a).mp ha
    have := (mem_adjA_iff g b).mp hb
    obtain ⟨p, rfl⟩ := (mem_adjA_iff g a).mp ha
    obtain ⟨q, rfl⟩ := (mem_adjA_iff g b).mp hb
    exact add_mem
      (Submodule.span_mono Set.subset_union_left (aeval_apply_mem_span g p v))
      (Submodule.span_mono Set.subset_union_right (aeval_apply_mem_span g q w))

theorem twoGen_stable_adjA {v w x : V} (hx : x ∈ twoGen g v w) {a : Module.End F V} (ha : a ∈ adjA g) :
    a x ∈ twoGen g v w := by
  obtain ⟨c, hc, d, hd, rfl⟩ := (mem_twoGen_iff g v w x).mp hx
  refine (mem_twoGen_iff g v w _).mpr ⟨a * c, mul_mem ha hc, a * d, mul_mem ha hd, ?_⟩
  simp

theorem mem_twoGen_self_left (v w : V) : v ∈ twoGen g v w :=
  (mem_twoGen_iff g v w v).mpr ⟨1, one_mem _, 0, zero_mem _, by simp⟩

/-- Socle criterion for nondegeneracy: it suffices to test elements killed by an irreducible
factor of a polynomial killing `U`. -/
theorem nondegOn_of_socle (hB : IsEpsHermitian σ ε B) (hg : IsIsometry B g) {U : Submodule F V}
    (hU : ∀ a ∈ adjA g, ∀ u ∈ U, a u ∈ U) {p : F[X]} (hp : p ≠ 0)
    (hpU : ∀ u ∈ U, aeval (g : Module.End F V) p u = 0)
    (H : ∀ h : F[X], Irreducible h → h ∣ p → ∀ s ∈ U, aeval (g : Module.End F V) h s = 0 →
      (∀ u ∈ U, B s u = 0) → s = 0) : NondegOn B U := by
  intro s hs hsU
  by_contra hs0
  obtain ⟨h, hh, hdvd, r, hr0, hhr⟩ :=
    exists_irreducible_aeval_eq_zero (g : Module.End F V) hs0 _ rfl hp (hpU s hs)
  have hrU : aeval (g : Module.End F V) r s ∈ U := hU _ (aeval_mem_adjA g r) s hs
  refine hr0 (H h hh hdvd _ hrU hhr fun u hu => ?_)
  obtain ⟨b, hb, hab⟩ := exists_isAdj_mem g hB hg (aeval_mem_adjA g r)
  rw [hab, hsU _ (hU b hb u hu)]

end NikolovSegal.KeyThm.T1.ClassNum
