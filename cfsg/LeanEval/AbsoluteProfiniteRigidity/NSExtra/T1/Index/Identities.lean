module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Defs

/-!
# T1: identities for twisted commutators (NS12 Lemmas 4.6, 4.7)

Automorphisms act on the left here (`x^α` of the paper is `α x`), so the order of multiplication of
automorphisms is reversed compared to the paper.  All identities are stated as the existence of
a bijection of the variables together with explicit correction terms.

* `exists_mul_twistComm` (Lemma 4.7): `z * T_{α,β}(p) = T_{α,β}(φ p) * θ z`.
* `exists_merge_first` (Lemma 4.6, first form): `T_{a,b} T_{a',b'} = A · T_{a'a, b'} · B`.
* `exists_merge_second` (Lemma 4.6, second form): `T_{a,b} T_{a',b'} = A · T_{a, b'b} · B`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Index`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Lemmas 4.6, 4.7.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

variable {S : Type u} [Group S]

/-- The automorphism `θ = β α⁻¹ β⁻¹ α` by which `z` is twisted when passing through `T_{α,β}`. -/
def passAut (α β : MulAut S) : MulAut S := β * α⁻¹ * β⁻¹ * α

/-- The bijection `(x, y) ↦ (a x z⁻¹, α a · y · a⁻¹)` of Lemma 4.7. -/
def shiftEquiv (α : MulAut S) (a z : S) : S × S ≃ S × S where
  toFun p := (a * p.1 * z⁻¹, α a * p.2 * a⁻¹)
  invFun q := (a⁻¹ * q.1 * z, (α a)⁻¹ * q.2 * a)
  left_inv p := by ext <;> simp [mul_assoc]
  right_inv q := by ext <;> simp [mul_assoc]

/-- Characteristic identity of `shiftEquiv` (Lemma 4.7): `z · T_{α,β}(p) = T_{α,β}(shiftEquiv p) · β a` when `β (α a) = α z`. -/
theorem shiftEquiv_spec (α β : MulAut S) (a z : S) (ha : β (α a) = α z) (p : S × S) :
    z * twistComm α β p.1 p.2 =
      twistComm α β (shiftEquiv α a z p).1 (shiftEquiv α a z p).2 * β a := by
  obtain ⟨x, y⟩ := p
  simp only [shiftEquiv, Equiv.coe_fn_mk, twistComm, map_mul, map_inv, ha]
  group

/-- **NS12 Lemma 4.7**: moving `z` to the right through a twisted commutator `T_{α,β}`
costs a bijection `φ` of the variables, and turns `z` into `θ z`, `θ = β α⁻¹ β⁻¹ α`. -/
theorem exists_mul_twistComm (α β : MulAut S) (z : S) :
    ∃ φ : S × S ≃ S × S, ∀ p, z * twistComm α β p.1 p.2 =
      twistComm α β (φ p).1 (φ p).2 * passAut α β z := by
  refine ⟨shiftEquiv α (α⁻¹ (β⁻¹ (α z))) z, fun p => ?_⟩
  have ha : β (α (α⁻¹ (β⁻¹ (α z)))) = α z := by
    rw [MulAut.apply_inv_self, MulAut.apply_inv_self]
  rw [shiftEquiv_spec α β _ z ha]
  rfl

/-- Auxiliary element in the first merging identity. -/
def mergeU (a b a' b' : MulAut S) (x₂ z : S) : S := (a' * a)⁻¹ (a' (b x₂) * b' (a' z))

/-- Characteristic identity of `mergeU` (Lemma 4.6, first form). -/
theorem mergeU_spec (a b a' b' : MulAut S) (x₂ z : S) :
    a' (a (mergeU a b a' b' x₂ z)) = a' (b x₂) * b' (a' z) := by
  have : (a' * a) ((a' * a)⁻¹ (a' (b x₂) * b' (a' z))) = a' (b x₂) * b' (a' z) := by simp
  simpa [mergeU] using this

/-- The bijection of the first form of Lemma 4.6, `(p, q) ↦ (ν, (s, t))`. -/
def mergeFirstEquiv (a b a' b' : MulAut S) : (S × S) × (S × S) ≃ (S × S) × (S × S) where
  toFun pq :=
    let z := pq.2.1 * (a pq.1.1 * b pq.1.2)⁻¹
    ((pq.1.2, z), (pq.1.1 * mergeU a b a' b' pq.1.2 z, (a' z)⁻¹ * pq.2.2 * z * pq.1.2))
  invFun r :=
    let x₁ := r.2.1 * (mergeU a b a' b' r.1.1 r.1.2)⁻¹
    ((x₁, r.1.1), (r.1.2 * (a x₁ * b r.1.1), a' r.1.2 * r.2.2 * r.1.1⁻¹ * r.1.2⁻¹))
  left_inv := by
    rintro ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩
    ext <;> simp [mul_assoc]
  right_inv := by
    rintro ⟨⟨x₂, z⟩, ⟨s, t⟩⟩
    ext <;> simp [mul_assoc]

/-- **NS12 Lemma 4.6 (first form)**: `T_{a,b}(p) T_{a',b'}(q) = A(ν) T_{a'a,b'}(s,t) B(ν)`,
where `(p, q) ↦ (ν, (s, t))` is a bijection. -/
theorem exists_merge_first (a b a' b' : MulAut S) :
    ∃ (M : (S × S) × (S × S) ≃ (S × S) × (S × S)) (A B : S × S → S), ∀ pq,
      twistComm a b pq.1.1 pq.1.2 * twistComm a' b' pq.2.1 pq.2.2 =
        A (M pq).1 * twistComm (a' * a) b' (M pq).2.1 (M pq).2.2 * B (M pq).1 := by
  refine ⟨mergeFirstEquiv a b a' b', fun ν => mergeU a b a' b' ν.1 ν.2,
    fun ν => (b' (ν.2 * ν.1))⁻¹, ?_⟩
  rintro ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩
  have hu := mergeU_spec a b a' b' x₂ (x₃ * (a x₁ * b x₂)⁻¹)
  simp only [mergeFirstEquiv, Equiv.coe_fn_mk, twistComm, MulAut.mul_apply, map_mul, map_inv, hu]
  group

/-- Auxiliary element in the second merging identity. -/
def mergeG (a a' b' : MulAut S) (u x₃ : S) : S := a⁻¹ (u * a' x₃ * (b' u)⁻¹)

/-- Characteristic identity of `mergeG` (Lemma 4.6, second form). -/
theorem mergeG_spec (a a' b' : MulAut S) (u x₃ : S) :
    a (mergeG a a' b' u x₃) = u * a' x₃ * (b' u)⁻¹ := by
  simp [mergeG]

/-- The bijection of the second form of Lemma 4.6, `(p, q) ↦ (ν, (s, t))`. -/
def mergeSecondEquiv (a b a' b' : MulAut S) : (S × S) × (S × S) ≃ (S × S) × (S × S) where
  toFun pq :=
    let u := b pq.1.2 * pq.2.1⁻¹ * pq.2.2⁻¹
    ((u, pq.2.1), (pq.1.1 * mergeG a a' b' u pq.2.1, pq.1.2))
  invFun r :=
    (((r.2.1 * (mergeG a a' b' r.1.1 r.1.2)⁻¹, r.2.2), (r.1.2, r.1.1⁻¹ * b r.2.2 * r.1.2⁻¹)))
  left_inv := by
    rintro ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩
    ext <;> simp [mul_assoc]
  right_inv := by
    rintro ⟨⟨u, x₃⟩, ⟨s, t⟩⟩
    ext <;> simp [mul_assoc]

/-- **NS12 Lemma 4.6 (second form)**: `T_{a,b}(p) T_{a',b'}(q) = A(ν) T_{a,b'b}(s,t) B(ν)`,
where `(p, q) ↦ (ν, (s, t))` is a bijection. -/
theorem exists_merge_second (a b a' b' : MulAut S) :
    ∃ (M : (S × S) × (S × S) ≃ (S × S) × (S × S)) (A B : S × S → S), ∀ pq,
      twistComm a b pq.1.1 pq.1.2 * twistComm a' b' pq.2.1 pq.2.2 =
        A (M pq).1 * twistComm a (b' * b) (M pq).2.1 (M pq).2.2 * B (M pq).1 := by
  refine ⟨mergeSecondEquiv a b a' b', fun ν => mergeG a a' b' ν.1 ν.2,
    fun ν => (b' ν.2)⁻¹, ?_⟩
  rintro ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩
  have hg := mergeG_spec a a' b' (b x₂ * x₃⁻¹ * x₄⁻¹) x₃
  simp only [mergeSecondEquiv, Equiv.coe_fn_mk, twistComm, MulAut.mul_apply, map_mul, map_inv, hg]
  group

end NikolovSegal.KeyThm.T1
