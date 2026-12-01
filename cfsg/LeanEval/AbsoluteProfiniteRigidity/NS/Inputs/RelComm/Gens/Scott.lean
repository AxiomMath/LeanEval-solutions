module

public import Mathlib.GroupTheory.Goursat
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Data.Finite.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Group

/-! # Scott's lemma: subdirect products of non-abelian simple groups

A subgroup of `∏ᵢ Sᵢ` (finitely many non-abelian simple factors) projecting onto every factor
is a product of full diagonals: there is an equivalence relation on the indices and isomorphisms
`Sᵢ ≃* Sⱼ` for related indices such that the subgroup is cut out by `xⱼ = φᵢⱼ(xᵢ)`.
(Scott 1980; Dixon–Mortimer, Lemma 4.3A.)  Used for the diagonal-type maximal supplements in
NS07 Prop. 5.1(ii). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u v

section Aux

variable {G : Type*} [Group G]

/-- Two surjections with the same kernel differ by an isomorphism of the targets. -/
theorem exists_mulEquiv_of_ker_eq {A B : Type*} [Group A] [Group B] (f : G →* A) (g : G →* B)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) :
    ∃ φ : A ≃* B, ∀ x, φ (f x) = g x := by
  refine ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg)), fun x => ?_⟩
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective f hf).symm (f x) =
      (QuotientGroup.mk x : G ⧸ f.ker) :=
    (MulEquiv.symm_apply_eq _).2 rfl
  simp only [MulEquiv.trans_apply, h1, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

theorem le_ker_or_le_ker_of_inf_le {T : Type*} [Group T] [IsSimpleGroup T]
    (hT : ¬ IsMulCommutative T) (f : G →* T) (hf : Function.Surjective f)
    (A B : Subgroup G) [hA : A.Normal] [hB : B.Normal] (h : A ⊓ B ≤ f.ker) :
    A ≤ f.ker ∨ B ≤ f.ker := by
  by_contra hc
  push Not at hc
  have h1 : A.map f = ⊤ := by
    haveI := hA.map f hf
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (A.map f) with h' | h'
    · exact absurd ((Subgroup.map_eq_bot_iff _).1 h') hc.1
    · exact h'
  have h2 : B.map f = ⊤ := by
    haveI := hB.map f hf
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (B.map f) with h' | h'
    · exact absurd ((Subgroup.map_eq_bot_iff _).1 h') hc.2
    · exact h'
  apply hT
  refine ⟨⟨fun t u => ?_⟩⟩
  have ht : t ∈ A.map f := h1 ▸ Subgroup.mem_top t
  have hu : u ∈ B.map f := h2 ▸ Subgroup.mem_top u
  obtain ⟨a, ha, rfl⟩ := ht
  obtain ⟨b, hb, rfl⟩ := hu
  have e : a * b * (b * a)⁻¹ = a * (b * a⁻¹ * b⁻¹) := by group
  have e' : a * b * (b * a)⁻¹ = (a * b * a⁻¹) * b⁻¹ := by group
  have hm : a * b * (b * a)⁻¹ ∈ A ⊓ B := by
    refine ⟨?_, ?_⟩
    · rw [e]; exact A.mul_mem ha (hA.conj_mem _ (A.inv_mem ha) b)
    · rw [e']; exact B.mul_mem (hB.conj_mem _ hb a) (B.inv_mem hb)
  have := h hm
  have h3 : f (a * b) = f (b * a) := by
    rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
  simpa only [map_mul] using h3

variable {β : Type*} {T : β → Type*} [∀ b, Group (T b)] [∀ b, IsSimpleGroup (T b)]

theorem ker_eq_of_ker_le {a b : β} (hTa : ¬ IsMulCommutative (T a)) (fa : G →* T a)
    (fb : G →* T b) (ha : Function.Surjective fa) (hb : Function.Surjective fb)
    (h : fb.ker ≤ fa.ker) : fb.ker = fa.ker := by
  haveI := (fa.normal_ker).map fb hb
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (fa.ker.map fb) with h' | h'
  · exact le_antisymm h ((Subgroup.map_eq_bot_iff _).1 h')
  · exfalso
    have hall : ∀ g : G, fa g = 1 := by
      intro g
      have : fb g ∈ fa.ker.map fb := h' ▸ Subgroup.mem_top _
      obtain ⟨k, hk, hkg⟩ := this
      have : k⁻¹ * g ∈ fb.ker := by simp [MonoidHom.mem_ker, hkg]
      have := h this
      rw [MonoidHom.mem_ker, map_mul, map_inv] at this
      have hk' : fa k = 1 := hk
      rw [hk'] at this
      simpa using this
    apply hTa
    have : ∀ t : T a, t = 1 := fun t => by obtain ⟨g, rfl⟩ := ha t; exact hall g
    exact ⟨⟨fun t u => by rw [this t, this u]⟩⟩

variable (f : ∀ b, G →* T b)

theorem normal_finset_inf_ker [DecidableEq β] (s : Finset β) :
    (s.inf fun b => (f b).ker).Normal := by
  induction s using Finset.induction_on with
  | empty => simpa using (inferInstance : (⊤ : Subgroup G).Normal)
  | insert c s _ ih =>
    rw [Finset.inf_insert]
    haveI := ih
    infer_instance

theorem exists_le_of_inf_le [DecidableEq β] (hT : ∀ b, ¬ IsMulCommutative (T b))
    (hf : ∀ b, Function.Surjective (f b)) (a : β) (s : Finset β)
    (h : (s.inf fun b => (f b).ker) ≤ (f a).ker) : ∃ b ∈ s, (f b).ker ≤ (f a).ker := by
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    simp only [Finset.inf_empty] at h
    apply hT a
    have : ∀ t : T a, t = 1 := fun t => by
      obtain ⟨g, rfl⟩ := hf a t; exact h (Subgroup.mem_top g)
    exact ⟨⟨fun t u => by rw [this t, this u]⟩⟩
  | insert c s _ ih =>
    rw [Finset.inf_insert] at h
    haveI := normal_finset_inf_ker f s
    rcases le_ker_or_le_ker_of_inf_le (hT a) (f a) (hf a) _ _ h with h1 | h1
    · exact ⟨c, Finset.mem_insert_self _ _, h1⟩
    · obtain ⟨b, hb, hb'⟩ := ih h1
      exact ⟨b, Finset.mem_insert_of_mem hb, hb'⟩

/-- Chinese-remainder-type surjectivity: a group with pairwise distinct kernels of surjections
onto non-abelian simple groups surjects onto their product. -/
theorem surjective_pi_of_ker_ne [Finite β] (hT : ∀ b, ¬ IsMulCommutative (T b))
    (hf : ∀ b, Function.Surjective (f b))
    (hinj : ∀ b c, b ≠ c → (f b).ker ≠ (f c).ker) :
    Function.Surjective (fun g b => f b g) := by
  classical
  haveI := Fintype.ofFinite β
  intro t
  suffices H : ∀ s : Finset β, ∃ g : G, ∀ b ∈ s, f b g = t b by
    obtain ⟨g, hg⟩ := H Finset.univ
    exact ⟨g, funext fun b => hg b (Finset.mem_univ b)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s has ih =>
    obtain ⟨g0, hg0⟩ := ih
    haveI := normal_finset_inf_ker f s
    haveI := (normal_finset_inf_ker f s).map (f a) (hf a)
    have hne : ¬ (s.inf fun b => (f b).ker) ≤ (f a).ker := by
      intro h
      obtain ⟨b, hb, hb'⟩ := exists_le_of_inf_le f hT hf a s h
      exact hinj b a (fun hba => has (hba ▸ hb))
        (ker_eq_of_ker_le (hT a) (f a) (f b) (hf a) (hf b) hb')
    have htop : (s.inf fun b => (f b).ker).map (f a) = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
        ((s.inf fun b => (f b).ker).map (f a)) with h' | h'
      · exact absurd ((Subgroup.map_eq_bot_iff _).1 h') hne
      · exact h'
    have : (f a g0)⁻¹ * t a ∈ (s.inf fun b => (f b).ker).map (f a) := htop ▸ Subgroup.mem_top _
    obtain ⟨m, hm, hfm⟩ := this
    refine ⟨g0 * m, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rw [map_mul, hfm]; simp
    · have : (f b) m = 1 := (Finset.inf_le (f := fun b => (f b).ker) hb) hm
      rw [map_mul, this, mul_one, hg0 b hb]

end Aux

theorem subdirect_simple_eq_diag {ι : Type u} [Finite ι] {S : ι → Type v} [∀ i, Group (S i)]
    [∀ i, IsSimpleGroup (S i)] (hS : ∀ i, ¬ IsMulCommutative (S i))
    (D : Subgroup (∀ i, S i)) (hD : ∀ i, Function.Surjective fun x : D => (x : ∀ i, S i) i) :
    ∃ (r : Setoid ι) (φ : ∀ i j, r i j → S i ≃* S j),
      ∀ x : ∀ i, S i, x ∈ D ↔ ∀ i j (h : r i j), x j = φ i j h (x i) := by
  classical
  let p : ∀ i, D →* S i := fun i => (Pi.evalMonoidHom S i).comp D.subtype
  have hp : ∀ i, Function.Surjective (p i) := hD
  let r : Setoid ι := ⟨fun i j => (p i).ker = (p j).ker, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  have hφ : ∀ i j, r i j → ∃ φ : S i ≃* S j, ∀ d, φ (p i d) = p j d :=
    fun i j h => exists_mulEquiv_of_ker_eq (p i) (p j) (hp i) (hp j) h
  choose φ hφ using hφ
  refine ⟨r, φ, fun x => ⟨fun hx i j h => ?_, fun hx => ?_⟩⟩
  · exact (hφ i j h ⟨x, hx⟩).symm
  · let q : ∀ b : Quotient r, D →* S (Quotient.out b) := fun b => p _
    have hsurj := surjective_pi_of_ker_ne (T := fun b : Quotient r => S (Quotient.out b)) q
      (fun b => hS _)
      (fun b => hp _) (fun b c hbc h => hbc (by
        have : r (Quotient.out b) (Quotient.out c) := h
        simpa using Quotient.sound this))
    obtain ⟨d, hd⟩ := hsurj (fun b => x (Quotient.out b))
    have hd' : ∀ b, p (Quotient.out b) d = x (Quotient.out b) := fun b => congrFun hd b
    have : (d : ∀ i, S i) = x := by
      funext j
      have hr : r (Quotient.out (Quotient.mk r j)) j := Quotient.mk_out (s := r) j
      rw [hx _ j hr, ← hd', hφ _ j hr d]
      rfl
    exact this ▸ d.2

end NikolovSegal.RelComm
