module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Index.Identities

/-!
# T1: reduction to a block of twisted commutators (NS12 Prop. 4.5, bookkeeping)

For a list `B` of pairs of automorphisms, `LDom B` is the domain `∏ᵢ (S × S)` of the product
`lprod B` of twisted commutators.  A function `F : X → S` *reduces to the block `B`*, `Rep B F`,
if the variables `X` can be reparametrised as `U × LDom B` so that
`F = P(u) · lprod B (y) · Q(u)`.  We prove the closure properties of `Rep` needed in Prop. 4.5.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Index`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), proof of Prop. 4.5.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

variable {S : Type u} [Group S]

/-- The domain `(S × S)^B` of the product of twisted commutators indexed by the list `B`. -/
def LDom {S : Type u} [Group S] : List (MulAut S × MulAut S) → Type u
  | [] => PUnit
  | _ :: l => (S × S) × LDom l

/-- The ordered product of the twisted commutators `T_{aᵢ,bᵢ}(pᵢ)` for `B = [(aᵢ, bᵢ)]`. -/
def lprod {S : Type u} [Group S] : (l : List (MulAut S × MulAut S)) → LDom l → S
  | [], _ => 1
  | c :: l, x => twistComm c.1 c.2 x.1.1 x.1.2 * lprod l x.2

/-- `F : X → S` reduces to the block `B`: after a reparametrisation of the variables,
`F = P(u) · lprod B (y) · Q(u)`. -/
def Rep {X : Type u} (B : List (MulAut S × MulAut S)) (F : X → S) : Prop :=
  ∃ (U : Type u) (e : X ≃ U × LDom B) (P Q : U → S),
    ∀ x, F x = P (e x).1 * lprod B (e x).2 * Q (e x).1

/-- `LDom` of an appended list. -/
theorem ldom_append : ∀ (l₁ l₂ : List (MulAut S × MulAut S)),
    ∃ e : LDom (l₁ ++ l₂) ≃ LDom l₁ × LDom l₂,
      ∀ x, lprod (l₁ ++ l₂) x = lprod l₁ (e x).1 * lprod l₂ (e x).2
  | [], l₂ => ⟨(Equiv.punitProd _).symm, fun x => by
      change lprod l₂ x = 1 * lprod l₂ x
      rw [one_mul]⟩
  | c :: l, l₂ => by
    obtain ⟨e, he⟩ := ldom_append l l₂
    refine ⟨(Equiv.prodCongr (Equiv.refl _) e).trans (Equiv.prodAssoc _ _ _).symm, fun x => ?_⟩
    change twistComm c.1 c.2 x.1.1 x.1.2 * lprod (l ++ l₂) x.2 =
      twistComm c.1 c.2 x.1.1 x.1.2 * lprod l (e x.2).1 * lprod l₂ (e x.2).2
    rw [he, mul_assoc]

/-- Moving a constant through a block of twisted commutators (Lemma 4.7, iterated). -/
theorem ldom_pass : ∀ (B : List (MulAut S × MulAut S)) (z : S),
    ∃ (φ : LDom B ≃ LDom B) (w : S), ∀ y, z * lprod B y = lprod B (φ y) * w
  | [], z => ⟨Equiv.refl _, z, fun y => by
      change z * 1 = 1 * z
      simp⟩
  | c :: l, z => by
    obtain ⟨φ₀, hφ₀⟩ := exists_mul_twistComm c.1 c.2 z
    obtain ⟨φ₁, w, h₁⟩ := ldom_pass l (passAut c.1 c.2 z)
    refine ⟨Equiv.prodCongr φ₀ φ₁, w, fun y => ?_⟩
    change z * (twistComm c.1 c.2 y.1.1 y.1.2 * lprod l y.2) =
      twistComm c.1 c.2 (φ₀ y.1).1 (φ₀ y.1).2 * lprod l (φ₁ y.2) * w
    rw [← mul_assoc, hφ₀, mul_assoc, h₁, mul_assoc]

namespace Rep

variable {X X' W : Type u} {B B' : List (MulAut S × MulAut S)} {F : X → S}

/-- Precomposition with a bijection. -/
theorem comp_equiv (h : Rep B F) (e : X' ≃ X) : Rep B (F ∘ e) := by
  obtain ⟨U, f, P, Q, hf⟩ := h
  exact ⟨U, e.trans f, P, Q, fun x => hf (e x)⟩

/-- Multiplying on the right by a function of independent variables. -/
theorem mul_right (h : Rep B F) (G : W → S) : Rep B (fun p : X × W => F p.1 * G p.2) := by
  obtain ⟨U, f, P, Q, hf⟩ := h
  let g : X × W ≃ (U × W) × LDom B :=
    (Equiv.prodCongr f (Equiv.refl W)).trans
      ⟨fun x => ((x.1.1, x.2), x.1.2), fun y => ((y.1.1, y.2), y.1.2), fun _ => rfl, fun _ => rfl⟩
  refine ⟨U × W, g, fun u => P u.1, fun u => Q u.1 * G u.2, fun p => ?_⟩
  simp only [g, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.coe_fn_mk, Equiv.refl_apply, hf, mul_assoc]

/-- Multiplying on the left by a function of independent variables. -/
theorem mul_left (G : W → S) (h : Rep B F) : Rep B (fun p : W × X => G p.1 * F p.2) := by
  obtain ⟨U, f, P, Q, hf⟩ := h
  let g : W × X ≃ (W × U) × LDom B :=
    (Equiv.prodCongr (Equiv.refl W) f).trans
      ⟨fun x => ((x.1, x.2.1), x.2.2), fun y => (y.1.1, (y.1.2, y.2)), fun _ => rfl, fun _ => rfl⟩
  refine ⟨W × U, g, fun u => G u.1 * P u.2, fun u => Q u.2, fun p => ?_⟩
  simp only [g, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.coe_fn_mk, Equiv.refl_apply, hf, mul_assoc]

/-- Transitivity: a function reducing to `B`, where `lprod B` itself reduces to `B'`. -/
theorem trans (h : Rep B F) (h' : Rep B' (lprod B)) : Rep B' F := by
  obtain ⟨U, f, P, Q, hf⟩ := h
  obtain ⟨U', f', P', Q', hf'⟩ := h'
  refine ⟨U × U', (f.trans (Equiv.prodCongr (Equiv.refl U) f')).trans (Equiv.prodAssoc _ _ _).symm,
    fun u => P u.1 * P' u.2, fun u => Q' u.2 * Q u.1, fun x => ?_⟩
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.refl_apply, Equiv.prodAssoc_symm_apply]
  rw [hf x, hf' (f x).2]
  simp only [mul_assoc]

/-- A single twisted commutator reduces to its own block. -/
theorem single (c : MulAut S × MulAut S) :
    Rep [c] (fun p : S × S => twistComm c.1 c.2 p.1 p.2) :=
  ⟨PUnit, ⟨fun p => (PUnit.unit, (p, PUnit.unit)), fun r => r.2.1, fun _ => rfl,
    fun _ => rfl⟩, fun _ => 1, fun _ => 1, fun p => by
      change _ = 1 * (twistComm c.1 c.2 p.1 p.2 * 1) * 1
      simp⟩

/-- Concatenation of blocks. -/
theorem append {F₁ : X → S} {F₂ : X' → S} {B₁ B₂ : List (MulAut S × MulAut S)}
    (h₁ : Rep B₁ F₁) (h₂ : Rep B₂ F₂) :
    Rep (B₁ ++ B₂) (fun p : X × X' => F₁ p.1 * F₂ p.2) := by
  obtain ⟨U₁, f₁, P₁, Q₁, hf₁⟩ := h₁
  obtain ⟨U₂, f₂, P₂, Q₂, hf₂⟩ := h₂
  choose φ w hφ using fun (u₁ : U₁) (u₂ : U₂) => ldom_pass B₂ (Q₁ u₁ * P₂ u₂)
  obtain ⟨ea, hea⟩ := ldom_append B₁ B₂
  let E : (U₁ × LDom B₁) × (U₂ × LDom B₂) ≃ (U₁ × U₂) × (LDom B₁ × LDom B₂) :=
    ⟨fun r => ((r.1.1, r.2.1), (r.1.2, φ r.1.1 r.2.1 r.2.2)),
     fun s => ((s.1.1, s.2.1), (s.1.2, (φ s.1.1 s.1.2).symm s.2.2)),
     fun r => by simp, fun s => by simp⟩
  refine ⟨U₁ × U₂, ((Equiv.prodCongr f₁ f₂).trans E).trans
    (Equiv.prodCongr (Equiv.refl _) ea.symm), fun u => P₁ u.1, fun u => w u.1 u.2 * Q₂ u.2,
    fun p => ?_⟩
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.refl_apply, E, Equiv.coe_fn_mk, hea, Equiv.apply_symm_apply]
  rw [hf₁, hf₂]
  have := hφ (f₁ p.1).1 (f₂ p.2).1 (f₂ p.2).2
  calc _ = P₁ (f₁ p.1).1 * lprod B₁ (f₁ p.1).2 * (Q₁ (f₁ p.1).1 * P₂ (f₂ p.2).1 *
        lprod B₂ (f₂ p.2).2) * Q₂ (f₂ p.2).1 := by simp only [mul_assoc]
    _ = _ := by rw [this]; simp only [mul_assoc]

end Rep

end NikolovSegal.KeyThm.T1
