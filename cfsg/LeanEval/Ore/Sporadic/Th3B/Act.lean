module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Group

/-!
# Th, 3B: abstract "action on points" calculus

A group `G` with a partial right action on points `ℕ` (those with `dom p`), given only by the relation
`rel a p q` ("`a` maps point `p` to point `q`"), closed under products and inverses and functional.
Words in letters `L : ℕ → G` are evaluated pointwise through tables, and used for
* an upper bound `N * |C_G(g)| ≤ |Z|` from `N` conjugates of `g` by elements of `Z` that have distinct keys,
* a lower bound on subgroup orders from a stabiliser chain.
-/

public section

namespace CFSG.LeanEval.Ore.Th3B

structure Act (G : Type*) [Group G] where
  dom : ℕ → Prop
  rel : G → ℕ → ℕ → Prop
  dom_l : ∀ {a p q}, rel a p q → dom p
  dom_r : ∀ {a p q}, rel a p q → dom q
  one : ∀ {p}, dom p → rel 1 p p
  mul : ∀ {a b p q r}, rel a p q → rel b q r → rel (a * b) p r
  inv : ∀ {a p q}, rel a p q → rel a⁻¹ q p
  func : ∀ {a p q q'}, rel a p q → rel a p q' → q = q'

namespace Act

variable {G : Type*} [Group G] (A : Act G)

/-- evaluate a word in letters -/
@[expose] def ev (L : ℕ → G) (w : List ℕ) : G := (w.map L).prod

/-- apply the letters of `w` in order to the point `p` through the tables `T` -/
@[expose] def ap (T : ℕ → ℕ → ℕ) (w : List ℕ) (p : ℕ) : ℕ := w.foldl (fun p l => T l p) p

theorem ev_cons (L : ℕ → G) (l : ℕ) (w : List ℕ) : ev L (l :: w) = L l * ev L w := by
  simp [ev]

theorem ev_append (L : ℕ → G) (u w : List ℕ) : ev L (u ++ w) = ev L u * ev L w := by
  simp [ev]

theorem ap_rel (L : ℕ → G) (T : ℕ → ℕ → ℕ) (nl : ℕ)
    (hT : ∀ l < nl, ∀ p, A.dom p → A.rel (L l) p (T l p)) :
    ∀ (w : List ℕ), (∀ l ∈ w, l < nl) → ∀ p, A.dom p → A.rel (ev L w) p (ap T w p)
  | [], _, p, hp => by simpa [ev, ap] using A.one hp
  | l :: w, hw, p, hp => by
    rw [ev_cons]
    have h1 := hT l (hw l List.mem_cons_self) p hp
    have h2 := ap_rel L T nl hT w (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')) _ (A.dom_r h1)
    exact A.mul h1 h2

theorem ev_inv (L : ℕ → G) (w : List ℕ) :
    (ev L w)⁻¹ = ev (fun l => (L l)⁻¹) w.reverse := by
  simp [ev, List.prod_inv_reverse, List.map_reverse]
  rfl

/-- the conjugate `e g e⁻¹` maps `p` to `apInv (Tg (ap w p))` -/
theorem conj_rel (L : ℕ → G) (T Q : ℕ → ℕ → ℕ) (nl : ℕ)
    (hT : ∀ l < nl, ∀ p, A.dom p → A.rel (L l) p (T l p))
    (hQ : ∀ l < nl, ∀ p, A.dom p → A.rel (L l)⁻¹ p (Q l p))
    (g : G) (Tg : ℕ → ℕ) (hg : ∀ p, A.dom p → A.rel g p (Tg p))
    (w : List ℕ) (hw : ∀ l ∈ w, l < nl) (p : ℕ) (hp : A.dom p) :
    A.rel (ev L w * g * (ev L w)⁻¹) p (ap Q w.reverse (Tg (ap T w p))) := by
  have h1 := A.ap_rel L T nl hT w hw p hp
  have h2 := hg _ (A.dom_r h1)
  have h3 := A.ap_rel (fun l => (L l)⁻¹) Q nl hQ w.reverse
    (fun l hl => hw l (List.mem_reverse.1 hl)) _ (A.dom_r h2)
  rw [ev_inv]
  exact A.mul (A.mul h1 h2) h3


/-- conjugates by `T k` are distinct once their images of the points `ps` are -/
theorem conj_inj (g : G) (N : ℕ) (T : ℕ → G) (ps : List ℕ) (f : ℕ → ℕ → ℕ) (key : List ℕ → ℕ)
    (hrel : ∀ k < N, ∀ p ∈ ps, A.rel (T k * g * (T k)⁻¹) p (f k p))
    (hkey : ∀ k < N, ∀ l < N, key (ps.map (f k)) = key (ps.map (f l)) → k = l) :
    ∀ k < N, ∀ l < N, T k * g * (T k)⁻¹ = T l * g * (T l)⁻¹ → k = l := by
  intro k hk l hl h
  apply hkey k hk l hl
  congr 1
  apply List.map_congr_left
  intro p hp
  have h1 := hrel k hk p hp
  have h2 := hrel l hl p hp
  rw [← h] at h2
  exact A.func h1 h2

theorem card_cent_le [Finite G] (Z : Subgroup G) (M : ℕ) (hZ : Nat.card Z ≤ M) (g : G)
    (hcz : ∀ x : G, x * g = g * x → x ∈ Z)
    (N : ℕ) (T : ℕ → G) (hT : ∀ k < N, T k ∈ Z)
    (hinj : ∀ k < N, ∀ l < N, T k * g * (T k)⁻¹ = T l * g * (T l)⁻¹ → k = l) :
    N * Nat.card (Subgroup.centralizer ({g} : Set G)) ≤ M := by
  refine le_trans ?_ hZ
  let φ : Fin N × Subgroup.centralizer ({g} : Set G) → Z := fun kc =>
    ⟨T kc.1 * kc.2.1, Z.mul_mem (hT kc.1 kc.1.2) (hcz _ (by
      have := Subgroup.mem_centralizer_singleton_iff.1 kc.2.2
      exact this))⟩
  have key : ∀ x c : G, c * g = g * c → x * c * g * (x * c)⁻¹ = x * g * x⁻¹ := by
    intro x c hc
    have h1 : c * g * c⁻¹ = g := by rw [hc]; group
    calc x * c * g * (x * c)⁻¹ = x * (c * g * c⁻¹) * x⁻¹ := by group
      _ = x * g * x⁻¹ := by rw [h1]
  have hφ : Function.Injective φ := by
    rintro ⟨k, c⟩ ⟨l, c'⟩ h
    have h0 : T k * c.1 = T l * c'.1 := congrArg Subtype.val h
    have hc : c.1 * g = g * c.1 := Subgroup.mem_centralizer_singleton_iff.1 c.2
    have hc' : c'.1 * g = g * c'.1 := Subgroup.mem_centralizer_singleton_iff.1 c'.2
    have e1 : T k * g * (T k)⁻¹ = T l * g * (T l)⁻¹ := by
      calc T k * g * (T k)⁻¹ = T k * c.1 * g * (T k * c.1)⁻¹ := (key _ _ hc).symm
        _ = T l * c'.1 * g * (T l * c'.1)⁻¹ := by rw [h0]
        _ = T l * g * (T l)⁻¹ := key _ _ hc'
    have e2 : (k : ℕ) = l := hinj k k.2 l l.2 e1
    have e3 : k = l := Fin.ext e2
    subst e3
    have : c.1 = c'.1 := mul_left_cancel h0
    exact Prod.ext rfl (Subtype.ext this)
  have := Nat.card_le_card_of_injective φ hφ
  simpa [Nat.card_prod] using this


/-- the subgroup of `H` fixing every point in `F` (all of which lie in the domain) -/
@[expose] def stab (H : Subgroup G) (F : ℕ → Prop) (hF : ∀ f, F f → A.dom f) : Subgroup G where
  carrier := {h | h ∈ H ∧ ∀ f, F f → A.rel h f f}
  mul_mem' := fun ha hb => ⟨H.mul_mem ha.1 hb.1, fun f hf => A.mul (ha.2 f hf) (hb.2 f hf)⟩
  one_mem' := ⟨H.one_mem, fun f hf => A.one (hF f hf)⟩
  inv_mem' := fun ha => ⟨H.inv_mem ha.1, fun f hf => by
    have := A.inv (ha.2 f hf)
    simpa using this⟩

theorem mem_stab {H : Subgroup G} {F : ℕ → Prop} {hF : ∀ f, F f → A.dom f} {h : G} :
    h ∈ A.stab H F hF ↔ h ∈ H ∧ ∀ f, F f → A.rel h f f := Iff.rfl

/-- orbit-stabiliser step -/
theorem stab_step [Finite G] (H : Subgroup G) (F F' : ℕ → Prop) (hF : ∀ f, F f → A.dom f)
    (hF' : ∀ f, F' f → A.dom f) (p : ℕ) (hFF' : ∀ f, F' f ↔ F f ∨ f = p)
    (s : ℕ) (u : ℕ → G) (q : ℕ → ℕ)
    (hu : ∀ j < s, u j ∈ A.stab H F hF) (hr : ∀ j < s, A.rel (u j) p (q j))
    (hq : ∀ j < s, ∀ j' < s, q j = q j' → j = j') :
    s * Nat.card (A.stab H F' hF') ≤ Nat.card (A.stab H F hF) := by
  let φ : Fin s × A.stab H F' hF' → A.stab H F hF := fun jh =>
    ⟨jh.2.1 * u jh.1, (A.stab H F hF).mul_mem
      ⟨jh.2.2.1, fun f hf => jh.2.2.2 f ((hFF' f).2 (Or.inl hf))⟩ (hu jh.1 jh.1.2)⟩
  have hp : ∀ h : A.stab H F' hF', A.rel h.1 p p := fun h => h.2.2 p ((hFF' p).2 (Or.inr rfl))
  have hφ : Function.Injective φ := by
    rintro ⟨j, h⟩ ⟨j', h'⟩ e
    have e0 : h.1 * u j = h'.1 * u j' := congrArg Subtype.val e
    have r1 : A.rel (h.1 * u j) p (q j) := A.mul (hp h) (hr j j.2)
    have r2 : A.rel (h.1 * u j) p (q j') := by rw [e0]; exact A.mul (hp h') (hr j' j'.2)
    have hj : (j : ℕ) = j' := hq j j.2 j' j'.2 (A.func r1 r2)
    have hj' : j = j' := Fin.ext hj
    subst hj'
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel e0))
  have := Nat.card_le_card_of_injective φ hφ
  simpa [Nat.card_prod] using this

/-- a stabiliser chain: base points `P i`, and at level `i` the elements `U i j` (`j < S i`) of `H`
fixing the earlier base points and moving `P i` to the distinct points `Q i j`. -/
theorem chain_card [Finite G] (H : Subgroup G) (n : ℕ) (P S : ℕ → ℕ) (U : ℕ → ℕ → G)
    (Q : ℕ → ℕ → ℕ) (hdom : ∀ i < n, A.dom (P i))
    (hU : ∀ i < n, ∀ j < S i, U i j ∈ H ∧ ∀ f, (∃ k < i, P k = f) → A.rel (U i j) f f)
    (hr : ∀ i < n, ∀ j < S i, A.rel (U i j) (P i) (Q i j))
    (hq : ∀ i < n, ∀ j < S i, ∀ j' < S i, Q i j = Q i j' → j = j') :
    (∏ i ∈ Finset.range n, S i) ≤ Nat.card H := by
  have hF : ∀ m ≤ n, ∀ f, (∃ k < m, P k = f) → A.dom f := by
    rintro m hm f ⟨k, hk, rfl⟩
    exact hdom k (by omega)
  have key : ∀ m (hm : m ≤ n), (∏ i ∈ Finset.range m, S i) *
      Nat.card (A.stab H (fun f => ∃ k < m, P k = f) (hF m hm)) ≤ Nat.card H := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp only [Finset.range_zero, Finset.prod_empty, one_mul]
      refine le_of_eq (Nat.card_congr
        { toFun := fun h => ⟨h.1, h.2.1⟩
          invFun := fun h => ⟨h.1, h.2, fun f hf => by
            obtain ⟨k, hk, -⟩ := hf
            omega⟩
          left_inv := fun h => rfl
          right_inv := fun h => rfl })
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := A.stab_step H (fun f => ∃ k < m, P k = f) (fun f => ∃ k < m + 1, P k = f)
        (hF m (by omega)) (hF (m + 1) hm) (P m) (by
          intro f
          constructor
          · rintro ⟨k, hk, rfl⟩
            by_cases h : k = m
            · exact Or.inr (by rw [h])
            · exact Or.inl ⟨k, by omega, rfl⟩
          · rintro (⟨k, hk, rfl⟩ | rfl)
            · exact ⟨k, by omega, rfl⟩
            · exact ⟨m, by omega, rfl⟩) (S m) (U m) (Q m)
        (fun j hj => ⟨(hU m (by omega) j hj).1, (hU m (by omega) j hj).2⟩)
        (hr m (by omega)) (hq m (by omega))
      rw [Finset.prod_range_succ]
      calc (∏ i ∈ Finset.range m, S i) * S m *
            Nat.card (A.stab H (fun f => ∃ k < m + 1, P k = f) (hF (m + 1) hm))
          = (∏ i ∈ Finset.range m, S i) * (S m *
            Nat.card (A.stab H (fun f => ∃ k < m + 1, P k = f) (hF (m + 1) hm))) := by ring
        _ ≤ (∏ i ∈ Finset.range m, S i) * Nat.card (A.stab H (fun f => ∃ k < m, P k = f) (hF m (by omega))) :=
          Nat.mul_le_mul_left _ h2
        _ ≤ Nat.card H := h1
  have h := key n le_rfl
  have hpos : 0 < Nat.card (A.stab H (fun f => ∃ k < n, P k = f) (hF n le_rfl)) :=
    Nat.card_pos
  calc (∏ i ∈ Finset.range n, S i) = (∏ i ∈ Finset.range n, S i) * 1 := by ring
    _ ≤ (∏ i ∈ Finset.range n, S i) *
        Nat.card (A.stab H (fun f => ∃ k < n, P k = f) (hF n le_rfl)) := Nat.mul_le_mul_left _ hpos
    _ ≤ Nat.card H := h

end Act

theorem comm_pow {G : Type*} [Group G] {x g : G} (h : x * g = g * x) (e : ℕ) :
    x * g ^ e = g ^ e * x := (Commute.pow_right (show Commute x g from h) e).eq

end CFSG.LeanEval.Ore.Th3B
