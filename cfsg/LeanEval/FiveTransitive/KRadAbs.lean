module

public import LeanEval.FiveTransitive.HeisRad4
public import LeanEval.FiveTransitive.KRadCore

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

section kShift

variable {F : Type} [Field F] {n : ℕ} {M : Type} (nbr : M → Fin n → Option (Fin n))
  (N : M → Fin n → F) (a : M) (s : F)

theorem kShift_add (c c' : Fin n → F) :
    kShift nbr N a s (c + c') = kShift nbr N a s c + kShift nbr N a s c' := by
  classical
  unfold kShift
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h : nbr a i with _ | j
  · simp [h]
  · simp only [h, Pi.add_apply, mul_add, Pi.single_add]

theorem kShift_zero : kShift nbr N a s (0 : Fin n → F) = 0 := by
  classical
  unfold kShift
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases h : nbr a i with _ | j
  · simp [h]
  · simp [h]

theorem kShift_neg (c : Fin n → F) : kShift nbr N a s (-c) = - kShift nbr N a s c := by
  have := kShift_add nbr N a s c (-c)
  rw [add_neg_cancel, kShift_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem kShift_single' (j : Fin n) (v : F) :
    kShift nbr N a s (Pi.single j v) =
      match nbr a j with
      | some j' => Pi.single j' (N a j * s * v)
      | none => 0 := by
  classical
  unfold kShift
  rw [Finset.sum_eq_single j]
  · rcases h : nbr a j with _ | j' <;> simp [h]
  · intro i _ hij
    rcases h : nbr a i with _ | j'
    · simp
    · simp [Pi.single_apply, hij]
  · simp

end kShift

namespace HR

variable {K F : Type} [Group K] [Field F] {n : ℕ} (D : HR K F (Fin n))

/-- the coordinates `b_i` of `g`, with `g ≡ ∏ X i (b_i)` modulo `Z`. -/
noncomputable def psi (g : K) : Fin n → F := fun i => D.f g (D.par i) / D.ε i

theorem psi_mul {a b : K} (ha : a ∈ D.E) (hb : b ∈ D.E) : D.psi (a * b) = D.psi a + D.psi b := by
  funext i
  simp only [psi, D.f_mul ha hb, Pi.add_apply, add_div]

theorem psi_one : D.psi 1 = 0 := by
  funext i
  simp [psi, D.f_one]

theorem psi_inv {a : K} (ha : a ∈ D.E) : D.psi a⁻¹ = - D.psi a := by
  funext i
  simp [psi, D.f_inv ha, neg_div]

theorem psi_Zc (c : F) : D.psi (D.Zc c) = 0 := by
  funext i
  simp [psi, D.f_Zc]

theorem psi_of_mem_Z {z : K} (hz : z ∈ D.Z) : D.psi z = 0 := by
  obtain ⟨c, rfl⟩ := D.mem_Z_iff.1 hz
  exact D.psi_Zc c

theorem psi_X (j : Fin n) (a : F) : D.psi (D.X j a) = Pi.single j a := by
  funext i
  have hε := D.hε i
  simp only [psi, D.f_X, D.par_eq_par_iff, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp only [if_true]; field_simp
  · simp [h]

theorem psi_eq_zero_iff [Fintype F] [Finite K]
    (hcard : Nat.card D.E = Fintype.card F ^ (Fintype.card (Fin n) + 1)) {e : K} (he : e ∈ D.E) :
    D.psi e = 0 ↔ e ∈ D.Z := by
  rw [← D.f_eq_zero_iff hcard he]
  constructor
  · intro h
    funext m
    have := congrFun h (D.par m)
    simp only [psi, D.hpar, Pi.zero_apply, div_eq_zero_iff] at this
    exact this.resolve_right (D.hε _)
  · intro h
    funext i
    simp [psi, h]

variable {M : Type} (u : M → F → K) (nbr : M → Fin n → Option (Fin n)) (N : M → Fin n → F)

/-- hypotheses on the elements `u a s`: they centralise `Z` and act on the root groups. -/
structure ConjData : Prop where
  hz : ∀ a s c, Commute (u a s) (D.Zc c)
  hx : ∀ a s i (b : F), u a s * D.X i b * (u a s)⁻¹ =
    (match nbr a i with | some j => D.X j (N a i * s * b) | none => 1) * D.X i b

variable {D u nbr N}

theorem ConjData.mem_E (h : ConjData D u nbr N) (a : M) (s : F) {g : K} (hg : g ∈ D.E) :
    u a s * g * (u a s)⁻¹ ∈ D.E := by
  refine Subgroup.closure_induction (p := fun g _ => u a s * g * (u a s)⁻¹ ∈ D.E) ?_ ?_ ?_ ?_ hg
  · intro g hg
    rcases hg with ⟨d, rfl⟩ | hg
    · have := (h.hz a s (Multiplicative.toAdd d)).eq
      change u a s * D.Zc (Multiplicative.toAdd d) * (u a s)⁻¹ ∈ D.E
      rw [this, mul_assoc, mul_inv_cancel, mul_one]
      exact D.Zc_mem_E _
    · obtain ⟨i, b, rfl⟩ := Set.mem_iUnion.1 hg |>.imp fun i h => h
      change u a s * D.X i (Multiplicative.toAdd b) * (u a s)⁻¹ ∈ D.E
      rw [h.hx]
      refine D.E.mul_mem ?_ (D.X_mem_E _ _)
      rcases nbr a i with _ | j
      · exact D.E.one_mem
      · exact D.X_mem_E _ _
  · simp
  · intro g1 g2 _ _ h1 h2
    have : u a s * (g1 * g2) * (u a s)⁻¹ = (u a s * g1 * (u a s)⁻¹) * (u a s * g2 * (u a s)⁻¹) := by
      group
    rw [this]; exact D.E.mul_mem h1 h2
  · intro g _ h1
    have : u a s * g⁻¹ * (u a s)⁻¹ = (u a s * g * (u a s)⁻¹)⁻¹ := by group
    rw [this]; exact D.E.inv_mem h1

theorem ConjData.comm_mem (h : ConjData D u nbr N) (a : M) (s : F) {g : K} (hg : g ∈ D.E) :
    u a s * g * (u a s)⁻¹ * g⁻¹ ∈ D.E :=
  D.E.mul_mem (h.mem_E a s hg) (D.E.inv_mem hg)

theorem psi_conj_Z (g : K) (hg : g ∈ D.E) {z : K} (hz : z ∈ D.Z) : D.psi (g * z * g⁻¹) = D.psi z := by
  have := (D.central g hg z hz).eq
  rw [this, mul_assoc, mul_inv_cancel, mul_one]

theorem ConjData.psi_comm (h : ConjData D u nbr N) (a : M) (s : F) {g : K} (hg : g ∈ D.E) :
    D.psi (u a s * g * (u a s)⁻¹ * g⁻¹) = kShift nbr N a s (D.psi g) := by
  classical
  refine Subgroup.closure_induction
    (p := fun g _ => D.psi (u a s * g * (u a s)⁻¹ * g⁻¹) = kShift nbr N a s (D.psi g)) ?_ ?_ ?_ ?_ hg
  · intro g hg
    rcases hg with ⟨d, rfl⟩ | hg
    · have := (h.hz a s (Multiplicative.toAdd d)).eq
      change D.psi (u a s * D.Zc (Multiplicative.toAdd d) * (u a s)⁻¹ * (D.Zc (Multiplicative.toAdd d))⁻¹)
        = kShift nbr N a s (D.psi (D.Zc (Multiplicative.toAdd d)))
      rw [this, mul_assoc (D.Zc _), mul_inv_cancel, mul_one, mul_inv_cancel, D.psi_one, D.psi_Zc,
        kShift_zero]
    · obtain ⟨i, b, rfl⟩ := Set.mem_iUnion.1 hg |>.imp fun i h => h
      change D.psi (u a s * D.X i (Multiplicative.toAdd b) * (u a s)⁻¹ * (D.X i (Multiplicative.toAdd b))⁻¹)
        = kShift nbr N a s (D.psi (D.X i (Multiplicative.toAdd b)))
      rw [h.hx, mul_inv_cancel_right, D.psi_X, kShift_single']
      rcases nbr a i with _ | j
      · simp [D.psi_one]
      · simp [D.psi_X]
  · simp [D.psi_one, kShift_zero]
  · intro g1 g2 hg1 hg2 h1 h2
    have e1 := h.comm_mem a s hg1
    have e2 := h.comm_mem a s hg2
    have hz1 := D.hEZ g1 hg1 _ e2
    have : u a s * (g1 * g2) * (u a s)⁻¹ * (g1 * g2)⁻¹ =
        (u a s * g1 * (u a s)⁻¹ * g1⁻¹) * (g1 * (u a s * g2 * (u a s)⁻¹ * g2⁻¹) * g1⁻¹) := by
      group
    have hc : g1 * (u a s * g2 * (u a s)⁻¹ * g2⁻¹) * g1⁻¹ =
        ⁅g1, u a s * g2 * (u a s)⁻¹ * g2⁻¹⁆ * (u a s * g2 * (u a s)⁻¹ * g2⁻¹) := by
      rw [commutatorElement_def]; group
    have e3 : g1 * (u a s * g2 * (u a s)⁻¹ * g2⁻¹) * g1⁻¹ ∈ D.E := by
      rw [hc]; exact D.E.mul_mem (D.Z_le_E hz1) e2
    rw [this, D.psi_mul e1 e3, h1, hc, D.psi_mul (D.Z_le_E hz1) e2, D.psi_of_mem_Z hz1, zero_add,
      h2, D.psi_mul hg1 hg2, kShift_add]
  · intro g hg ih
    have e1 := h.comm_mem a s hg
    have : u a s * g⁻¹ * (u a s)⁻¹ * (g⁻¹)⁻¹ = g⁻¹ * (u a s * g * (u a s)⁻¹ * g⁻¹)⁻¹ * g := by
      group
    have hz1 := D.hEZ g⁻¹ (D.E.inv_mem hg) _ (D.E.inv_mem e1)
    have hc : g⁻¹ * (u a s * g * (u a s)⁻¹ * g⁻¹)⁻¹ * g =
        ⁅g⁻¹, (u a s * g * (u a s)⁻¹ * g⁻¹)⁻¹⁆ * (u a s * g * (u a s)⁻¹ * g⁻¹)⁻¹ := by
      rw [commutatorElement_def]; group
    rw [this, hc, D.psi_mul (D.Z_le_E hz1) (D.E.inv_mem e1), D.psi_of_mem_Z hz1, zero_add,
      D.psi_inv e1, ih, D.psi_inv hg, kShift_neg]

/-- **Irreducibility of `E/Z`.**  A subgroup `A` with `Z ≤ A ≤ E` stable under the elements
`u a s` is `Z` or `E`, provided the shift data are connected and separating. -/
theorem ConjData.dichotomy [Fintype F] [Finite K] (h : ConjData D u nbr N)
    (hcard : Nat.card D.E = Fintype.card F ^ (Fintype.card (Fin n) + 1))
    (hN : ∀ a i, N a i ≠ 0) (hn : 2 ≤ n)
    (hinj : ∀ a i i' j, nbr a i = some j → nbr a i' = some j → i = i')
    (sep : ∀ i j, i ≠ j → ∃ a, (nbr a i).isSome ∧ nbr a j = none)
    (conn : ∀ i i', Relation.ReflTransGen (fun i i' => ∃ a, nbr a i = some i') i i')
    (A : Subgroup K) (hZA : D.Z ≤ A) (hAE : A ≤ D.E)
    (hA : ∀ a s, ∀ g ∈ A, u a s * g * (u a s)⁻¹ ∈ A) : A = D.Z ∨ A = D.E := by
  let W : AddSubgroup (Fin n → F) :=
    { carrier := {b | ∃ g ∈ A, D.psi g = b}
      zero_mem' := ⟨1, A.one_mem, D.psi_one⟩
      add_mem' := by
        rintro _ _ ⟨g1, hg1, rfl⟩ ⟨g2, hg2, rfl⟩
        exact ⟨g1 * g2, A.mul_mem hg1 hg2, D.psi_mul (hAE hg1) (hAE hg2)⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨g⁻¹, A.inv_mem hg, D.psi_inv (hAE hg)⟩ }
  have hW : ∀ a s c, c ∈ W → kShift nbr N a s c ∈ W := by
    rintro a s _ ⟨g, hg, rfl⟩
    exact ⟨u a s * g * (u a s)⁻¹ * g⁻¹, A.mul_mem (hA a s g hg) (A.inv_mem hg),
      h.psi_comm a s (hAE hg)⟩
  rcases kShift_irreducible nbr N hN hn hinj sep conn W hW with h0 | h1
  · left
    refine le_antisymm (fun g hg => ?_) hZA
    have : D.psi g ∈ W := ⟨g, hg, rfl⟩
    rw [h0, AddSubgroup.mem_bot] at this
    exact (D.psi_eq_zero_iff hcard (hAE hg)).1 this
  · right
    refine le_antisymm hAE (fun e he => ?_)
    have : D.psi e ∈ W := by rw [h1]; exact AddSubgroup.mem_top _
    obtain ⟨g, hg, hge⟩ := this
    have hge' : g⁻¹ * e ∈ D.E := D.E.mul_mem (D.E.inv_mem (hAE hg)) he
    have hz : g⁻¹ * e ∈ D.Z := by
      refine (D.psi_eq_zero_iff hcard hge').1 ?_
      rw [D.psi_mul (D.E.inv_mem (hAE hg)) he, D.psi_inv (hAE hg), hge]; simp
    have := A.mul_mem hg (hZA hz)
    simpa using this

end HR

end CFSG.Applications.LeanEval.FiveTransitive
