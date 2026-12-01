module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Basic

/-! # Perfect case: the E-block "derivative" (NS 2007 I, Lemma `Psi'(B)`) -/

public section

namespace NikolovSegal.KeyThm

universe u

variable {G : Type u} [Group G]

/-- The twisted commutator `a⁻¹ b⁻¹ a^γ b^δ`. -/
@[expose] def tw (a b γ δ : G) : G := a⁻¹ * b⁻¹ * pconj a γ * pconj b δ

theorem pcomm_block_id (x y a b : G) :
    pcomm (x * (pcomm x y * a * (pcomm x y)⁻¹)) (y * (x * pcomm x y * b * (x * pcomm x y)⁻¹)) =
      pcomm x y * tw a b ((pcomm x y)⁻¹ * y) ((pcomm x y)⁻¹ * x⁻¹) := by
  simp only [pcomm, tw, pconj]; group

theorem tw_conj_id (c E a b p q : G) :
    c * tw (E * a * E⁻¹) (E * b * E⁻¹) p q * E = c * E * tw a b (E⁻¹ * p * E) (E⁻¹ * q * E) := by
  simp only [tw, pconj]; group

/-- Perturbing the E-block by elements of a normal subgroup `N`: for suitable `γ δ` (depending only
on `x y`), every twisted-commutator product `∏ tw (a' i) (b' i) (γ i) (δ i)` is realised as
`(∏ [xᵢ aᵢ, yᵢ bᵢ]) = (∏ [xᵢ,yᵢ]) · ∏ tw …`. -/
theorem block_derivative (N : Subgroup G) [N.Normal] : ∀ (n : ℕ) (x y : Fin n → G),
    ∃ γ δ : Fin n → G, ∀ a' b' : Fin n → N, ∃ a b : Fin n → N,
      prodFin (fun i => pcomm (x i * (a i : G)) (y i * (b i : G))) =
        prodFin (fun i => pcomm (x i) (y i)) *
          prodFin (fun i => tw (a' i : G) (b' i : G) (γ i) (δ i)) := by
  intro n
  induction n with
  | zero => intro x y; exact ⟨Fin.elim0, Fin.elim0, fun a' b' => ⟨Fin.elim0, Fin.elim0, by simp only [prodFin, List.ofFn_zero, List.prod_nil, mul_one]⟩⟩
  | succ n ih =>
    intro x y
    obtain ⟨γ', δ', hih⟩ := ih (fun i => x i.succ) (fun i => y i.succ)
    set E : G := prodFin (fun i : Fin n => pcomm (x i.succ) (y i.succ)) with hE
    set c : G := pcomm (x 0) (y 0) with hc
    refine ⟨Fin.cons (E⁻¹ * (c⁻¹ * y 0) * E) γ', Fin.cons (E⁻¹ * (c⁻¹ * (x 0)⁻¹) * E) δ', ?_⟩
    intro a'' b''
    obtain ⟨aT, bT, hat⟩ := hih (fun i => a'' i.succ) (fun i => b'' i.succ)
    refine ⟨Fin.cons ⟨c * (E * (a'' 0 : G) * E⁻¹) * c⁻¹, ?_⟩ aT,
      Fin.cons ⟨x 0 * c * (E * (b'' 0 : G) * E⁻¹) * (x 0 * c)⁻¹, ?_⟩ bT, ?_⟩
    · exact Subgroup.Normal.conj_mem inferInstance _ (Subgroup.Normal.conj_mem inferInstance _ (a'' 0).2 _) _
    · exact Subgroup.Normal.conj_mem inferInstance _ (Subgroup.Normal.conj_mem inferInstance _ (b'' 0).2 _) _
    · simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
      simp only [prodFin] at hat
      rw [hat, pcomm_block_id]
      have := tw_conj_id c E (a'' 0 : G) (b'' 0 : G) (c⁻¹ * y 0) (c⁻¹ * (x 0)⁻¹)
      have h2 : (List.ofFn fun i => pcomm (x i.succ) (y i.succ)).prod = E := rfl
      rw [← hc, h2]
      have key : ∀ (c T E W T' : G), c * T * E = c * E * T' →
          c * T * (E * W) = c * E * (T' * W) := by
        intro c T E W T' h
        rw [← mul_assoc (c * T) E W, h, mul_assoc]
      exact key _ _ _ _ _ this

theorem prodFin_pad {m k : ℕ} (f : Fin (m + k) → G) (hf : ∀ j : Fin k, f (Fin.natAdd m j) = 1) :
    prodFin f = prodFin (fun i : Fin m => f (Fin.castAdd k i)) := by
  simp only [prodFin, List.ofFn_add, List.prod_append]
  have : (List.ofFn fun j : Fin k => f (Fin.natAdd m j)).prod = 1 := by
    simp [hf]
  rw [this, mul_one]
  rfl

/-- Surjectivity of the perturbed E-block onto cosets of `N`, from twisted-commutator
surjectivity on `D₀` coordinates (padded by trivial blocks). -/
theorem block_solve (N : Subgroup G) [N.Normal] (D₀ k : ℕ)
    (hq : ∀ γ δ : Fin D₀ → G, ∀ κ ∈ N, ∃ a b : Fin D₀ → N,
      κ = prodFin fun i => ((a i : G))⁻¹ * ((b i : G))⁻¹ * pconj (a i : G) (γ i) *
        pconj (b i : G) (δ i))
    (x y : Fin (D₀ + k) → G) (κ : G) (hκ : κ ∈ N) :
    ∃ a b : Fin (D₀ + k) → N,
      prodFin (fun i => pcomm (x i * (a i : G)) (y i * (b i : G))) =
        prodFin (fun i => pcomm (x i) (y i)) * κ := by
  obtain ⟨γ, δ, h⟩ := block_derivative N (D₀ + k) x y
  obtain ⟨a₀, b₀, hab⟩ := hq (fun i => γ (Fin.castAdd k i)) (fun i => δ (Fin.castAdd k i)) κ hκ
  let a' : Fin (D₀ + k) → N := fun i => if hi : (i : ℕ) < D₀ then a₀ ⟨i, hi⟩ else 1
  let b' : Fin (D₀ + k) → N := fun i => if hi : (i : ℕ) < D₀ then b₀ ⟨i, hi⟩ else 1
  obtain ⟨a, b, hb⟩ := h a' b'
  refine ⟨a, b, hb.trans ?_⟩
  congr 1
  rw [prodFin_pad, hab]
  · congr 1
    ext i
    simp [a', b', tw, pconj]
  · intro j
    simp [a', b', tw, pconj]

end NikolovSegal.KeyThm
