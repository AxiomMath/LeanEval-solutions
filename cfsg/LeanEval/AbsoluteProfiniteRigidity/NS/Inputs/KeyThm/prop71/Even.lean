module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Final

/-! # Auxiliary facts for the case `p = 2` -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

section Squares

/-- `[a,b]` as a product of squares. -/
theorem pcomm_eq_sq (a b : G) : pcomm a b = (a ^ 2)⁻¹ * (a * b⁻¹) ^ 2 * b ^ 2 := by
  simp only [pcomm, pow_two]; group

variable (N Z : Subgroup G) [SolCtx N Z]

theorem sq_mem_commutator_gen {c a : G} (hc : c ∈ N) (ha : a ∈ N) (ha2 : a ^ 2 ∈ Z) (g : G)
    (hcg : c = pcomm a g) : c ^ 2 ∈ ⁅N, N⁆ := by
  have hcen := SolCtx.comm_center N Z
  have h1 : pcomm (a * a) g = pconj (pcomm a g) a * pcomm a g := pcomm_mul_left a a g
  have h2 : pcomm (a * a) g = 1 := by
    rw [← pow_two]; exact pcomm_central_left (SolCtx.center_le N ha2) g
  have h3 : pconj c a = c * pcomm c a := pconj_eq_mul_pcomm c a
  rw [← hcg, h3] at h1
  have hmem : pcomm c a ∈ ⁅N, N⁆ := pcomm_mem_commutator N hc ha
  have hcent := pcomm_central N hcen hc ha
  have : c ^ 2 = (pcomm c a)⁻¹ := by
    have h4 : c * pcomm c a * c = 1 := h1.symm.trans h2
    have h5 : c * pcomm c a * c = c * c * pcomm c a := by
      rw [mul_assoc, ← hcent c]; group
    rw [h5] at h4
    rw [eq_inv_iff_mul_eq_one, pow_two]; exact h4
  rw [this]; exact Subgroup.inv_mem _ hmem

theorem sq_mem_commutator (hNG : ⁅N, (⊤ : Subgroup G)⁆ = N) (h2 : ∀ a ∈ N, a ^ 2 ∈ Z) :
    ∀ a ∈ N, a ^ 2 ∈ ⁅N, N⁆ := by
  have hcen := SolCtx.comm_center N Z
  let Nsq : Subgroup G :=
    { carrier := {n | n ∈ N ∧ n ^ 2 ∈ ⁅N, N⁆}
      one_mem' := ⟨N.one_mem, by simp [Subgroup.one_mem]⟩
      mul_mem' := by
        rintro n m ⟨hn, hn2⟩ ⟨hm, hm2⟩
        refine ⟨N.mul_mem hn hm, ?_⟩
        have hcm : pcomm m n ∈ ⁅N, N⁆ := pcomm_mem_commutator N hm hn
        have hcent := pcomm_central N hcen hm hn
        have : (n * m) ^ 2 = n ^ 2 * m ^ 2 * pcomm m n := by
          have e : m * n = n * m * pcomm m n := pcomm_mul_eq m n
          calc (n * m) ^ 2 = n * (m * n) * m := by simp only [pow_two]; group
            _ = n * (n * m * pcomm m n) * m := by rw [e]
            _ = n * n * m * (pcomm m n * m) := by group
            _ = n * n * m * (m * pcomm m n) := by rw [← hcent m]
            _ = n ^ 2 * m ^ 2 * pcomm m n := by simp only [pow_two]; group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hn2 hm2) hcm
      inv_mem' := by
        rintro n ⟨hn, hn2⟩
        refine ⟨N.inv_mem hn, ?_⟩
        rw [inv_pow]; exact Subgroup.inv_mem _ hn2 }
  have hle : ⁅N, (⊤ : Subgroup G)⁆ ≤ Nsq := by
    rw [Subgroup.commutator_def]
    refine (Subgroup.closure_le Nsq).mpr ?_
    rintro _ ⟨g₁, hg₁, g₂, -, rfl⟩
    have hc : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = pcomm g₁⁻¹ g₂⁻¹ := by simp only [pcomm]; group
    have hcN : pcomm g₁⁻¹ g₂⁻¹ ∈ N := pcomm_mem_normal N (N.inv_mem hg₁) _
    have ha2 : (g₁⁻¹) ^ 2 ∈ Z := by
      rw [inv_pow]; exact Z.inv_mem (h2 g₁ hg₁)
    show g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ Nsq
    rw [hc]
    exact ⟨hcN, sq_mem_commutator_gen N Z hcN (N.inv_mem hg₁) ha2 _ rfl⟩
  intro a ha
  have ha' : a ∈ ⁅N, (⊤ : Subgroup G)⁆ := by rw [hNG]; exact ha
  exact (hle ha').2

end Squares

end NikolovSegal.KeyThm.Prop71

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

section PMul

theorem pmul_aux {G : Type*} [Group G] (U V A B ρ σ κ : G) (hρ : ∀ g, g * ρ = ρ * g)
    (hσ : ∀ g, g * σ = σ * g) (hVA : V * A = A * V * σ) :
    U * ρ * V * (A * B * κ) = U * A * (V * B) * (ρ * σ * κ) := by
  calc U * ρ * V * (A * B * κ) = U * ρ * (V * A) * B * κ := by simp only [mul_assoc]
    _ = U * ρ * (A * V * σ) * B * κ := by rw [hVA]
    _ = U * (ρ * A) * V * σ * B * κ := by simp only [mul_assoc]
    _ = U * (A * ρ) * V * σ * B * κ := by rw [← hρ A]
    _ = U * A * (ρ * V) * σ * B * κ := by simp only [mul_assoc]
    _ = U * A * (V * ρ) * σ * B * κ := by rw [← hρ V]
    _ = U * A * V * (ρ * σ) * B * κ := by simp only [mul_assoc]
    _ = U * A * V * (σ * ρ) * B * κ := by rw [← hρ σ]
    _ = U * A * V * σ * (ρ * B) * κ := by simp only [mul_assoc]
    _ = U * A * V * σ * (B * ρ) * κ := by rw [← hρ B]
    _ = U * A * V * (σ * B) * ρ * κ := by simp only [mul_assoc]
    _ = U * A * V * (B * σ) * ρ * κ := by rw [← hσ B]
    _ = U * A * (V * B) * (σ * ρ * κ) := by simp only [mul_assoc]
    _ = U * A * (V * B) * (ρ * σ * κ) := by rw [hρ σ]

theorem prodFin_succ {M : Type*} [Monoid M] {m : ℕ} (f : Fin (m + 1) → M) :
    prodFin f = f 0 * prodFin (fun i : Fin m => f i.succ) := by
  simp [prodFin, List.ofFn_succ]

theorem prodFin_zero {M : Type*} [Monoid M] (f : Fin 0 → M) : prodFin f = 1 := by
  simp [prodFin]

theorem prodFin_pcomm_mem (N : Subgroup G) [N.Normal] {m : ℕ} (x b : Fin m → G)
    (hb : ∀ j, b j ∈ N) : prodFin (fun j => pcomm (b j) (x j)) ∈ N := by
  unfold prodFin
  refine Subgroup.list_prod_mem _ ?_
  intro y hy
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
  exact pcomm_mem_normal N (hb j) _

theorem P_mul (N Z : Subgroup G) [SolCtx N Z] :
    ∀ (m : ℕ) (x b b' : Fin m → G), (∀ j, b j ∈ N) → (∀ j, b' j ∈ N) →
    ∃ κ ∈ ⁅N, N⁆, prodFin (fun j => pcomm (b j * b' j) (x j)) =
      prodFin (fun j => pcomm (b j) (x j)) * prodFin (fun j => pcomm (b' j) (x j)) * κ := by
  have hcen := SolCtx.comm_center N Z
  intro m
  induction m with
  | zero =>
    intro x b b' _ _
    exact ⟨1, Subgroup.one_mem _, by simp [prodFin_zero]⟩
  | succ m ih =>
    intro x b b' hb hb'
    obtain ⟨κt, hκt, hIH⟩ := ih (fun i => x i.succ) (fun i => b i.succ) (fun i => b' i.succ)
      (fun i => hb _) (fun i => hb' _)
    set U := pcomm (b 0) (x 0) with hU
    set V := pcomm (b' 0) (x 0) with hV
    set A := prodFin (fun i : Fin m => pcomm (b i.succ) (x i.succ)) with hA
    set B := prodFin (fun i : Fin m => pcomm (b' i.succ) (x i.succ)) with hB
    have hUN : U ∈ N := pcomm_mem_normal N (hb 0) _
    have hVN : V ∈ N := pcomm_mem_normal N (hb' 0) _
    have hAN : A ∈ N := prodFin_pcomm_mem N _ _ (fun i => hb _)
    have hρ : pcomm U (b' 0) ∈ ⁅N, N⁆ := pcomm_mem_commutator N hUN (hb' 0)
    have hσ : pcomm V A ∈ ⁅N, N⁆ := pcomm_mem_commutator N hVN hAN
    refine ⟨pcomm U (b' 0) * pcomm V A * κt,
      Subgroup.mul_mem _ (Subgroup.mul_mem _ hρ hσ) hκt, ?_⟩
    rw [prodFin_succ, prodFin_succ (fun j => pcomm (b j) (x j)),
      prodFin_succ (fun j => pcomm (b' j) (x j))]
    show pcomm (b 0 * b' 0) (x 0) * prodFin (fun i : Fin m => pcomm (b i.succ * b' i.succ) (x i.succ)) = _
    rw [hIH, pcomm_mul_left, pconj_eq_mul_pcomm]
    have cρ := fun g => (Subgroup.mem_center_iff.mp (hcen hρ) g)
    have cσ := fun g => (Subgroup.mem_center_iff.mp (hcen hσ) g)
    have cκ := fun g => (Subgroup.mem_center_iff.mp (hcen hκt) g)
    have hVA : V * A = A * V * pcomm V A := pcomm_mul_eq V A
    exact pmul_aux U V A B _ _ κt cρ cσ hVA

end PMul

end NikolovSegal.KeyThm.Prop71

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

section Sigma

theorem pcomm_gen_mem (N Z : Subgroup G) [SolCtx N Z] [Finite G] {m : ℕ} (x : Fin m → G)
    (hx : Subgroup.closure (Set.range x) ⊔ ⁅N, N⁆ = ⊤) {c : G} (hc : c ∈ N) (g : G) :
    ∃ b : Fin m → N, ∃ ν ∈ ⁅N, N⁆, prodFin (fun j => pcomm (b j : G) (x j)) = pcomm c g * ν := by
  have hcen := SolCtx.comm_center N Z
  have hgT : g ∈ Subgroup.closure (Set.range x) ⊔ ⁅N, N⁆ := by rw [hx]; trivial
  obtain ⟨y, hy, ν₀, hν₀, hyν⟩ := Subgroup.mem_sup_of_normal_right.mp hgT
  obtain ⟨w, hw⟩ := exists_list_of_mem_closure x hy
  obtain ⟨L, Q, hLQ⟩ := telescope N hcen x w
  refine ⟨fun j => ⟨evalL (L j) c, evalL_mem N hc (L j)⟩, evalQ Q c, ?_, ?_⟩
  · exact evalQ_mem N Q ⟨c, hc⟩
  · show prodFin (fun j => pcomm (evalL (L j) c) (x j)) = _
    rw [hLQ c hc, hw, ← hyν, pcomm_mul_pconj_telescope]
    rw [pcomm_central_right (hcen hν₀) _, mul_one]

theorem exists_vec_mod (N Z : Subgroup G) [SolCtx N Z] [Finite G]
    (hNG : ⁅N, (⊤ : Subgroup G)⁆ = N) {m : ℕ} (x : Fin m → G)
    (hx : Subgroup.closure (Set.range x) ⊔ ⁅N, N⁆ = ⊤) :
    ∀ a ∈ N, ∃ b : Fin m → N, ∃ ν ∈ ⁅N, N⁆, prodFin (fun j => pcomm (b j : G) (x j)) = a * ν := by
  have hcen := SolCtx.comm_center N Z
  let Pr : G → Prop := fun a =>
    ∃ b : Fin m → N, ∃ ν ∈ ⁅N, N⁆, prodFin (fun j => pcomm (b j : G) (x j)) = a * ν
  have hPr1 : Pr 1 := ⟨fun _ => 1, 1, Subgroup.one_mem _, by simp [prodFin, pcomm_one_left]⟩
  have hPrmul : ∀ a a', Pr a → Pr a' → Pr (a * a') := by
    rintro a a' ⟨b, ν, hν, hb⟩ ⟨b', ν', hν', hb'⟩
    obtain ⟨κ, hκ, hP⟩ := P_mul N Z m x (fun j => (b j : G)) (fun j => (b' j : G))
      (fun j => (b j).2) (fun j => (b' j).2)
    refine ⟨fun j => b j * b' j, ν * ν' * κ, ?_, ?_⟩
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hν hν') hκ
    · show prodFin (fun j => pcomm ((b j : G) * b' j) (x j)) = _
      rw [hP]
      have h1 : prodFin (fun j => pcomm (b j : G) (x j)) = a * ν := hb
      have h2 : prodFin (fun j => pcomm (b' j : G) (x j)) = a' * ν' := hb'
      rw [h1, h2]
      have cν := fun g => Subgroup.mem_center_iff.mp (hcen hν) g
      calc a * ν * (a' * ν') * κ = a * (ν * a') * ν' * κ := by simp only [mul_assoc]
        _ = a * (a' * ν) * ν' * κ := by rw [← cν a']
        _ = a * a' * (ν * ν' * κ) := by simp only [mul_assoc]
  let R : Subgroup G :=
    { carrier := {a | a ∈ N ∧ Pr a}
      one_mem' := ⟨N.one_mem, hPr1⟩
      mul_mem' := fun {a a'} ha ha' => ⟨N.mul_mem ha.1 ha'.1, hPrmul a a' ha.2 ha'.2⟩
      inv_mem' := by
        rintro a ⟨haN, haP⟩
        refine ⟨N.inv_mem haN, ?_⟩
        have hpow : ∀ n : ℕ, Pr (a ^ n) := by
          intro n
          induction n with
          | zero => simpa using hPr1
          | succ n ih => rw [pow_succ]; exact hPrmul _ _ ih haP
        have hpos : 0 < orderOf a := orderOf_pos a
        have : a⁻¹ = a ^ (orderOf a - 1) := by
          rw [eq_comm, ← mul_eq_one_iff_eq_inv', ← pow_succ', Nat.sub_add_cancel hpos,
            pow_orderOf_eq_one]
        rw [this]; exact hpow _ }
  have hle : ⁅N, (⊤ : Subgroup G)⁆ ≤ R := by
    rw [Subgroup.commutator_def]
    refine (Subgroup.closure_le R).mpr ?_
    rintro _ ⟨g₁, hg₁, g₂, -, rfl⟩
    have hc : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = pcomm g₁⁻¹ g₂⁻¹ := by simp only [pcomm]; group
    show g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ R
    rw [hc]
    exact ⟨pcomm_mem_normal N (N.inv_mem hg₁) _, pcomm_gen_mem N Z x hx (N.inv_mem hg₁) _⟩
  intro a ha
  have ha' : a ∈ ⁅N, (⊤ : Subgroup G)⁆ := by rw [hNG]; exact ha
  exact (hle ha').2

end Sigma

end NikolovSegal.KeyThm.Prop71
