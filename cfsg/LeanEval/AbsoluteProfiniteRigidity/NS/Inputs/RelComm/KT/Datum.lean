module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QMN
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.easy.Perturb
public import Mathlib.Logic.Equiv.Fin.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.abelian.Block

/-! # Key Theorem with fixed generators: data and level cases (NS12 §3.2–3.3)

`g : Fin m → G` fixed; `rep g k : Fin (k*m) → G` repeats it `k` times (NS12: `g_{i+jr} = g_i`).
A datum is `B` blocks `v b : Fin (k*m) → G` with value `∏_b c(v b, rep g k)`; its directions in
block `b` are `(rep g k j)^{τ_j(rep g k, v b)}`.  `GenMod K`: in every block the directions generate
`G` modulo `K`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

/-- `g` repeated `k` times. -/
def rep {m : ℕ} (g : Fin m → G) (k : ℕ) : Fin (k * m) → G := fun j => g (finProdFinEquiv.symm j).2

/-- A datum: `B` blocks of length `k*m`. -/
abbrev FDatum (G : Type u) (B k m : ℕ) := Fin B → Fin (k * m) → G

/-- Value `∏_b c(v b, rep g k)`. -/
def FDatum.val {B k m : ℕ} (g : Fin m → G) (v : FDatum G B k m) : G :=
  prodFin fun b => cProd (v b) (rep g k)

/-- Directions of block `b`. -/
def FDatum.dir {B k m : ℕ} (g : Fin m → G) (v : FDatum G B k m) (b : Fin B) : Fin (k * m) → G :=
  fun j => cj (rep g k j) (tau (rep g k) (v b) j)

def FDatum.InH {B k m : ℕ} (v : FDatum G B k m) (H : Subgroup G) : Prop := ∀ b j, v b j ∈ H

def FDatum.GenMod {B k m : ℕ} (g : Fin m → G) (v : FDatum G B k m) (K : Subgroup G) : Prop :=
  ∀ b, Subgroup.closure (Set.range (v.dir g b)) ⊔ K = ⊤

open KeyThm

/-- **Easy case** (`[Z,G] ≠ 1`, `K = [Z,G]`): perturb one period of block 0 by elements of `Z`.
`[Z,H] = 1` (`IsZOf.commutator_H_eq_bot`), so the derivative is `∏_j [a_j, g_j]` untwisted;
`[Z,G] = ∏_i [Z,g_i]` (`Z` abelian, the sum of the `[Z,g_i]` is `G`-invariant); `K ≤ Φ(G)`
(`IsZOf.le_frattini`-type argument as in `KeyThm.case_easy`) keeps generation. -/
theorem fcase_easy [Finite G] {m B k : ℕ} (hB : 0 < B) (hk : 0 < k) (g : Fin m → G)
    (hg : Subgroup.closure (Set.range g) = ⊤)
    (H N Z : Subgroup G) [H.Normal] (hH : ⁅H, (⊤ : Subgroup G)⁆ = H) (hNH : N ≤ H)
    (hN : IsQMN N) (hZ : IsZOf N Z) (hZc : ⁅Z, (⊤ : Subgroup G)⁆ ≠ ⊥)
    (h : G) (v : FDatum G B k m) (hvH : v.InH H) (hvg : v.GenMod g ⁅Z, (⊤ : Subgroup G)⁆)
    (hv : (v.val g)⁻¹ * h ∈ ⁅Z, (⊤ : Subgroup G)⁆) :
    ∃ w : FDatum G B k m, w.InH H ∧ w.GenMod g ⊥ ∧ w.val g = h := by
  classical
  haveI : Z.Normal := hZ.1
  set K := ⁅Z, (⊤ : Subgroup G)⁆ with hKdef
  haveI hKn : K.Normal := inferInstance
  have hZH : Z ≤ H := hZ.2.1.le.trans hNH
  have hcomm : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a := by
    intro a ha b hb
    have := Subgroup.commutator_mem_commutator ha (hZH hb)
    rw [hZ.commutator_H_eq_bot hN hNH hH, Subgroup.mem_bot] at this
    exact (commutatorElement_eq_one_iff_mul_comm.1 this)
  have hΦ : K ≤ frattini G := (Subgroup.commutator_le_left Z ⊤).trans (hZ.le_frattini hN)
  obtain ⟨n, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  set y := rep g k with hy
  set u := v (Fin.last n) with hu
  have hgen : ∀ b, Subgroup.closure (Set.range (v.dir g b)) = ⊤ :=
    fun b => closure_eq_top_of_sup_le_frattini hΦ (hvg b)
  set τ := tau y u with hτ
  set d : Fin (k * m) → G := fun j => cj (y j) (τ j) with hd
  have hdlast : v.dir g (Fin.last n) = d := rfl
  set R : G := prodFin fun i : Fin n => cProd (v i.castSucc) y with hR
  set c : G := cProd u y with hc
  have hval : v.val g = R * c := by
    unfold FDatum.val; rw [prodFin_succ'']
  have hq : h * (v.val g)⁻¹ ∈ K := by
    have := Subgroup.Normal.conj_mem hKn _ hv (v.val g)
    have e : v.val g * ((v.val g)⁻¹ * h) * (v.val g)⁻¹ = h * (v.val g)⁻¹ := by group
    rwa [e] at this
  have hP : R⁻¹ * (h * (v.val g)⁻¹) * R ∈ K := by
    have := Subgroup.Normal.conj_mem hKn _ hq R⁻¹
    simpa using this
  obtain ⟨b, hbZ, hb⟩ := exists_prod_pcomm_of_comm Z hcomm d (hgen _) hP
  set a : Fin (k * m) → G := fun j => τ j * b j * (τ j)⁻¹ with ha
  have haZ : ∀ j, a j ∈ Z := fun j => Subgroup.Normal.conj_mem inferInstance _ (hbZ j) _
  have hcj : ∀ j, cj (tc (a j) (y j)) (τ j) = pcomm (b j) (d j) := by
    intro j; simp only [ha, cj, tc, pcomm, hd]; group
  have hmul : cProd (fun j => a j * u j) y * c⁻¹ = R⁻¹ * (h * (v.val g)⁻¹) * R := by
    rw [← hb, hc, cProd_mul_left]
    congr 1; funext j; exact hcj j
  set u' : Fin (k * m) → G := fun j => a j * u j with hu'
  set v' : FDatum G (n + 1) k m := Function.update v (Fin.last n) u' with hv'
  have hv'last : v' (Fin.last n) = u' := by simp [hv']
  have hv'cs : ∀ i : Fin n, v' i.castSucc = v i.castSucc := fun i => by
    simp [hv', Function.update_of_ne (Fin.castSucc_lt_last i).ne]
  refine ⟨v', ?_, ?_, ?_⟩
  · intro b' j
    induction b' using Fin.lastCases with
    | last => rw [hv'last]; exact H.mul_mem (hZH (haZ j)) (hvH _ j)
    | cast i => rw [hv'cs]; exact hvH _ j
  · intro b'
    rw [sup_bot_eq]
    induction b' using Fin.lastCases with
    | cast i =>
      have : v'.dir g i.castSucc = v.dir g i.castSucc := by
        funext j; simp only [FDatum.dir, hv'cs]
      rw [this]; exact hgen _
    | last =>
      apply closure_eq_top_of_sup_le_frattini hΦ
      have e1 : Subgroup.closure (Set.range (v'.dir g (Fin.last n))) =
          Subgroup.closure (Set.range fun j => cj (y j) (u' j * hPre y j)) := by
        have := closure_tau_eq y u'
        have e : v'.dir g (Fin.last n) = fun j => cj (y j) (tau y u' j) := by
          funext j
          show cj (rep g k j) (tau (rep g k) (v' (Fin.last n)) j) = _
          rw [hv'last]
        rw [e]; exact this
      have e0 : Subgroup.closure (Set.range d) =
          Subgroup.closure (Set.range fun j => cj (y j) (u j * hPre y j)) := closure_tau_eq y u
      rw [e1]
      have h1 : Subgroup.closure (Set.range fun j => cj (y j) (u j * hPre y j)) ⊔ K = ⊤ := by
        have := hvg (Fin.last n)
        rwa [show v.dir g (Fin.last n) = d from hdlast, e0] at this
      have hle : Subgroup.closure (Set.range fun j => cj (y j) (u j * hPre y j)) ≤
          Subgroup.closure (Set.range fun j => cj (y j) (u' j * hPre y j)) ⊔ K := by
        rw [Subgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        have hκ : (y j)⁻¹ * (a j)⁻¹ * y j * a j ∈ K := by
          have e : (y j)⁻¹ * (a j)⁻¹ * y j * a j = (pcomm (a j) (y j))⁻¹ := by
            unfold pcomm; group
          rw [e]; exact K.inv_mem (pcomm_mem_commutator (haZ j) _)
        have hk : (u j * hPre y j)⁻¹ * ((y j)⁻¹ * (a j)⁻¹ * y j * a j) * (u j * hPre y j) ∈ K := by
          have := Subgroup.Normal.conj_mem hKn _ hκ (u j * hPre y j)⁻¹
          simpa using this
        have e : cj (y j) (u j * hPre y j) =
            cj (y j) (u' j * hPre y j) *
              ((u j * hPre y j)⁻¹ * ((y j)⁻¹ * (a j)⁻¹ * y j * a j) * (u j * hPre y j))⁻¹ := by
          simp only [cj, hu']; group
        show cj (y j) (u j * hPre y j) ∈ _
        rw [e]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨j, rfl⟩))
          (Subgroup.inv_mem _ (Subgroup.mem_sup_right hk))
      rw [eq_top_iff, ← h1]
      exact sup_le hle le_sup_right
  · unfold FDatum.val
    rw [prodFin_succ'']
    simp only [hv'last, hv'cs]
    have h2 := mul_inv_eq_iff_eq_mul.1 hmul
    show R * cProd u' y = h
    rw [h2, hval]; group

/-- **Abelian case** (`[Z,G] = 1`, `N` abelian, `K = N`): perturb block 0 by `a ∈ N^{km}`
(`cProd_mul_left`); the derivative `a ↦ ∏_j [a_j,g_j]^{τ_j}` is a homomorphism `N^{km} → N`
killing `Z^{km}`, onto `N` (directions generate mod `N`, so `[N,⟨dirs⟩] = [N,G] = N`), fibres
`|N/Z|^{km}/|N|` mod `Z`.  Non-generating perturbations (via `closure_tau_eq`, i.e. conjugates
`t_j^{c_j}`) are `≤ |N/Z|^d ∏_j |Z|·|C_{N/Z}(t_j)|` (`card_nongen_conj_lifts_le`, `d = m`); as
`t_j` is conjugate to `g_{j mod m}` and `∏_i |N/Z : C(g_i)| ≥ |N/Z|`, and `|N| ≤ |N/Z|^m`
(`N = Σ_i [N,g_i]`, each a homomorphic image of `N/Z`), `k > 2m` suffices.  Block 0 is solved
for `κ = (v.val)⁻¹ h` (up to the conjugation in `cProd_mul_left`/block order); every other block `b`
is perturbed inside the fibre of `1` (value unchanged) by the same count, to make it generate. -/
theorem fcase_abelian (m : ℕ) : ∃ k₀ : ℕ, ∀ (G : Type u) [Group G] (B k : ℕ), 0 < B → k₀ ≤ k →
    ∀ [Finite G] (g : Fin m → G), Subgroup.closure (Set.range g) = ⊤ →
    ∀ (H N Z : Subgroup G) [H.Normal], ⁅H, (⊤ : Subgroup G)⁆ = H → N ≤ H →
    IsQMN N → IsZOf N Z → ⁅Z, (⊤ : Subgroup G)⁆ = ⊥ → ⁅N, N⁆ = ⊥ →
    ∀ (h : G) (v : FDatum G B k m), v.InH H → v.GenMod g N → (v.val g)⁻¹ * h ∈ N →
    ∃ w : FDatum G B k m, w.InH H ∧ w.GenMod g ⊥ ∧ w.val g = h := by
  refine ⟨2 * m + 1, ?_⟩
  intro G _ B k hB hk _ g hg H N Z _ hH hNH hN hZ hZc hNN h v hvH hvg hvh
  haveI : N.Normal := hN.1
  haveI : Z.Normal := hZ.1
  haveI : IsMulCommutative N := ⟨⟨fun a b => by
    have h1 := Subgroup.commutator_mem_commutator a.2 b.2
    rw [hNN, Subgroup.mem_bot] at h1
    exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.1 h1)⟩⟩
  have hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N := hN.2.1
  have hZΦ : Z ≤ frattini G := hZ.le_frattini hN
  have hZne : Z ≠ N := hZ.2.1.ne
  have hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N := by
    intro M hM hZM hMN
    by_cases hlt : M < N
    · exact Or.inl (le_antisymm (hZ.2.2 M hM hlt) hZM)
    · exact Or.inr (eq_of_le_of_not_lt hMN hlt)
  have hκ : h * (v.val g)⁻¹ ∈ N := by
    have := Subgroup.Normal.conj_mem inferInstance _ hvh (v.val g)
    convert this using 1
    group
  let x : Fin B → N := fun b => if b = ⟨0, hB⟩ then ⟨h * (v.val g)⁻¹, hκ⟩ else 1
  have hx : ∀ b, ((x b : N) : G) = if b = ⟨0, hB⟩ then h * (v.val g)⁻¹ else 1 := by
    intro b
    by_cases hb : b = ⟨0, hB⟩ <;> simp [x, hb]
  have hsol : ∀ b, ∃ a : Fin (k * m) → N,
      cProd (fun j => (a j : G) * v b j) (rep g k) = (x b : G) * cProd (v b) (rep g k) ∧
      Subgroup.closure (Set.range fun j => cj (rep g k j)
        (tau (rep g k) (fun j => (a j : G) * v b j) j)) = ⊤ := fun b =>
    AbelianKT.block_solve N Z (by omega) rfl g hg (fun j => (finProdFinEquiv.symm j).2)
      (fun i => AbelianKT.card_fiber_prodEquiv k m i) hZ.2.1.le hZΦ hZne hmin hZc hN1 (v b)
      (hvg b) (x b)
  choose a ha hgen using hsol
  refine ⟨fun b j => (a b j : G) * v b j, fun b j => H.mul_mem (hNH (a b j).2) (hvH b j),
    fun b => ?_, ?_⟩
  · rw [sup_bot_eq]
    exact hgen b
  · show prodFin (fun b => cProd (fun j => (a b j : G) * v b j) (rep g k)) = h
    simp only [ha, hx]
    rw [AbelianKT.prodFin_head_mul hB (h * (v.val g)⁻¹) (fun b => cProd (v b) (rep g k))]
    show h * (v.val g)⁻¹ * v.val g = h
    group

end NikolovSegal.RelComm
