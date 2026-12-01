module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.Transfer
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.AbsBlock
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.Mul
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Decomp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.BlockAct

/-!
# Node `lf-QS-coverQ`: `AutCover` for a central cover `Q` of `adjointGroup τ K`

`QCtx` collects the corpus input for a covering group `Q ↠ adjointGroup τ K` with central kernel and
simple root elements `q sg k t` (E6sc, E7sc via the minuscule representation).  All the work is done
by lifting: `p`-elements over a given element are unique (`Z` has order prime to `p`), so conjugation
by lifts of torus elements and lifts of standard automorphisms act on `q sg k t` exactly as in the
adjoint group.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.QS

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.A NikolovSegal.Quasisimple.LargeField.E
open scoped Pointwise

/-- Data of a central cover of `adjointGroup τ K` by simple-root elements. -/
structure QCtx (τ : Tag) (K : Type) [Field K] (Q : Type) [Group Q] where
  ι : Q →* adjointGroup τ K
  surj : Function.Surjective ι
  kerEq : ι.ker = Subgroup.center Q
  perf : commutator Q = ⊤
  closed : CentrallyClosed.{0} Q
  q : Bool → Fin τ.rank → K → Q
  q_ι : ∀ sg k t, ι (q sg k t) = rootElt τ K sg k t
  q_add : ∀ sg k s t, q sg k (s + t) = q sg k s * q sg k t
  q_zero : ∀ sg k, q sg k 0 = 1
  Zp : ∀ z ∈ ι.ker, z ^ ringChar K = 1 → z = 1
  pat : ∀ z ∈ ι.ker, ∃ u : Fin τ.rank → Kˣ, z =
    (List.ofFn fun a : Fin τ.rank => q false a (u a) * q true a (-((u a)⁻¹ : Kˣ)) *
      q false a ((u a : K) - 1) * q true a 1 * q false a (-1)).prod

variable {τ : Tag} {K : Type} [Field K] [Finite K] {Q : Type} [Group Q]

namespace QCtx

variable (C : QCtx τ K Q)

/-- The additive family `q`. -/
@[expose] def fam : AbsFam Q K τ.rank where
  elt := C.q
  add := C.q_add
  zero := C.q_zero

theorem q_pow (sg : Bool) (k : Fin τ.rank) (t : K) : ∀ n : ℕ, C.q sg k t ^ n = C.q sg k (n • t)
  | 0 => by simp [C.q_zero]
  | n + 1 => by rw [pow_succ, q_pow sg k t n, ← C.q_add, succ_nsmul]

theorem q_pow_char (sg : Bool) (k : Fin τ.rank) (t : K) : C.q sg k t ^ ringChar K = 1 := by
  rw [q_pow, nsmul_eq_mul, ringChar.Nat.cast_ringChar, zero_mul, C.q_zero]

/-- `p`-elements over a given element of the adjoint group are unique. -/
theorem p_unique {u v : Q} (h : C.ι u = C.ι v) (hu : u ^ ringChar K = 1) (hv : v ^ ringChar K = 1) :
    u = v := by
  have hz : u⁻¹ * v ∈ C.ι.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  have hc : u⁻¹ * v ∈ Subgroup.center Q := C.kerEq ▸ hz
  have hcomm : Commute u (u⁻¹ * v) := Subgroup.mem_center_iff.1 hc u
  have hv' : v = u * (u⁻¹ * v) := by group
  have h1 : (u⁻¹ * v) ^ ringChar K = 1 := by
    have := congrArg (· ^ ringChar K) hv'
    simp only [hcomm.mul_pow, hu, hv, one_mul] at this
    exact this.symm
  have := C.Zp _ hz h1
  rw [inv_mul_eq_one] at this
  exact this

/-- A lift of a standard automorphism acts on the root elements `q` as in the adjoint group. -/
theorem act_lift (a : Fin τ.rank → Kˣ) (σ : K ≃+* K) (ε : ℕ) (γ : MulAut Q)
    (hγ : ∀ x, C.ι (γ x) = exactNormalAut τ K a σ ε (C.ι x)) (sg : Bool) (j : Fin τ.rank) (t : K) :
    γ (C.q sg j t) = C.q sg (exactPerm τ ε j) (acoef sg a (exactPerm τ ε j) * σ t) := by
  apply C.p_unique
  · rw [hγ, C.q_ι, C.q_ι]
    cases sg
    · exact exactNormalAut_adjX a σ ε j t
    · exact exactNormalAut_adjY a σ ε j t
  · rw [← map_pow, C.q_pow_char, map_one]
  · exact C.q_pow_char _ _ _

/-- Lifting torus conjugations. -/
theorem tor_lift (sg : Bool) (χ : Fin τ.rank → K) (hbar : adjointGroup τ K)
    (hc : ∀ j t, hbar * rootElt τ K sg j t * hbar⁻¹ = rootElt τ K sg j (χ j * t)) :
    ∃ h : Q, ∀ j t, h * C.q sg j t * h⁻¹ = C.q sg j (χ j * t) := by
  obtain ⟨h, hh⟩ := C.surj hbar
  refine ⟨h, fun j t => C.p_unique ?_ ?_ (C.q_pow_char _ _ _)⟩
  · rw [map_mul, map_mul, map_inv, hh, C.q_ι, C.q_ι, hc]
  · have : (h * C.q sg j t * h⁻¹) ^ ringChar K = h * (C.q sg j t ^ ringChar K) * h⁻¹ := by
      rw [← MulAut.conj_apply, ← map_pow]
      simp [MulAut.conj_apply, mul_assoc]
    rw [this, C.q_pow_char]; group

theorem map_center_aut {G : Type*} [Group G] (e : MulAut G) :
    (Subgroup.center G).map e.toMonoidHom = Subgroup.center G := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_center_iff] at hy
    rw [Subgroup.mem_center_iff]
    intro z
    have := hy (e.symm z)
    have h2 := congrArg e this
    simpa [map_mul] using h2
  · intro hx
    refine ⟨e.symm x, ?_, by simp⟩
    rw [SetLike.mem_coe, Subgroup.mem_center_iff]
    rw [Subgroup.mem_center_iff] at hx
    intro z
    have := hx (e z)
    have h2 := congrArg e.symm this
    simpa [map_mul] using h2

/-- Descent of an automorphism of `Q` to the adjoint group. -/
@[expose] def bar (β : MulAut Q) : MulAut (adjointGroup τ K) :=
  let e1 := QuotientGroup.quotientKerEquivOfSurjective C.ι C.surj
  e1.symm.trans ((QuotientGroup.congr C.ι.ker C.ι.ker β
    (by rw [C.kerEq]; exact map_center_aut β)).trans e1)

theorem bar_spec (β : MulAut Q) (x : Q) : C.bar β (C.ι x) = C.ι (β x) := by
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective C.ι C.surj).symm (C.ι x) =
      (QuotientGroup.mk x : Q ⧸ C.ι.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  simp only [bar, MulEquiv.trans_apply, h1]
  rw [show (QuotientGroup.mk x : Q ⧸ C.ι.ker) = QuotientGroup.mk' _ x from rfl,
    QuotientGroup.congr_mk']
  rfl

theorem aut_form (P : Equiv.Perm (Fin τ.rank)) (hτ : IsE τ)
    (hπ : ∀ ε : ℕ, ∃ b : Bool, ∀ j, exactPerm τ ε j = if b then P j else j) (β : MulAut Q) :
    ∃ g : Q, ∃ γ ∈ AbsStd C.fam P, β = MulAut.conj g * γ := by
  obtain ⟨gb, γb, ⟨a, σ, ε, rfl⟩, hbeta⟩ := stdE_form hτ (C.bar β)
  have hkc : C.ι.ker ≤ Subgroup.center Q := C.kerEq.le
  obtain ⟨γ, hγ⟩ := lift_aut C.closed C.perf C.ι C.surj hkc (exactNormalAut τ K a σ ε)
  obtain ⟨g, hg⟩ := C.surj gb
  have hβ' : ∀ x, C.ι ((MulAut.conj g * γ) x) = C.ι (β x) := by
    intro x
    calc C.ι ((MulAut.conj g * γ) x)
        = (MulAut.conj gb * exactNormalAut τ K a σ ε) (C.ι x) := by
          simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, hg, hγ]
      _ = C.bar β (C.ι x) := by rw [hbeta]
      _ = C.ι (β x) := C.bar_spec β x
  refine ⟨g, γ, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hπ ε
    refine ⟨b, fun sg j => if sg then (a j)⁻¹ else a j, fun _ => σ, fun sg j t => ?_⟩
    have := act_lift C a σ ε γ hγ sg j t
    show γ (C.q sg j t) = C.q sg (if b then P j else j) _
    rw [this]
    simp only [hb]
    cases sg <;> simp [acoef]
  · have hf : (β : Q →* Q) = ((MulAut.conj g * γ : MulAut Q) : Q →* Q) := by
      apply central_dev_eq C.perf
      intro x
      have : C.ι ((((MulAut.conj g * γ : MulAut Q) : Q →* Q) x)⁻¹ * (β : Q →* Q) x) = 1 := by
        simp only [map_mul, map_inv]
        change (C.ι ((MulAut.conj g * γ) x))⁻¹ * C.ι (β x) = 1
        rw [hβ', inv_mul_cancel]
      rw [← C.kerEq]
      exact this
    exact MulEquiv.ext fun x => congrArg (fun f : Q →* Q => f x) hf

end QCtx

section Cover

variable (P : Equiv.Perm (Fin τ.rank))

/-- The blocks. -/
theorem block_Q (hτ : IsE τ) (hP : ∀ j, P (P j) = j) (C : QCtx τ K Q)
    (hK : 12 < Nat.card K) (sg : Bool) (k : Fin τ.rank) :
      StdCover (Set.range (C.q sg k)) (AbsStd C.fam P) 10 := by
  obtain ⟨d, hd0, hd3, Htor⟩ := ex_torus_sg hτ
  have hblock := abs_block_sg C.fam P hP d hd0 (by nlinarith) sg k (fun lam => by
    obtain ⟨hb, hhb⟩ := Htor K sg k lam
    obtain ⟨h, hh⟩ := C.tor_lift sg _ hb hhb
    exact ⟨h, hh⟩)
  exact hblock.mono_len (by omega)

theorem stdCover_Q (hτ : IsE τ) (hP : ∀ j, P (P j) = j) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K], 12 < Nat.card K → ∀ (Q : Type) [Group Q]
      (C : QCtx τ K Q), StdCover (Set.univ : Set Q) (AbsStd C.fam P) (N * 10) := by
  obtain ⟨N0, hN0⟩ := ex_decomp τ
  refine ⟨N0 + 5 * τ.rank, fun K _ _ hK Q _ C => ?_⟩
  obtain ⟨k, sg, g, hg⟩ := hN0 K
  choose gt hgt using fun j => C.surj (g j)
  have hGblk := fun j : Fin N0 =>
    (block_Q P hτ hP C hK (sg j) (k j)).conj (gt j)
  have hSG := StdCover.prod (𝒜 := AbsStd C.fam P) (N := N0) (L := 10)
    (fun j => MulAut.conj (gt j) '' Set.range (C.q (sg j) (k j))) hGblk
  have hH : ∀ a : Fin τ.rank, StdCover
      (Set.range (C.q false a) * Set.range (C.q true a) * Set.range (C.q false a) *
        Set.range (C.q true a) * Set.range (C.q false a)) (AbsStd C.fam P) (10 + 10 + 10 + 10 + 10) :=
    fun a => stdCover_mul (stdCover_mul (stdCover_mul (stdCover_mul (block_Q P hτ hP C hK false a)
      (block_Q P hτ hP C hK true a)) (block_Q P hτ hP C hK false a)) (block_Q P hτ hP C hK true a))
      (block_Q P hτ hP C hK false a)
  have hST := StdCover.prod (𝒜 := AbsStd C.fam P) (N := τ.rank) (L := 10 + 10 + 10 + 10 + 10)
    (fun a => Set.range (C.q false a) * Set.range (C.q true a) * Set.range (C.q false a) *
        Set.range (C.q true a) * Set.range (C.q false a)) hH
  have hall := stdCover_mul hSG hST
  have hlen : N0 * 10 + τ.rank * (10 + 10 + 10 + 10 + 10) = (N0 + 5 * τ.rank) * 10 := by ring
  rw [hlen] at hall
  refine StdCover.mono_set hall ?_
  intro x _
  -- the part over the adjoint group
  obtain ⟨t, ht⟩ := hg (C.ι x)
  set y : Q := prodFin fun j : Fin N0 => gt j * C.q (sg j) (k j) (t j) * (gt j)⁻¹ with hy
  have hιy : C.ι y = C.ι x := by
    rw [hy, map_prodFin, ht]
    unfold patProd
    simp only [map_mul, map_inv, hgt, C.q_ι]
  have hz : y⁻¹ * x ∈ C.ι.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hιy, inv_mul_cancel]
  obtain ⟨u, hu⟩ := C.pat _ hz
  have hmemG : ∀ j, gt j * C.q (sg j) (k j) (t j) * (gt j)⁻¹ ∈
      MulAut.conj (gt j) '' Set.range (C.q (sg j) (k j)) :=
    fun j => ⟨_, ⟨t j, rfl⟩, by simp [MulAut.conj_apply]⟩
  have hmemT : ∀ a : Fin τ.rank, C.q false a (u a) * C.q true a (-((u a)⁻¹ : Kˣ)) *
      C.q false a ((u a : K) - 1) * C.q true a 1 * C.q false a (-1) ∈
      Set.range (C.q false a) * Set.range (C.q true a) * Set.range (C.q false a) *
        Set.range (C.q true a) * Set.range (C.q false a) :=
    fun a => Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩)
      ⟨_, rfl⟩) ⟨_, rfl⟩) ⟨_, rfl⟩
  exact ⟨y, ⟨fun j => gt j * C.q (sg j) (k j) (t j) * (gt j)⁻¹, hmemG, rfl⟩, y⁻¹ * x,
    ⟨fun a => C.q false a (u a) * C.q true a (-((u a)⁻¹ : Kˣ)) *
      C.q false a ((u a : K) - 1) * C.q true a 1 * C.q false a (-1), hmemT, hu⟩, by group⟩

theorem autCover_Q (hτ : IsE τ) (hP : ∀ j, P (P j) = j)
    (hπ : ∀ ε : ℕ, ∃ b : Bool, ∀ j, exactPerm τ ε j = if b then P j else j) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K], 12 < Nat.card K → ∀ (Q : Type) [Group Q]
      (C : QCtx τ K Q), AutCover Q (N * 10) := by
  obtain ⟨N, hN⟩ := stdCover_Q P hτ hP
  exact ⟨N, fun K _ _ hK Q _ C =>
    autCover_of_stdCover (fun β => C.aut_form P hτ hπ β) (hN K hK Q C)⟩

end Cover

end NikolovSegal.Quasisimple.LargeField.QS
