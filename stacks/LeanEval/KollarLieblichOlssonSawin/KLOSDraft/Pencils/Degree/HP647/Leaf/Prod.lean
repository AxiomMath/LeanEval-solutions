module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini

set_option maxSynthPendingDepth 3

/-!
# `IsGeneral` on products: pulling back along the projections
-/

@[expose] public noncomputable section

namespace KLOS.HP647.Leaf

variable {k : Type*} [Field k] [Infinite k]

/-- `P` general on `V` implies `P ∘ fst` general on `V × W`. -/
theorem isGeneral_comp_fst {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] {P : V → Prop}
    (h : Bertini.IsGeneral (k := k) P) : Bertini.IsGeneral (k := k) (fun p : V × W => P p.1) :=
  Bertini.IsGeneral.comap_surj (LinearMap.fst k V W) LinearMap.fst_surjective h

/-- `P` general on `W` implies `P ∘ snd` general on `V × W`. -/
theorem isGeneral_comp_snd {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] {P : W → Prop}
    (h : Bertini.IsGeneral (k := k) P) : Bertini.IsGeneral (k := k) (fun p : V × W => P p.2) :=
  Bertini.IsGeneral.comap_surj (LinearMap.snd k V W) LinearMap.snd_surjective h

end KLOS.HP647.Leaf

end
