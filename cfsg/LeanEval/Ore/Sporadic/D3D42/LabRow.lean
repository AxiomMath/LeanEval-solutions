module

public import LeanEval.Ore.Sporadic.D3D42.Data
public import LeanEval.Ore.Sporadic.CertKit.Decomp

public section

namespace CFSG.LeanEval.Ore.CertKit.D3D42

@[expose] noncomputable def labRow (p : ℕ) : Bool :=
  (List.range data.n).all fun q =>
    data.lab (data.E.dg data.CA p) (data.E.dg data.CA q) == data.lab p q &&
    data.lab (data.E.dg data.CB p) (data.E.dg data.CB q) == data.lab p q

end CFSG.LeanEval.Ore.CertKit.D3D42
