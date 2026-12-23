module

public import SharpMordellDefs
public import Alpoge.SharpMordellConjecture

/-! # AlpogeBridge: the `LineHeightWith` input from Alpöge's sharp Mordell theorem

Discharges `SilvermanElliptic.SharpMordell.SharpMordellLineHeight` (the verbatim copy of the
`LineHeightWith` component of `HeightAckermannBounds`) from the trusted statement
`Alpoge.SharpMordellConjecture.statement`, by transporting a `Pair` across the two verbatim
copies of the definitions.  This is the single external input of Proposition 5.3(2). -/

@[expose] public section

namespace SilvermanElliptic

namespace SharpMordell

/-- `LineHeightWith n s (1 + 1/(s+1)) (1 + 1/(s+1)) (ack 16 (s + 5))` for all `n ≤ s`, from
`Alpoge.SharpMordellConjecture.statement` (`AckermannBounds → HeightAckermannBounds`). -/
theorem sharpMordellLineHeight_of_alpoge : SharpMordellLineHeight := by
  intro s n hns F E _ _ _ _ _ P u f α S hF hPoly hSplit hGood
  have hLH := (Alpoge.SharpMordellConjecture.statement.2.2.2.2.1.2.2.1 s).1 n hns
  let C' : Alpoge.SharpMordellConjecture.Arithmetic.SmoothCurve F :=
    { X := P.C.X
      hom := P.C.hom
      smooth := P.C.smooth
      proper := P.C.proper
      integral := P.C.integral }
  let P' : Alpoge.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F :=
    { C := C'
      x := P.x
      Δ := P.Δ
      closed := P.closed
      off := P.off }
  exact hLH F E P' u f α S hF hPoly hSplit hGood

end SharpMordell

end SilvermanElliptic
