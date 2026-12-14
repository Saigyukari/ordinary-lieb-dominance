module
public import OrdinaryLieb.Samples

/-! Rational witnesses for the comparison curves. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Envelope Envelope.Profile

set_option maxHeartbeats 6000000
local macro "verify_curve" : tactic =>
  `(tactic| norm_num [shortTest,longTest,ready,startCurve,endCurve,joinPoint,curve,
     Curve.X,Curve.r,Curve.average,Curve.g,baseUp,contribution,LogBound.low,LogBound.up,
     LogBound.P,LogBound.Q,H₀,minSize,maxSize,upper,fraction,Profile.slope,Profile.A,
     Profile.D,max_def,min_def,line1,line2,line3,line4,line5,line6,line7,line8,line9,line10])

theorem samples1 : Samples line1 := by
  constructor
  · refine long checked1.valid (K := 1.81) (N := 169) (M := 35.49) ?_
    verify_curve
  · refine long checked1.valid (K := 2.19) (N := 169) (M := 44.25) ?_
    verify_curve
  · refine long checked1.valid (K := 7.87) (N := 169) (M := 85.56) ?_
    verify_curve
  · refine long checked1.valid (K := 20.6) (N := 221) (M := 106.43) ?_
    verify_curve
  · refine long checked1.valid (K := 10.54) (N := 323) (M := 92.08) ?_
    verify_curve
  · refine long checked1.valid (K := 5.29) (N := 499) (M := 75.41) ?_
    verify_curve

theorem samples2 : Samples line2 := by
  constructor
  · refine short checked2.valid (K := 1.65) (N := 196) (M := 35.57) ?_
    verify_curve
  · refine long checked2.valid (K := 1.91) (N := 196) (M := 44.49) ?_
    verify_curve
  · refine long checked2.valid (K := 4.29) (N := 196) (M := 81.55) ?_
    verify_curve
  · refine long checked2.valid (K := 32.9) (N := 257) (M := 131.98) ?_
    verify_curve
  · refine long checked2.valid (K := 12.88) (N := 375) (M := 111.91) ?_
    verify_curve
  · refine long checked2.valid (K := 5.76) (N := 579) (M := 91.42) ?_
    verify_curve

theorem samples3 : Samples line3 := by
  constructor
  · refine short checked3.valid (K := 1.5) (N := 225) (M := 35.48) ?_
    verify_curve
  · refine short checked3.valid (K := 1.67) (N := 225) (M := 44.37) ?_
    verify_curve
  · refine long checked3.valid (K := 2.83) (N := 225) (M := 80.56) ?_
    verify_curve
  · refine long checked3.valid (K := 13.44) (N := 291) (M := 144.71) ?_
    verify_curve
  · refine long checked3.valid (K := 8.37) (N := 425) (M := 130.27) ?_
    verify_curve
  · refine long checked3.valid (K := 4.74) (N := 657) (M := 107.71) ?_
    verify_curve

theorem samples4 : Samples line4 := by
  constructor
  · refine short checked4.valid (K := 1.34) (N := 256) (M := 35.6) ?_
    verify_curve
  · refine short checked4.valid (K := 1.45) (N := 256) (M := 44.53) ?_
    verify_curve
  · refine long checked4.valid (K := 1.98) (N := 256) (M := 81.15) ?_
    verify_curve
  · refine long checked4.valid (K := 4.74) (N := 338) (M := 165.79) ?_
    verify_curve
  · refine long checked4.valid (K := 4.01) (N := 475) (M := 151.24) ?_
    verify_curve
  · refine long checked4.valid (K := 3.06) (N := 733) (M := 125.9) ?_
    verify_curve

theorem samples5 : Samples line5 := by
  constructor
  · refine short checked5.valid (K := 1.24) (N := 289) (M := 35.66) ?_
    verify_curve
  · refine short checked5.valid (K := 1.3) (N := 289) (M := 44.61) ?_
    verify_curve
  · refine long checked5.valid (K := 1.59) (N := 289) (M := 82.32) ?_
    verify_curve
  · refine long checked5.valid (K := 2.86) (N := 396) (M := 191.28) ?_
    verify_curve
  · refine long checked5.valid (K := 2.62) (N := 523) (M := 175.14) ?_
    verify_curve
  · refine long checked5.valid (K := 2.24) (N := 808) (M := 146.15) ?_
    verify_curve

end OrdinaryLieb.Tilt
