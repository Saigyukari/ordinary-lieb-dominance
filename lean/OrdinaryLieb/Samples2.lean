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

theorem samples6 : Samples line6 := by
  constructor
  · refine short checked6.valid (K := 1.25) (N := 324) (M := 35.75) ?_
    verify_curve
  · refine short checked6.valid (K := 1.32) (N := 324) (M := 44.76) ?_
    verify_curve
  · refine long checked6.valid (K := 1.52) (N := 324) (M := 83.46) ?_
    verify_curve
  · refine long checked6.valid (K := 1.52) (N := 427) (M := 195.31) ?_
    verify_curve
  · refine long checked6.valid (K := 1.52) (N := 571) (M := 201.98) ?_
    verify_curve
  · refine long checked6.valid (K := 1.52) (N := 881) (M := 168.43) ?_
    verify_curve

theorem samples7 : Samples line7 := by
  constructor
  · refine short checked7.valid (K := 1.26) (N := 484) (M := 35.23) ?_
    verify_curve
  · refine short checked7.valid (K := 1.34) (N := 484) (M := 43.79) ?_
    verify_curve
  · refine short checked7.valid (K := 1.67) (N := 484) (M := 81.49) ?_
    verify_curve
  · refine long checked7.valid (K := 1.79) (N := 522) (M := 196.32) ?_
    verify_curve
  · refine long checked7.valid (K := 1.79) (N := 740) (M := 334.7) ?_
    verify_curve
  · refine long checked7.valid (K := 1.79) (N := 1143) (M := 266.77) ?_
    verify_curve

theorem samples8 : Samples line8 := by
  constructor
  · refine short checked8.valid (K := 1.35) (N := 625) (M := 35.22) ?_
    verify_curve
  · refine short checked8.valid (K := 1.45) (N := 625) (M := 44.07) ?_
    verify_curve
  · refine long checked8.valid (K := 1.95) (N := 625) (M := 87.01) ?_
    verify_curve
  · refine long checked8.valid (K := 1.95) (N := 625) (M := 215.95) ?_
    verify_curve
  · refine long checked8.valid (K := 1.95) (N := 670) (M := 247.91) ?_
    verify_curve
  · refine long checked8.valid (K := 1.95) (N := 928) (M := 201.2) ?_
    verify_curve

theorem samples9 : Samples line9 := by
  constructor
  · refine short checked9.valid (K := 1.36) (N := 718) (M := 35.11) ?_
    verify_curve
  · refine short checked9.valid (K := 1.48) (N := 718) (M := 43.62) ?_
    verify_curve
  · refine short checked9.valid (K := 2.07) (N := 718) (M := 81.26) ?_
    verify_curve
  · refine long checked9.valid (K := 2.78) (N := 718) (M := 234.06) ?_
    verify_curve
  · refine long checked9.valid (K := 2.78) (N := 778) (M := 327.25) ?_
    verify_curve
  · refine long checked9.valid (K := 2.78) (N := 1006) (M := 255.1) ?_
    verify_curve

theorem samples10 : Samples line10 := by
  constructor
  · refine short checked10.valid (K := 1.3) (N := 843) (M := 35.01) ?_
    verify_curve
  · refine short checked10.valid (K := 1.39) (N := 843) (M := 43.3) ?_
    verify_curve
  · refine short checked10.valid (K := 1.81) (N := 843) (M := 77.33) ?_
    verify_curve
  · refine long checked10.valid (K := 2.89) (N := 843) (M := 214.3) ?_
    verify_curve
  · refine long checked10.valid (K := 2.89) (N := 1002) (M := 440.17) ?_
    verify_curve
  · refine long checked10.valid (K := 2.89) (N := 1423) (M := 531.02) ?_
    verify_curve

end OrdinaryLieb.Tilt
