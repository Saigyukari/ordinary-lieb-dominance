module
public import OrdinaryLieb.SampleRanges

/-! Six common sampling ranges. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Tilt
open Envelope Envelope.Profile

structure Samples (p : Profile) : Prop where
  one : fixed p 33 1.18
  few : fixed p 40 2.03
  mid : fixed p 64.5 9.55
  first : scaled p 216 26 62 0.11 0.73
  next : scaled p 172 63 149 0.125 0.695
  last : scaled p 138 150 0 0.125 0.595

end OrdinaryLieb.Tilt
