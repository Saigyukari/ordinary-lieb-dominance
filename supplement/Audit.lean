import LiebFurther

#check OrdinaryLieb.specht_equality_iff
#check OrdinaryLieb.lieb_equality_iff
#print axioms OrdinaryLieb.lieb_equality_iff
#print axioms OrdinaryLieb.specht_equality_iff
#print axioms OrdinaryLieb.specht_strict
#print axioms OrdinaryLieb.Slots.slice_support
#print axioms OrdinaryLieb.Exchange.next_height

#print axioms OrdinaryLieb.Young.prepare_after_readout
#print axioms OrdinaryLieb.Young.purity_loss
#print axioms OrdinaryLieb.Young.chiSquare_contraction
#print axioms OrdinaryLieb.Young.pointwise_permanent
#print axioms OrdinaryLieb.Noise.spectral_lower
#print axioms OrdinaryLieb.Noise.bridge_compose
#print axioms OrdinaryLieb.Noise.relative_harmonic
#print axioms OrdinaryLieb.Noise.cost_add
#print axioms OrdinaryLieb.Noise.cost_cap

#print axioms ScaleFlow.randomized_growth
#print axioms ScaleFlow.randomized_shrink
#print axioms ScaleFlow.Observation.conditional_test
#print axioms ScaleFlow.Observation.composition_iff
#print axioms ScaleFlow.Observation.bernoulli_defect
#print axioms ScaleFlow.Observation.bernoulli_mixed
#print axioms ScaleFlow.Plane.mixed_exact
#print axioms ScaleFlow.Plane.defect_exact
#print axioms ScaleFlow.Plane.axis_disagrees
#print axioms ScaleFlow.Plane.axis_composes

open Lean in
run_cmd do
  let env ← getEnv
  let standard : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut files : Nat := 0
  let mut checked : Nat := 0
  let header := env.header
  for idx in [:header.modules.size] do
    if (`LiebFurther).isPrefixOf header.modules[idx]!.module then
      files := files + 1
      for info in header.moduleData[idx]!.constants do
        if let .axiomInfo ax := info then
          throwError "The project declares an axiom {ax.name}"
        if let .thmInfo thm := info then
          for ax in ← collectAxioms thm.name do
            unless standard.contains ax do
              throwError "Unexpected axiom {ax} in {thm.name}"
          checked := checked + 1
  if checked == 0 then throwError "No project theorems to audit"
  logInfo m!"Checked {files} project modules including the entry module."
  logInfo m!"Axiom audit passed for {checked} project theorems."
