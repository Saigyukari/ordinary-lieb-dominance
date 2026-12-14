import OrdinaryLieb
import Lean.Util.CollectAxioms

open scoped ComplexOrder

-- Check the intended assertion without local definitions or notation for characters or permanents.
example {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Equiv.Perm ι) V) [ρ.IsIrreducible]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (∑ σ : Equiv.Perm ι, ρ.character σ * ∏ i, A i (σ i)) / ρ.character 1 ≤
      ∑ σ : Equiv.Perm ι, ∏ i, A i (σ i) :=
  OrdinaryLieb.lieb_irreducible ρ hA

#check OrdinaryLieb.lieb_irreducible
#check OrdinaryLieb.lieb
#check OrdinaryLieb.lieb_character
#print OrdinaryLieb.OrdinaryDominance
#print OrdinaryLieb.Dominates
#print OrdinaryLieb.immanant
#print axioms OrdinaryLieb.char_correlation
#print axioms OrdinaryLieb.immanant_mono
#print axioms OrdinaryLieb.immanant_nonneg
#print axioms OrdinaryLieb.immanant_retention
#print axioms OrdinaryLieb.sector_psd
#print axioms OrdinaryLieb.purity_sqrt
#print axioms OrdinaryLieb.ordinary_le_three
#print axioms OrdinaryLieb.Energy.D_square
#print axioms OrdinaryLieb.Energy.dominance_of_scaling
#print axioms OrdinaryLieb.Growth.adjoint
#print axioms OrdinaryLieb.Growth.singular_value
#print axioms OrdinaryLieb.Growth.growth_identity
#print axioms OrdinaryLieb.Growth.deletion_identity
#print axioms OrdinaryLieb.Growth.indicator_eval
#print axioms OrdinaryLieb.Growth.eval_Q_gram
#print axioms OrdinaryLieb.Growth.Q_diagonal
#print axioms OrdinaryLieb.Growth.Q_nonneg
#print axioms OrdinaryLieb.Growth.return_hom_formula
#print axioms OrdinaryLieb.prod_diag_le_permanent
#print axioms OrdinaryLieb.dominance_linear_deficit
#print axioms OrdinaryLieb.decompose_char
#print axioms OrdinaryLieb.all_iff_singular
#print axioms OrdinaryLieb.column_pair
#print axioms OrdinaryLieb.dominance_by_elimination
#print axioms OrdinaryLieb.det_le_permanent
#print axioms OrdinaryLieb.Growth.kernel_nonneg
#print axioms OrdinaryLieb.Growth.kernel_total
#print axioms OrdinaryLieb.Growth.kernel_return
#print axioms OrdinaryLieb.Growth.kernel_mul
#print axioms OrdinaryLieb.Growth.kernel_immanant
#print axioms OrdinaryLieb.Young.target_iff
#print axioms OrdinaryLieb.Young.hook_degree
#print axioms OrdinaryLieb.Young.swap_ratio
#print axioms OrdinaryLieb.Young.transposed_ratio
#print axioms OrdinaryLieb.Young.restriction
#print axioms OrdinaryLieb.Young.paths_comp
#print axioms OrdinaryLieb.Young.degree_growth
#print axioms OrdinaryLieb.Young.returns_binomial
#print axioms OrdinaryLieb.Young.isometry
#print axioms OrdinaryLieb.Young.eval_down
#print axioms OrdinaryLieb.Young.eval_up
#print axioms OrdinaryLieb.Young.q_dilution
#print axioms OrdinaryLieb.Young.q_return_paths
#print axioms OrdinaryLieb.Young.q_grow
#print axioms OrdinaryLieb.Young.q_shrink
#print axioms OrdinaryLieb.Exchange.reg_cs
#print axioms OrdinaryLieb.Exchange.compress
#print axioms OrdinaryLieb.Exchange.J_diff
#print axioms OrdinaryLieb.Exchange.E_J
#print axioms OrdinaryLieb.Exchange.scalar_field
#print axioms OrdinaryLieb.Exchange.adjacent
#print axioms OrdinaryLieb.Exchange.K_second_unit
#print axioms OrdinaryLieb.Exchange.axial_balance
#print axioms OrdinaryLieb.Exchange.interpolate
#print axioms OrdinaryLieb.Exchange.parseval
#print axioms OrdinaryLieb.Exchange.mean_c_sq
#print axioms OrdinaryLieb.Exchange.transport
#print axioms OrdinaryLieb.Exchange.master
#print axioms OrdinaryLieb.Exchange.second_Wy
#print axioms OrdinaryLieb.Exchange.loss_identity
#print axioms OrdinaryLieb.Exchange.fermi
#print axioms OrdinaryLieb.Exchange.change_law
#print axioms OrdinaryLieb.Exchange.first_ratio
#print axioms OrdinaryLieb.Exchange.second_ratio
#print axioms OrdinaryLieb.Exchange.harmonic
#print axioms OrdinaryLieb.Exchange.feedback
#print axioms OrdinaryLieb.Exchange.pullback
#print axioms OrdinaryLieb.Exchange.d_increasing
#print axioms OrdinaryLieb.Exchange.tr_rate_bound
#print axioms OrdinaryLieb.Exchange.rate_bound
#print axioms OrdinaryLieb.Exchange.loss_lower
#print axioms OrdinaryLieb.Exchange.loss_nonneg
#print axioms OrdinaryLieb.Exchange.ratio_feedback
#print axioms OrdinaryLieb.Rows.skew
#print axioms OrdinaryLieb.Young.Window.unseen
#print axioms OrdinaryLieb.Exchange.substate_quadratic
#print axioms OrdinaryLieb.Exchange.Fy_bound
#print axioms OrdinaryLieb.Exchange.variance_le
#print axioms OrdinaryLieb.Exchange.B_bounds
#print axioms OrdinaryLieb.Chains.volume_modular
#print axioms OrdinaryLieb.Chains.flux_mono
#print axioms OrdinaryLieb.Exchange.W_rectangle
#print axioms OrdinaryLieb.Chains.exterior_mean
#print axioms OrdinaryLieb.Chains.exterior_total
#print axioms OrdinaryLieb.Exchange.H_ceiling
#print axioms OrdinaryLieb.Exchange.exterior_feedback
#print axioms OrdinaryLieb.Exchange.x_zero
#print axioms OrdinaryLieb.Exchange.x_one
#print axioms OrdinaryLieb.Young.Window.upper_content
#print axioms OrdinaryLieb.Envelope.Profile.point_cost
#print axioms OrdinaryLieb.Envelope.Profile.early_recursion
#print axioms OrdinaryLieb.Envelope.Profile.early_bound
#print axioms OrdinaryLieb.Envelope.Profile.late_bound
#print axioms OrdinaryLieb.Envelope.SequenceBounds.total
#print axioms OrdinaryLieb.Envelope.Profile.comparison
#print axioms OrdinaryLieb.Bounds.bernstein.nonneg
#print axioms OrdinaryLieb.Envelope.Listed.checked
#print axioms OrdinaryLieb.Envelope.region_comparison
#print axioms OrdinaryLieb.Tilt.return_eq
#print axioms OrdinaryLieb.Tilt.Law.F_deriv
#print axioms OrdinaryLieb.Tilt.Instance.var_bound
#print axioms OrdinaryLieb.Tilt.Instance.mean_bound
#print axioms OrdinaryLieb.Tilt.Curve.Good.barrier
#print axioms OrdinaryLieb.Tilt.Piece.increment
#print axioms OrdinaryLieb.LogBound.log_up
#print axioms OrdinaryLieb.LogBound.low_log
#print axioms OrdinaryLieb.Tilt.Reference.bound
#print axioms OrdinaryLieb.Tilt.six
#print axioms OrdinaryLieb.Tilt.half_cost
#print axioms OrdinaryLieb.Tilt.fixed_returns
#print axioms OrdinaryLieb.Tilt.scaled_return
#print axioms OrdinaryLieb.Energy.falling_log
#print axioms OrdinaryLieb.Energy.adjust_line
#print axioms OrdinaryLieb.Energy.match_fraction
#print axioms OrdinaryLieb.Energy.series_upper
#print axioms OrdinaryLieb.Energy.color_bound
#print axioms OrdinaryLieb.Energy.plain_bound
#print axioms OrdinaryLieb.Energy.stirling_up
#print axioms OrdinaryLieb.Energy.fixed_mid
#print axioms OrdinaryLieb.Energy.scaled_three
#print axioms OrdinaryLieb.Energy.few
#print axioms OrdinaryLieb.Energy.Line.Listed.analytic
#print axioms OrdinaryLieb.Energy.Line.Colored.coefficients
#print axioms OrdinaryLieb.Energy.polynomial
#print axioms OrdinaryLieb.Colors.reflect
#print axioms OrdinaryLieb.Colors.lr_sum
#print axioms OrdinaryLieb.Colors.LR_restrict
#print axioms OrdinaryLieb.Colors.restrict_squares
#print axioms OrdinaryLieb.Colors.counted
#print axioms OrdinaryLieb.Colors.multiplicities_le
#print axioms OrdinaryLieb.Colors.price_upper
#print axioms OrdinaryLieb.Colors.center
#print axioms OrdinaryLieb.Colors.square_estimate
#print axioms OrdinaryLieb.Colors.cost_ext
#print axioms OrdinaryLieb.Energy.Line.Listed.surplus_le
#print axioms OrdinaryLieb.Energy.Line.Applies.return_bound
#print axioms OrdinaryLieb.Energy.energy_bound
#print axioms OrdinaryLieb.Walk.step_bound
#print axioms OrdinaryLieb.Walk.overlap
#print axioms OrdinaryLieb.Walk.weights
#print axioms OrdinaryLieb.Walk.rooted_bound
#print axioms OrdinaryLieb.Walk.Forest.finish
#print axioms OrdinaryLieb.Walk.Forest.average
#print axioms OrdinaryLieb.Walk.orbit_identity
#print axioms OrdinaryLieb.Draw.uniform
#print axioms OrdinaryLieb.Draw.compress
#print axioms OrdinaryLieb.Walk.edge_bound
#print axioms OrdinaryLieb.Walk.matching
#print axioms OrdinaryLieb.Energy.matching_gram
#print axioms OrdinaryLieb.Energy.diagram_coefficients
#print axioms OrdinaryLieb.Energy.diagram_upper
#print axioms OrdinaryLieb.Radial.euler_bounds
#print axioms OrdinaryLieb.Radial.A_ein
#print axioms OrdinaryLieb.Radial.anchor
#print axioms OrdinaryLieb.Radial.L_step
#print axioms OrdinaryLieb.Radial.kernel_order
#print axioms OrdinaryLieb.Radial.gain_mono
#print axioms OrdinaryLieb.Radial.reward_le
#print axioms OrdinaryLieb.Radial.A_minor
#print axioms OrdinaryLieb.Radial.A_major
#print axioms OrdinaryLieb.Radial.Moments.lower
#print axioms OrdinaryLieb.Radial.lowerD_le
#print axioms OrdinaryLieb.Radial.lowerR_le
#print axioms OrdinaryLieb.Radial.inside_gap
#print axioms OrdinaryLieb.Radial.inside_price
#print axioms OrdinaryLieb.Radial.outside_gap
#print axioms OrdinaryLieb.Radial.outside_price
#print axioms OrdinaryLieb.Radial.Scaled.adjusted_price
#print axioms OrdinaryLieb.Radial.Scaled.pair
#print axioms OrdinaryLieb.Gauss.mix_law
#print axioms OrdinaryLieb.Gauss.phase_integral
#print axioms OrdinaryLieb.Gauss.thinned_log
#print axioms OrdinaryLieb.Gauss.defect_test
#print axioms OrdinaryLieb.Gauss.site_bound
#print axioms OrdinaryLieb.Gauss.translate_prod
#print axioms OrdinaryLieb.Gauss.one_trial
#print axioms OrdinaryLieb.Gauss.avg_one
#print axioms OrdinaryLieb.Gauss.log_trial
#print axioms OrdinaryLieb.Gauss.avg_pad
#print axioms OrdinaryLieb.Fock.form_X
#print axioms OrdinaryLieb.Fock.pool_bound
#print axioms OrdinaryLieb.Gauss.projection
#print axioms OrdinaryLieb.Gauss.reciprocal_le
#print axioms OrdinaryLieb.Gauss.reciprocal_block
#print axioms OrdinaryLieb.Fock.wave_bound
#print axioms OrdinaryLieb.Fock.two_modes
#print axioms OrdinaryLieb.Gauss.two_removal
#print axioms OrdinaryLieb.Gauss.row_law
#print axioms OrdinaryLieb.Gauss.curve_deriv
#print axioms OrdinaryLieb.Gauss.late_price
#print axioms OrdinaryLieb.Gauss.early_price
#print axioms OrdinaryLieb.Gauss.gaussian_lower
#print axioms OrdinaryLieb.Cap.dual_max
#print axioms OrdinaryLieb.Cap.spectral_cap
#print axioms OrdinaryLieb.Cap.Optimum.balance
#print axioms OrdinaryLieb.Cap.Optimum.small_energy
#print axioms OrdinaryLieb.Cap.log_det
#print axioms OrdinaryLieb.Cap.covariance_bound
#print axioms OrdinaryLieb.Cap.Optimum.large_energy
#print axioms OrdinaryLieb.Cap.Optimum.gaussian
#print axioms OrdinaryLieb.scaling_exists
#print axioms OrdinaryLieb.window_dominance
#print axioms OrdinaryLieb.window_bound
#print axioms OrdinaryLieb.Exchange.trace_line
#print axioms OrdinaryLieb.Exchange.Line.sandwich
#print axioms OrdinaryLieb.Exchange.pieri
#print axioms OrdinaryLieb.Exchange.strip_line
#print axioms OrdinaryLieb.Exchange.Line.compose
#print axioms OrdinaryLieb.Exchange.jm_cut
#print axioms OrdinaryLieb.Exchange.jm_difference
#print axioms OrdinaryLieb.Exchange.first_polynomial
#print axioms OrdinaryLieb.Exchange.first_residue
#print axioms OrdinaryLieb.Exchange.Elim.update
#print axioms OrdinaryLieb.Exchange.Elim.recursion
#print axioms OrdinaryLieb.Exchange.Duo.resolved_balance
#print axioms OrdinaryLieb.Exchange.matched_swap
#print axioms OrdinaryLieb.Exchange.central_test
#print axioms OrdinaryLieb.Exchange.matched_nonneg
#print axioms OrdinaryLieb.Exchange.last_row_test
#print axioms OrdinaryLieb.Exchange.Elim.signed
#print axioms OrdinaryLieb.Exchange.flow_pos
#print axioms OrdinaryLieb.Exchange.last_comparison
#print axioms OrdinaryLieb.Exchange.Least.square
#print axioms OrdinaryLieb.Exchange.reg_drop
#print axioms OrdinaryLieb.Exchange.line_weight
#print axioms OrdinaryLieb.Exchange.strip_average
#print axioms OrdinaryLieb.Exchange.Least.obstructs
#print axioms OrdinaryLieb.Exchange.rectangle_mirror
#print axioms OrdinaryLieb.Exchange.mirror_projection
#print axioms OrdinaryLieb.Exchange.mirror_exists
#print axioms OrdinaryLieb.Slots.close_block
#print axioms OrdinaryLieb.Slots.trace_sign
#print axioms OrdinaryLieb.Slots.act_tall
#print axioms OrdinaryLieb.Slots.frame_sum
#print axioms OrdinaryLieb.Slots.hole_type
#print axioms OrdinaryLieb.Slots.hole_energy
#print axioms OrdinaryLieb.Slots.number_rect
#print axioms OrdinaryLieb.Slots.kernel_ip
#print axioms OrdinaryLieb.Slots.pure_transfer
#print axioms OrdinaryLieb.Slots.boson_transfer
#print axioms OrdinaryLieb.Slots.kernel_newton
#print axioms OrdinaryLieb.Slots.raw_B
#print axioms OrdinaryLieb.Slots.B_average
#print axioms OrdinaryLieb.Slots.slice_rank
#print axioms OrdinaryLieb.Slots.schmidt_exists
#print axioms OrdinaryLieb.Slots.portion_energy
#print axioms OrdinaryLieb.Slots.norm_sum
#print axioms OrdinaryLieb.Slots.collective
#print axioms OrdinaryLieb.Slots.full_probe
#print axioms OrdinaryLieb.Slots.alt_sum
#print axioms OrdinaryLieb.Slots.alt_resolve
#print axioms OrdinaryLieb.Slots.hit_repeated
#print axioms OrdinaryLieb.Slots.B_resolution
#print axioms OrdinaryLieb.Slots.colors_sum
#print axioms OrdinaryLieb.Slots.contraction
#print axioms OrdinaryLieb.Slots.mixed_spectrum
#print axioms OrdinaryLieb.Spectral.mixed_poly
#print axioms OrdinaryLieb.Spectral.norm_shifted
#print axioms OrdinaryLieb.Spectral.profile_bound
#print axioms OrdinaryLieb.Spectral.read_mixed
#print axioms OrdinaryLieb.Spectral.Certificate.apply
#print axioms OrdinaryLieb.Slots.splitGram
#print axioms OrdinaryLieb.Slots.AllTypes.first_row
#print axioms OrdinaryLieb.Spectral.one_row
#print axioms OrdinaryLieb.Spectral.from_outside
#print axioms OrdinaryLieb.Spectral.Bounds.R_le
#print axioms OrdinaryLieb.Spectral.Bounds.V_le
#print axioms OrdinaryLieb.Spectral.wide_certificate
#print axioms OrdinaryLieb.Spectral.Bounds.amplified_le
#print axioms OrdinaryLieb.Spectral.Bounds.cost_le
#print axioms OrdinaryLieb.Spectral.entropy_gap
#print axioms OrdinaryLieb.Spectral.wide_uniform
#print axioms OrdinaryLieb.Spectral.wide_types
#print axioms OrdinaryLieb.Spectral.grow_one
#print axioms OrdinaryLieb.Spectral.grow_tail
#print axioms OrdinaryLieb.Spectral.regular_from
#print axioms OrdinaryLieb.Spectral.Checks.even24
#print axioms OrdinaryLieb.Spectral.Checks.odd24
#print axioms OrdinaryLieb.Spectral.Checks.oddFrom13
#print axioms OrdinaryLieb.Spectral.Bounds.flat_le
#print axioms OrdinaryLieb.Spectral.balanced_width
#print axioms OrdinaryLieb.Spectral.Checks.even12at12
#print axioms OrdinaryLieb.Spectral.Checks.even12at14
#print axioms OrdinaryLieb.Spectral.Bounds.linear_pieces
#print axioms OrdinaryLieb.Spectral.Bounds.retained_line
#print axioms OrdinaryLieb.Spectral.Bounds.residual
#print axioms OrdinaryLieb.Spectral.odd_width
#print axioms OrdinaryLieb.Spectral.Checks.odd12at13
#print axioms OrdinaryLieb.Spectral.Checks.odd17at37
#print axioms OrdinaryLieb.Spectral.outside
#print axioms OrdinaryLieb.ordinaryDominance
#print axioms OrdinaryLieb.specht_dominance
#print axioms OrdinaryLieb.permanental_dominance
#print axioms OrdinaryLieb.lieb
#print axioms OrdinaryLieb.lieb_character

#print axioms OrdinaryLieb.lieb_irreducible

open Lean in
run_cmd do
  let env ← getEnv
  let standard : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut files : Nat := 0
  let mut checked : Nat := 0
  let header := env.header
  for idx in [:header.modules.size] do
    if (`OrdinaryLieb).isPrefixOf header.modules[idx]!.module then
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
