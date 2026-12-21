import ATG.Core.Layout
import ATG.Core.Price
import ATG.Geometry.Curvature
import ATG.Arithmetic.Height
import ATG.Calculus.Canonical
import ATG.Geometry.Hyperbolic
import ATG.Arithmetic.FunctionField
import ATG.Calculus.LieOctonion
import ATG.Spectral.Moduli
import ATG.Geometry.Hadwiger
import ATG.Geometry.SpectralMetrics
import ATG.Spectral.InformationGeometry
import ATG.Arithmetic.GITCapacity
import ATG.Calculus.Associator
import ATG.Dynamics.Transfer
import ATG.Dynamics.MixedLittlewood
import ATG.Arithmetic.HarmonicGamma

/-! Kernel dependency reports for every public theorem and the principal constructions. -/

-- Layout
#print axioms ATG.mem_grid
#print axioms ATG.grid_nodup
#print axioms ATG.live_tmul
#print axioms ATG.Layout.ext
#print axioms ATG.Layout.prod
#print axioms ATG.Layout.map
#print axioms ATG.Layout.Supported.map
#print axioms ATG.Layout.map_id
#print axioms ATG.Layout.map_comp
#print axioms ATG.Layout.map_prod
#print axioms ATG.Layout.shared
#print axioms ATG.Layout.shared_prod
#print axioms ATG.Layout.shared_map
#print axioms ATG.Layout.Pure.map
#print axioms ATG.Layout.Pure.comap
#print axioms ATG.Layout.Pure.tmul
#print axioms ATG.Layout.pure_id
#print axioms ATG.IsBlock.subset
#print axioms ATG.IsBlock.map
#print axioms ATG.total_cons
#print axioms ATG.total_zero
#print axioms ATG.total_single
#print axioms ATG.label_tmul
#print axioms ATG.label_blocks
#print axioms ATG.contract_id
#print axioms ATG.Res.refl
#print axioms ATG.total_add
#print axioms ATG.total_scale
#print axioms ATG.total_grid
#print axioms ATG.parallel
#print axioms ATG.contract_parallel
#print axioms ATG.Res.parallel_step
#print axioms ATG.Res.tensor
#print axioms ATG.contract_comp
#print axioms ATG.Res.trans

-- Price
#print axioms ATG.triv
#print axioms ATG.soft
#print axioms ATG.FlexPrice.pull
#print axioms ATG.FlexPrice.pull_val
#print axioms ATG.FlexPrice.pull_comp
#print axioms ATG.FlexPrice.pull_id
#print axioms ATG.FlexPrice.val_unit
#print axioms ATG.FlexPrice.invariant
#print axioms ATG.FlexPrice.nonneg
#print axioms ATG.ColdPrice.scalar
#print axioms ATG.Price.pull
#print axioms ATG.Price.pull_comp
#print axioms ATG.Price.direct_zero
#print axioms ATG.live_block
#print axioms ATG.tropical_spec
#print axioms ATG.tropical_fold
#print axioms ATG.Tropical
#print axioms ATG.tropical_direct
#print axioms ATG.live_reveal
#print axioms ATG.tropical_reveal
#print axioms ATG.reveal_bounds
#print axioms ATG.Cost.trans
#print axioms ATG.Cost.antisymm
#print axioms ATG.triv_bound
#print axioms ATG.FlexPrice.mono_res
#print axioms ATG.erase_reveal
#print axioms ATG.FlexPrice.reveal_mono
#print axioms ATG.Price.shared_zero
#print axioms ATG.Price.zero_width
#print axioms ATG.Price.reveal_zero
#print axioms ATG.Price.pull_val
#print axioms ATG.Price.pull_id

-- Curvature
#print axioms ATG.Geometry.tripod_gap
#print axioms ATG.Geometry.tripod_strict
#print axioms ATG.Geometry.tripod_obstruction
#print axioms ATG.Geometry.Circle.d
#print axioms ATG.Geometry.Circle.metric
#print axioms ATG.Geometry.Circle.ptolemy_defect
#print axioms ATG.Geometry.Circle.midpoint_defect
#print axioms ATG.Geometry.Circle.arc_defect
#print axioms ATG.Geometry.Cut.splits_mono
#print axioms ATG.Geometry.Cut.cost_mono
#print axioms ATG.Geometry.Cut.no_bridge
#print axioms ATG.Geometry.Cut.cross_iff
#print axioms ATG.Geometry.Cut.balance
#print axioms ATG.Geometry.W_mono
#print axioms ATG.Geometry.W_balance
#print axioms ATG.Geometry.mass_nonneg
#print axioms ATG.Geometry.mass_zero
#print axioms ATG.Geometry.W_intersecting
#print axioms ATG.Geometry.W_submodular
#print axioms ATG.Geometry.W_equality_iff
#print axioms ATG.Geometry.W_equality_general
#print axioms ATG.Geometry.disjoint_counterexample

-- Height
#print axioms ATG.Arithmetic.weighted_add
#print axioms ATG.Arithmetic.weighted_mono
#print axioms ATG.Arithmetic.Global.product_formula
#print axioms ATG.Arithmetic.Global.sum_add
#print axioms ATG.Arithmetic.Place.peak_exists
#print axioms ATG.Arithmetic.Place.peak
#print axioms ATG.Arithmetic.Place.Peak.unique
#print axioms ATG.Arithmetic.Place.local_smul
#print axioms ATG.Arithmetic.Place.local_tmul
#print axioms ATG.Arithmetic.weil_nonneg
#print axioms ATG.Arithmetic.projective
#print axioms ATG.Arithmetic.height_nonneg
#print axioms ATG.Arithmetic.height_tmul
#print axioms ATG.Arithmetic.boundary_tradeoff
#print axioms ATG.Arithmetic.Primitive.content_one
#print axioms ATG.Arithmetic.Primitive.choose
#print axioms ATG.Arithmetic.Primitive.choose_past
#print axioms ATG.Arithmetic.Primitive.sigma_shift
#print axioms ATG.Arithmetic.Primitive.sigma_linear
#print axioms ATG.Arithmetic.Primitive.pascal_term
#print axioms ATG.Arithmetic.Primitive.binomial
#print axioms ATG.Arithmetic.Primitive.squared_norm
#print axioms ATG.Arithmetic.Primitive.growth

-- Canonical
#print axioms ATG.Calculus.square_nonneg
#print axioms ATG.Calculus.Tripod.completion
#print axioms ATG.Calculus.Tripod.Weights.den_pos
#print axioms ATG.Calculus.Tripod.gap
#print axioms ATG.Calculus.Tripod.upper_bound
#print axioms ATG.Calculus.Tripod.contact_iff
#print axioms ATG.Calculus.Tripod.contact_exists
#print axioms ATG.Calculus.Tripod.optimum
#print axioms ATG.Calculus.Tripod.square_case
#print axioms ATG.Calculus.Tripod.dual_threshold
#print axioms ATG.Calculus.Tripod.boundary_optimum
#print axioms ATG.Calculus.Euclidean.slack
#print axioms ATG.Calculus.Euclidean.upper_bound
#print axioms ATG.Calculus.Euclidean.attained
#print axioms ATG.Calculus.Euclidean.square_separation
#print axioms ATG.Calculus.LeviCivita.eps
#print axioms ATG.Calculus.LeviCivita.cyclic
#print axioms ATG.Calculus.LeviCivita.antisymmetric
#print axioms ATG.Calculus.LeviCivita.support
#print axioms ATG.Calculus.LeviCivita.normalized
#print axioms ATG.Calculus.LeviCivita.contraction
#print axioms ATG.Calculus.LeviCivita.flatten
#print axioms ATG.Calculus.LeviCivita.slice_eq
#print axioms ATG.Calculus.LeviCivita.left_inverse
#print axioms ATG.Calculus.LeviCivita.flattening_rank

-- Hyperbolic
#print axioms ATG.Geometry.Hyperbolic.tour_mono
#print axioms ATG.Geometry.Hyperbolic.tour_bound
#print axioms ATG.Geometry.Hyperbolic.three_tours
#print axioms ATG.Geometry.Hyperbolic.excess_range
#print axioms ATG.Geometry.Hyperbolic.admissible_excess
#print axioms ATG.Geometry.Hyperbolic.star_endpoint
#print axioms ATG.Geometry.Hyperbolic.squared_failure
#print axioms ATG.Geometry.Hyperbolic.fifth_site
#print axioms ATG.Geometry.Hyperbolic.five_metric
#print axioms ATG.Geometry.Hyperbolic.no_extension
#print axioms ATG.Geometry.Hyperbolic.Hexagon.chord_identity
#print axioms ATG.Geometry.Hyperbolic.Hexagon.gap_identity
#print axioms ATG.Geometry.Hyperbolic.Hexagon.adjacent
#print axioms ATG.Geometry.Hyperbolic.Hexagon.gram_identity
#print axioms ATG.Geometry.Hyperbolic.Hexagon.rational_certificate
#print axioms ATG.Geometry.Hyperbolic.Hexagon.no_hilbert_core

-- FunctionField
#print axioms ATG.Arithmetic.FunctionField.Poly.degree_add
#print axioms ATG.Arithmetic.FunctionField.Poly.infinity_ultra
#print axioms ATG.Arithmetic.FunctionField.Poly.zero_ultra
#print axioms ATG.Arithmetic.FunctionField.Poly.product
#print axioms ATG.Arithmetic.FunctionField.Poly.infinity_mul
#print axioms ATG.Arithmetic.FunctionField.Poly.ord_le_degree
#print axioms ATG.Arithmetic.FunctionField.Poly.valuations_pow
#print axioms ATG.Arithmetic.FunctionField.Poly.product_formula
#print axioms ATG.Arithmetic.FunctionField.Poly.two_error_threshold
#print axioms ATG.Arithmetic.FunctionField.Jet.conservation
#print axioms ATG.Arithmetic.FunctionField.Jet.peak_spec
#print axioms ATG.Arithmetic.FunctionField.Jet.envelope

-- LieOctonion
#print axioms ATG.Calculus.Restriction.linear
#print axioms ATG.Calculus.Restriction.integral_restriction
#print axioms ATG.Calculus.Octonion.hurwitz
#print axioms ATG.Calculus.Octonion.left_alternative
#print axioms ATG.Calculus.Octonion.right_alternative
#print axioms ATG.Calculus.Octonion.non_associative
#print axioms ATG.Calculus.Octonion.antisymmetric
#print axioms ATG.Calculus.Octonion.orthogonal
#print axioms ATG.Calculus.Sl₂.bracket_matrix
#print axioms ATG.Calculus.Sl₂.trace_pairing
#print axioms ATG.Calculus.Sl₂.trace_bracket
#print axioms ATG.Calculus.Sl₂.pairing_inverse
#print axioms ATG.Calculus.Sl₂.pairing_not_onto_int
#print axioms ATG.Calculus.Sl₂.full_rank
#print axioms ATG.Calculus.Sl₂.image_char_two
#print axioms ATG.Calculus.Sl₂.central_char_two

-- Moduli
#print axioms ATG.Spectral.four_point_negative_type
#print axioms ATG.Spectral.binary_fiber_ratio
#print axioms ATG.Spectral.midpoint_defect
#print axioms ATG.Spectral.strict_midpoint
#print axioms ATG.Spectral.soft_nonconvex

-- Hadwiger
#print axioms ATG.Geometry.Hadwiger.behrend_zero
#print axioms ATG.Geometry.Hadwiger.finite_zero
#print axioms ATG.Geometry.Hadwiger.higher_degree
#print axioms ATG.Geometry.Hadwiger.no_linear_bound
#print axioms ATG.Geometry.Hadwiger.Planar.violates_submodularity
#print axioms ATG.Geometry.Hadwiger.Planar.violates_supermodularity

-- SpectralMetrics
#print axioms ATG.Geometry.SpectralMetrics.strict_triangle
#print axioms ATG.Geometry.SpectralMetrics.pairing
#print axioms ATG.Geometry.SpectralMetrics.four_sums
#print axioms ATG.Geometry.SpectralMetrics.four_products
#print axioms ATG.Geometry.SpectralMetrics.ptolemy
#print axioms ATG.Geometry.SpectralMetrics.product_obstruction
#print axioms ATG.Geometry.SpectralMetrics.Stars.realization
#print axioms ATG.Geometry.SpectralMetrics.Stars.metric
#print axioms ATG.Geometry.SpectralMetrics.Stars.negative_type_failure

-- InformationGeometry
#print axioms ATG.Spectral.InformationGeometry.copies47
#print axioms ATG.Spectral.InformationGeometry.no_gluing
#print axioms ATG.Spectral.InformationGeometry.ceilings_exact
#print axioms ATG.Spectral.InformationGeometry.quadrilateral
#print axioms ATG.Spectral.InformationGeometry.cycle_impossible
#print axioms ATG.Spectral.InformationGeometry.wire_threshold
#print axioms ATG.Spectral.InformationGeometry.perturbation
#print axioms ATG.Spectral.InformationGeometry.wire_counterexample
#print axioms ATG.Spectral.InformationGeometry.tangent_constant
#print axioms ATG.Spectral.InformationGeometry.tangent_linear
#print axioms ATG.Spectral.InformationGeometry.tangent_mono

-- GITCapacity
#print axioms ATG.Arithmetic.GITCapacity.inverse₂
#print axioms ATG.Arithmetic.GITCapacity.inverse₃
#print axioms ATG.Arithmetic.GITCapacity.content₂
#print axioms ATG.Arithmetic.GITCapacity.content₃
#print axioms ATG.Arithmetic.GITCapacity.tensor₂
#print axioms ATG.Arithmetic.GITCapacity.tensor₃
#print axioms ATG.Arithmetic.GITCapacity.Alternating.balanced
#print axioms ATG.Arithmetic.GITCapacity.Alternating.frobenius
#print axioms ATG.Arithmetic.GITCapacity.Alternating.singular
#print axioms ATG.Arithmetic.GITCapacity.Alternating.blowup_injective
#print axioms ATG.Arithmetic.GITCapacity.Alternating.full_blowup
#print axioms ATG.Arithmetic.GITCapacity.shrunk_plane

-- Associator
#print axioms ATG.Calculus.Octonion.trilinear
#print axioms ATG.Calculus.Octonion.quadrilinear
#print axioms ATG.Calculus.Octonion.assoc_swaps
#print axioms ATG.Calculus.Octonion.four_swaps
#print axioms ATG.Calculus.Octonion.real_zero
#print axioms ATG.Calculus.Octonion.nonzero
#print axioms ATG.Calculus.Octonion.seven_terms
#print axioms ATG.Calculus.Octonion.seven_diagonal
#print axioms ATG.Calculus.Octonion.Fano.compact_table
#print axioms ATG.Calculus.Octonion.Fano.cyclic
#print axioms ATG.Calculus.Octonion.Fano.row_mass
#print axioms ATG.Calculus.Octonion.Fano.marginal
#print axioms ATG.Calculus.Octonion.Fano.all_legs
#print axioms ATG.Calculus.Octonion.Fano.uniform
#print axioms ATG.Calculus.Octonion.Fano.frobenius

-- Transfer
#print axioms ATG.Dynamics.Transfer.compose
#print axioms ATG.Dynamics.Transfer.periodic
#print axioms ATG.Dynamics.Transfer.return_divides
#print axioms ATG.Dynamics.Transfer.binary_ternary
#print axioms ATG.Dynamics.Transfer.ooe
#print axioms ATG.Dynamics.Transfer.ooe_coefficients
#print axioms ATG.Dynamics.Transfer.carry
#print axioms ATG.Dynamics.Transfer.digit_increment
#print axioms ATG.Dynamics.Transfer.Plane.segment
#print axioms ATG.Dynamics.Transfer.Plane.variance
#print axioms ATG.Dynamics.Transfer.Plane.midpoint
#print axioms ATG.Dynamics.Transfer.Plane.contraction

-- MixedLittlewood
#print axioms ATG.Dynamics.MixedLittlewood.binary_cycle
#print axioms ATG.Dynamics.MixedLittlewood.ternary_cycle
#print axioms ATG.Dynamics.MixedLittlewood.binary_bound
#print axioms ATG.Dynamics.MixedLittlewood.ternary_bound
#print axioms ATG.Dynamics.MixedLittlewood.scores_attained
#print axioms ATG.Dynamics.MixedLittlewood.square
#print axioms ATG.Dynamics.MixedLittlewood.lift
#print axioms ATG.Dynamics.MixedLittlewood.first_column
#print axioms ATG.Dynamics.MixedLittlewood.fibonacci_valuation
#print axioms ATG.Dynamics.MixedLittlewood.reflection_antipodal
#print axioms ATG.Dynamics.MixedLittlewood.reflection_divisibility
#print axioms ATG.Dynamics.MixedLittlewood.binary_survival
#print axioms ATG.Dynamics.MixedLittlewood.binary_first_loss
#print axioms ATG.Dynamics.MixedLittlewood.binary_plateau
#print axioms ATG.Dynamics.MixedLittlewood.binary_drop
#print axioms ATG.Dynamics.MixedLittlewood.binary_phase_unit
#print axioms ATG.Dynamics.MixedLittlewood.binary_universal_bound
#print axioms ATG.Dynamics.MixedLittlewood.binary_zero
#print axioms ATG.Dynamics.MixedLittlewood.binary_running_minimum
#print axioms ATG.Dynamics.MixedLittlewood.ternary_survival
#print axioms ATG.Dynamics.MixedLittlewood.ternary_first_loss
#print axioms ATG.Dynamics.MixedLittlewood.ternary_running_minimum
#print axioms ATG.Dynamics.MixedLittlewood.three_adic_lift
#print axioms ATG.Dynamics.MixedLittlewood.lifted_grid_order
#print axioms ATG.Dynamics.MixedLittlewood.lifted_grid_fiber
#print axioms ATG.Dynamics.MixedLittlewood.lifted_grid_hit

-- HarmonicGamma
#print axioms ATG.Arithmetic.HarmonicGamma.sumRange_succ
#print axioms ATG.Arithmetic.HarmonicGamma.binom_pascal
#print axioms ATG.Arithmetic.HarmonicGamma.binom_eq_zero
#print axioms ATG.Arithmetic.HarmonicGamma.binom_self
#print axioms ATG.Arithmetic.HarmonicGamma.binom_symm
#print axioms ATG.Arithmetic.HarmonicGamma.binom_absorb_succ
#print axioms ATG.Arithmetic.HarmonicGamma.binom_absorb
#print axioms ATG.Arithmetic.HarmonicGamma.weight_absorb_succ
#print axioms ATG.Arithmetic.HarmonicGamma.weight_absorb
#print axioms ATG.Arithmetic.HarmonicGamma.q_zero
#print axioms ATG.Arithmetic.HarmonicGamma.q_one
#print axioms ATG.Arithmetic.HarmonicGamma.q_two
#print axioms ATG.Arithmetic.HarmonicGamma.q_three
#print axioms ATG.Arithmetic.HarmonicGamma.q_four
#print axioms ATG.Arithmetic.HarmonicGamma.weight_moment
#print axioms ATG.Arithmetic.HarmonicGamma.q_step
#print axioms ATG.Arithmetic.HarmonicGamma.q_mod_self
#print axioms ATG.Arithmetic.HarmonicGamma.q_coprime_succ
#print axioms ATG.Arithmetic.HarmonicGamma.q_period
#print axioms ATG.Arithmetic.HarmonicGamma.q_mod
#print axioms ATG.Arithmetic.HarmonicGamma.q_mod_prime
#print axioms ATG.Arithmetic.HarmonicGamma.q_mod_three_ne_zero
#print axioms ATG.Arithmetic.HarmonicGamma.q_mod_five_ne_zero
#print axioms ATG.Arithmetic.HarmonicGamma.f_succ_right
#print axioms ATG.Arithmetic.HarmonicGamma.f_succ_left
#print axioms ATG.Arithmetic.HarmonicGamma.G_step
#print axioms ATG.Arithmetic.HarmonicGamma.G_step_int
#print axioms ATG.Arithmetic.HarmonicGamma.binom_half_central
#print axioms ATG.Arithmetic.HarmonicGamma.G_endpoint
#print axioms ATG.Arithmetic.HarmonicGamma.f_endpoint
#print axioms ATG.Arithmetic.HarmonicGamma.B_step
#print axioms ATG.Arithmetic.HarmonicGamma.B_zero
#print axioms ATG.Arithmetic.HarmonicGamma.B_one
#print axioms ATG.Arithmetic.HarmonicGamma.B_two
#print axioms ATG.Arithmetic.HarmonicGamma.prefixSum_succ
#print axioms ATG.Arithmetic.HarmonicGamma.prefix_abel
#print axioms ATG.Arithmetic.HarmonicGamma.prefix_exists_pos
#print axioms ATG.Arithmetic.HarmonicGamma.prefix_dot_pos
#print axioms ATG.Arithmetic.HarmonicGamma.counterexample_equal_weights
#print axioms ATG.Arithmetic.HarmonicGamma.counterexample_zero_vector
#print axioms ATG.Arithmetic.HarmonicGamma.counterexample_increasing_weights
