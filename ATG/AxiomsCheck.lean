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
import ATG.Spectral.EdgeSupport
import ATG.Calculus.HigherSubrank
import ATG.Geometry.ToyodaCounterexample
import ATG.Arithmetic.PowerPrice
import ATG.Spectral.ForestRiemannRoch
import ATG.Arithmetic.AdelicTower
import ATG.Calculus.UniversalHarvest
import ATG.Spectral.AdelicSelection
import ATG.Arithmetic.GammaDeterminant
import ATG.Dynamics.OverlapExtinction
import ATG.Arithmetic.GaloisDescent
import ATG.Geometry.SimplicialHolonomy
import ATG.Spectral.SpectralZeta
import ATG.Core.OperadicContraction
import ATG.Arithmetic.BerkovichSkeleton
import ATG.Spectral.QuantumFreeATG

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

-- EdgeSupport (Alman-Li-Pratt arXiv:2604.01386v2 Conjecture 8.14 disproof)
#print axioms ATG.Spectral.EdgeSupport.total_congr
#print axioms ATG.Spectral.EdgeSupport.total_const
#print axioms ATG.Spectral.EdgeSupport.count_zero
#print axioms ATG.Spectral.EdgeSupport.card_true
#print axioms ATG.Spectral.EdgeSupport.card_single
#print axioms ATG.Spectral.EdgeSupport.card_remove
#print axioms ATG.Spectral.EdgeSupport.card_mono
#print axioms ATG.Spectral.EdgeSupport.card_le
#print axioms ATG.Spectral.EdgeSupport.card_union
#print axioms ATG.Spectral.EdgeSupport.tripleLe_refl
#print axioms ATG.Spectral.EdgeSupport.tripleLe_trans
#print axioms ATG.Spectral.EdgeSupport.tripleLe_antisymm
#print axioms ATG.Spectral.EdgeSupport.maxSupp_inj_row_slice
#print axioms ATG.Spectral.EdgeSupport.maxSupp_row_deg_le
#print axioms ATG.Spectral.EdgeSupport.maxSupp_row_deg_le_three
#print axioms ATG.Spectral.EdgeSupport.exists_pair_neighbors_le_five
#print axioms ATG.Spectral.EdgeSupport.no_uniform_coupling
#print axioms ATG.Spectral.EdgeSupport.midpoint_strict
#print axioms ATG.Spectral.EdgeSupport.hall_implies_uniform_coupling_3x8
#print axioms ATG.Spectral.EdgeSupport.zero_add
#print axioms ATG.Spectral.EdgeSupport.zero_mul
#print axioms ATG.Spectral.EdgeSupport.one_mul
#print axioms ATG.Spectral.EdgeSupport.add_mul
#print axioms ATG.Spectral.EdgeSupport.sub_zero_iff
#print axioms ATG.Spectral.EdgeSupport.neg_zero
#print axioms ATG.Spectral.EdgeSupport.mul_cancel_zero
#print axioms ATG.Spectral.EdgeSupport.rank_bound
#print axioms ATG.Spectral.EdgeSupport.L_surjective
#print axioms ATG.Spectral.EdgeSupport.ker_L_iff
#print axioms ATG.Spectral.EdgeSupport.antiId3_full_row_rank
#print axioms ATG.Spectral.EdgeSupport.L_linear
#print axioms ATG.Spectral.EdgeSupport.combine_linear
#print axioms ATG.Spectral.EdgeSupport.map_combine
#print axioms ATG.Spectral.EdgeSupport.basis_spans
#print axioms ATG.Spectral.EdgeSupport.sliceSum_linear
#print axioms ATG.Spectral.EdgeSupport.sliceSum_eq
#print axioms ATG.Spectral.EdgeSupport.rowsIn_card
#print axioms ATG.Spectral.EdgeSupport.proper_expansion
#print axioms ATG.Spectral.EdgeSupport.one_row_independent
#print axioms ATG.Spectral.EdgeSupport.two_rows_independent
#print axioms ATG.Spectral.EdgeSupport.three_rows_span
#print axioms ATG.Spectral.EdgeSupport.expansion_arithmetic
#print axioms ATG.Spectral.EdgeSupport.full_support_hall
#print axioms ATG.Spectral.EdgeSupport.edge_separation
#print axioms ATG.Spectral.EdgeSupport.standard_independent
#print axioms ATG.Spectral.EdgeSupport.displayed_support
#print axioms ATG.Spectral.EdgeSupport.unique_nonmaximal
#print axioms ATG.Spectral.EdgeSupport.maximal_graph_displayed
#print axioms ATG.Spectral.EdgeSupport.displayed_singleton
#print axioms ATG.Spectral.EdgeSupport.displayed_pair
#print axioms ATG.Spectral.EdgeSupport.displayed_blocks
#print axioms ATG.Spectral.EdgeSupport.lift_projection
#print axioms ATG.Spectral.EdgeSupport.strict_amgm
#print axioms ATG.Spectral.EdgeSupport.rational_concavity_witnesses

-- HigherSubrank (Chang-Gesmundo-Zuiddam arXiv:2604.19872 sharp local cutoff & Remark 3.8)
#print axioms ATG.Calculus.HigherSubrank.conv_comm
#print axioms ATG.Calculus.HigherSubrank.conv_assoc
#print axioms ATG.Calculus.HigherSubrank.coeff_over
#print axioms ATG.Calculus.HigherSubrank.coeff_mul
#print axioms ATG.Calculus.HigherSubrank.Bmul_comm
#print axioms ATG.Calculus.HigherSubrank.Bmul_assoc
#print axioms ATG.Calculus.HigherSubrank.Bone_mul
#print axioms ATG.Calculus.HigherSubrank.Bmul_one
#print axioms ATG.Calculus.HigherSubrank.iterMul_cons
#print axioms ATG.Calculus.HigherSubrank.iterMul_append
#print axioms ATG.Calculus.HigherSubrank.coeff_combine
#print axioms ATG.Calculus.HigherSubrank.Bmul_linear
#print axioms ATG.Calculus.HigherSubrank.coeff_zero
#print axioms ATG.Calculus.HigherSubrank.power_zero
#print axioms ATG.Calculus.HigherSubrank.power_over
#print axioms ATG.Calculus.HigherSubrank.power_mul_power
#print axioms ATG.Calculus.HigherSubrank.power_mul_same
#print axioms ATG.Calculus.HigherSubrank.line_linear
#print axioms ATG.Calculus.HigherSubrank.branchX_linear
#print axioms ATG.Calculus.HigherSubrank.branchY_linear
#print axioms ATG.Calculus.HigherSubrank.readout_linear
#print axioms ATG.Calculus.HigherSubrank.coeff_line_mul
#print axioms ATG.Calculus.HigherSubrank.coeff_other_mul
#print axioms ATG.Calculus.HigherSubrank.line_prefix
#print axioms ATG.Calculus.HigherSubrank.branchX_prefix
#print axioms ATG.Calculus.HigherSubrank.branchY_prefix
#print axioms ATG.Calculus.HigherSubrank.other_block
#print axioms ATG.Calculus.HigherSubrank.sharp_local_restriction
#print axioms ATG.Calculus.HigherSubrank.sharp_local_endpoint
#print axioms ATG.Calculus.HigherSubrank.sharp_local_subrank
#print axioms ATG.Calculus.HigherSubrank.endpoint_subrank
#print axioms ATG.Calculus.HigherSubrank.word_eta
#print axioms ATG.Calculus.HigherSubrank.R3_support_iff
#print axioms ATG.Calculus.HigherSubrank.R3_two_zeros
#print axioms ATG.Calculus.HigherSubrank.R3_cover_le_two
#print axioms ATG.Calculus.HigherSubrank.binarySix_distinct
#print axioms ATG.Calculus.HigherSubrank.binarySix_support
#print axioms ATG.Calculus.HigherSubrank.R3_no_single_change
#print axioms ATG.Calculus.HigherSubrank.binarySix_diagonal
#print axioms ATG.Calculus.HigherSubrank.uniformMass_on
#print axioms ATG.Calculus.HigherSubrank.uniformMass_off
#print axioms ATG.Calculus.HigherSubrank.R3_probability
#print axioms ATG.Calculus.HigherSubrank.R3_marginals
#print axioms ATG.Calculus.HigherSubrank.binarySix_iff
#print axioms ATG.Calculus.HigherSubrank.R3_gram
#print axioms ATG.Calculus.HigherSubrank.R3_marginal_ge_two
#print axioms ATG.Calculus.HigherSubrank.R3_product_entry
#print axioms ATG.Calculus.HigherSubrank.R3_pairing
#print axioms ATG.Calculus.HigherSubrank.R3_disjoint_terms
#print axioms ATG.Calculus.HigherSubrank.R3_all_bases_ge_two
#print axioms ATG.Calculus.HigherSubrank.R3words_iff
#print axioms ATG.Calculus.HigherSubrank.R3_stable_rank_eq_two
#print axioms ATG.Calculus.HigherSubrank.coverWeight_eq_max
#print axioms ATG.Calculus.HigherSubrank.cover_sum
#print axioms ATG.Calculus.HigherSubrank.truncated_line_cover
#print axioms ATG.Calculus.HigherSubrank.truncated_line_support_cover
#print axioms ATG.Calculus.HigherSubrank.truncated_line_cost

-- ToyodaCounterexample (Toyoda IMRN 2025 / arXiv:2411.13877 §1.3 negative answer)
#print axioms ATG.Geometry.ToyodaCounterexample.D_symm
#print axioms ATG.Geometry.ToyodaCounterexample.D_diag_zero
#print axioms ATG.Geometry.ToyodaCounterexample.D_pos
#print axioms ATG.Geometry.ToyodaCounterexample.D_triangle
#print axioms ATG.Geometry.ToyodaCounterexample.omega_centered
#print axioms ATG.Geometry.ToyodaCounterexample.omega_factor
#print axioms ATG.Geometry.ToyodaCounterexample.omega_psd
#print axioms ATG.Geometry.ToyodaCounterexample.omega_signs
#print axioms ATG.Geometry.ToyodaCounterexample.omega_deficit
#print axioms ATG.Geometry.ToyodaCounterexample.D_sqrt_metric
#print axioms ATG.Geometry.ToyodaCounterexample.stress_D
#print axioms ATG.Geometry.ToyodaCounterexample.delta_nonneg
#print axioms ATG.Geometry.ToyodaCounterexample.delta_concave
#print axioms ATG.Geometry.ToyodaCounterexample.delta_bounds
#print axioms ATG.Geometry.ToyodaCounterexample.two_against_three
#print axioms ATG.Geometry.ToyodaCounterexample.stress_expansion
#print axioms ATG.Geometry.ToyodaCounterexample.planar_cat0_inequality
#print axioms ATG.Geometry.ToyodaCounterexample.D_not_cat0_embeddable
#print axioms ATG.Geometry.ToyodaCounterexample.no_octahedron_comparison
#print axioms ATG.Geometry.ToyodaCounterexample.sum_add
#print axioms ATG.Geometry.ToyodaCounterexample.sum_mul
#print axioms ATG.Geometry.ToyodaCounterexample.sum_zero
#print axioms ATG.Geometry.ToyodaCounterexample.sum_sub
#print axioms ATG.Geometry.ToyodaCounterexample.sum_congr
#print axioms ATG.Geometry.ToyodaCounterexample.pivot_identity
#print axioms ATG.Geometry.ToyodaCounterexample.isIntPD_sound
#print axioms ATG.Geometry.ToyodaCounterexample.all_quadruples_euclidean
#print axioms ATG.Geometry.ToyodaCounterexample.completed_symm
#print axioms ATG.Geometry.ToyodaCounterexample.completed_agrees
#print axioms ATG.Geometry.ToyodaCounterexample.all_180_completions_euclidean
#print axioms ATG.Geometry.ToyodaCounterexample.toyoda_slack_identity
#print axioms ATG.Geometry.ToyodaCounterexample.toyoda_gram
#print axioms ATG.Geometry.ToyodaCounterexample.anchored_realization
#print axioms ATG.Geometry.ToyodaCounterexample.pd_psd
#print axioms ATG.Geometry.ToyodaCounterexample.completed_hollow
#print axioms ATG.Geometry.ToyodaCounterexample.toyoda_transfer
#print axioms ATG.Geometry.ToyodaCounterexample.D_satisfies_toyoda_bijections
#print axioms ATG.Geometry.ToyodaCounterexample.no_gram_comparison

-- PowerPrice (Ch. XIX · Simultaneous adelic comparison & Beal power-price calculus)
#print axioms ATG.Arithmetic.PowerPrice.cone_mix
#print axioms ATG.Arithmetic.PowerPrice.restrict_cut
#print axioms ATG.Arithmetic.PowerPrice.signal_add
#print axioms ATG.Arithmetic.PowerPrice.copy
#print axioms ATG.Arithmetic.PowerPrice.signs
#print axioms ATG.Arithmetic.PowerPrice.flag_balance
#print axioms ATG.Arithmetic.PowerPrice.probe
#print axioms ATG.Arithmetic.PowerPrice.denom_bound
#print axioms ATG.Arithmetic.PowerPrice.layer_split
#print axioms ATG.Arithmetic.PowerPrice.empirical
#print axioms ATG.Arithmetic.PowerPrice.collect
#print axioms ATG.Arithmetic.PowerPrice.balance

-- ForestRiemannRoch (Ch. XX · Synthetic cohomology forest determinant & spectral prices)
#print axioms ATG.Spectral.ForestRiemannRoch.forest_det
#print axioms ATG.Spectral.ForestRiemannRoch.triangle
#print axioms ATG.Spectral.ForestRiemannRoch.square
#print axioms ATG.Spectral.ForestRiemannRoch.signed
#print axioms ATG.Spectral.ForestRiemannRoch.Prices.no_patch
#print axioms ATG.Spectral.ForestRiemannRoch.Prices.impossible
#print axioms ATG.Spectral.ForestRiemannRoch.Prices.non_tree

-- AdelicTower (Ch. XXI · Adelic Hodge filtration, Vojta/abc spacing & ERH signed traces)
#print axioms ATG.Arithmetic.AdelicTower.expectedGap
#print axioms ATG.Arithmetic.AdelicTower.spaced
#print axioms ATG.Arithmetic.AdelicTower.classCount
#print axioms ATG.Arithmetic.AdelicTower.occupied
#print axioms ATG.Arithmetic.AdelicTower.degreeSaving
#print axioms ATG.Arithmetic.AdelicTower.signedTrace

-- UniversalHarvest (Ch. XXII · Three-flat, matrix multiplication, PIT & irrationality harvest)
#print axioms ATG.Calculus.UniversalHarvest.sq_pair
#print axioms ATG.Calculus.UniversalHarvest.defect_mid
#print axioms ATG.Calculus.UniversalHarvest.defect_const
#print axioms ATG.Calculus.UniversalHarvest.tree_route_max_iff
#print axioms ATG.Calculus.UniversalHarvest.tree_route
#print axioms ATG.Calculus.UniversalHarvest.profile_certificate
#print axioms ATG.Calculus.UniversalHarvest.pairs_mono
#print axioms ATG.Calculus.UniversalHarvest.two_pairs_add
#print axioms ATG.Calculus.UniversalHarvest.choose_twice_add
#print axioms ATG.Calculus.UniversalHarvest.multiplicity_dimension_bound
#print axioms ATG.Calculus.UniversalHarvest.run_some_iff
#print axioms ATG.Calculus.UniversalHarvest.run_nil_iff
#print axioms ATG.Calculus.UniversalHarvest.probe_coeff
#print axioms ATG.Calculus.UniversalHarvest.probe_singleton
#print axioms ATG.Calculus.UniversalHarvest.label_square
#print axioms ATG.Calculus.UniversalHarvest.cube_growth
#print axioms ATG.Calculus.UniversalHarvest.empty_word
#print axioms ATG.Calculus.UniversalHarvest.constant_distance_mid
#print axioms ATG.Calculus.UniversalHarvest.equal_phases
#print axioms ATG.Calculus.UniversalHarvest.zero_loads
#print axioms ATG.Calculus.UniversalHarvest.cube_growth_zero
#print axioms ATG.Calculus.UniversalHarvest.zero_wire

-- AdelicSelection (Wall 1 · Uniform adelic selection, Northcott cuts & universal sign averaging)
#print axioms ATG.Spectral.AdelicSelection.moment
#print axioms ATG.Spectral.AdelicSelection.linear
#print axioms ATG.Spectral.AdelicSelection.sign_average
#print axioms ATG.Spectral.AdelicSelection.paired
#print axioms ATG.Spectral.AdelicSelection.leibniz_average
#print axioms ATG.Spectral.AdelicSelection.price_bound
#print axioms ATG.Spectral.AdelicSelection.two_classes
#print axioms ATG.Spectral.AdelicSelection.triangle
#print axioms ATG.Spectral.AdelicSelection.obstruction
#print axioms ATG.Spectral.AdelicSelection.game
#print axioms ATG.Spectral.AdelicSelection.forced
#print axioms ATG.Spectral.AdelicSelection.gauge
#print axioms ATG.Spectral.AdelicSelection.merge
#print axioms ATG.Spectral.AdelicSelection.wrap
#print axioms ATG.Spectral.AdelicSelection.cut_bound
#print axioms ATG.Spectral.AdelicSelection.northcott

-- GammaDeterminant (Wall 2 · Pascal-Laguerre characteristic congruence, pencil det & paired block)
#print axioms ATG.Arithmetic.GammaDeterminant.sum_congr
#print axioms ATG.Arithmetic.GammaDeterminant.sum_head
#print axioms ATG.Arithmetic.GammaDeterminant.sum_add
#print axioms ATG.Arithmetic.GammaDeterminant.sum_mul
#print axioms ATG.Arithmetic.GammaDeterminant.sum_lin
#print axioms ATG.Arithmetic.GammaDeterminant.sum_cut
#print axioms ATG.Arithmetic.GammaDeterminant.harm_step
#print axioms ATG.Arithmetic.GammaDeterminant.binomDual_nat_eps
#print axioms ATG.Arithmetic.GammaDeterminant.binomDual_nat
#print axioms ATG.Arithmetic.GammaDeterminant.binomDual_conv
#print axioms ATG.Arithmetic.GammaDeterminant.binomDual_pascal
#print axioms ATG.Arithmetic.GammaDeterminant.sign_succ
#print axioms ATG.Arithmetic.GammaDeterminant.sign_add
#print axioms ATG.Arithmetic.GammaDeterminant.sign_sq
#print axioms ATG.Arithmetic.GammaDeterminant.reflect_binom
#print axioms ATG.Arithmetic.GammaDeterminant.binomQ_ne
#print axioms ATG.Arithmetic.GammaDeterminant.binomQ_first
#print axioms ATG.Arithmetic.GammaDeterminant.binomQ_symm
#print axioms ATG.Arithmetic.GammaDeterminant.binomQ_split
#print axioms ATG.Arithmetic.GammaDeterminant.U_diag
#print axioms ATG.Arithmetic.GammaDeterminant.W_entry
#print axioms ATG.Arithmetic.GammaDeterminant.W_pascal
#print axioms ATG.Arithmetic.GammaDeterminant.W_choose
#print axioms ATG.Arithmetic.GammaDeterminant.binomQ_choose
#print axioms ATG.Arithmetic.GammaDeterminant.diff_zero
#print axioms ATG.Arithmetic.GammaDeterminant.diff_step
#print axioms ATG.Arithmetic.GammaDeterminant.rising_binom
#print axioms ATG.Arithmetic.GammaDeterminant.alt_harmonic_sum
#print axioms ATG.Arithmetic.GammaDeterminant.W_nested
#print axioms ATG.Arithmetic.GammaDeterminant.W_involution
#print axioms ATG.Arithmetic.GammaDeterminant.mass_congruence
#print axioms ATG.Arithmetic.GammaDeterminant.harmonic_congruence
#print axioms ATG.Arithmetic.GammaDeterminant.pencil_congruence
#print axioms ATG.Arithmetic.GammaDeterminant.lap_row_linear
#print axioms ATG.Arithmetic.GammaDeterminant.lap_row_scale
#print axioms ATG.Arithmetic.GammaDeterminant.lap_swap
#print axioms ATG.Arithmetic.GammaDeterminant.lap_repeated
#print axioms ATG.Arithmetic.GammaDeterminant.minor_row
#print axioms ATG.Arithmetic.GammaDeterminant.minor_col
#print axioms ATG.Arithmetic.GammaDeterminant.minor_transpose
#print axioms ATG.Arithmetic.GammaDeterminant.det_transpose
#print axioms ATG.Arithmetic.GammaDeterminant.minor_congr
#print axioms ATG.Arithmetic.GammaDeterminant.det_congr
#print axioms ATG.Arithmetic.GammaDeterminant.det_lower_mul
#print axioms ATG.Arithmetic.GammaDeterminant.det_ident
#print axioms ATG.Arithmetic.GammaDeterminant.det_lower
#print axioms ATG.Arithmetic.GammaDeterminant.det_unit_lower
#print axioms ATG.Arithmetic.GammaDeterminant.det_upper
#print axioms ATG.Arithmetic.GammaDeterminant.det_unit_upper
#print axioms ATG.Arithmetic.GammaDeterminant.det_right
#print axioms ATG.Arithmetic.GammaDeterminant.U_lower
#print axioms ATG.Arithmetic.GammaDeterminant.pencil_det
#print axioms ATG.Arithmetic.GammaDeterminant.pair2_det
#print axioms ATG.Arithmetic.GammaDeterminant.paired_pos
#print axioms ATG.Arithmetic.GammaDeterminant.pair2_nonzero
#print axioms ATG.Arithmetic.GammaDeterminant.lap_exchange
#print axioms ATG.Arithmetic.GammaDeterminant.det_block_lower
#print axioms ATG.Arithmetic.GammaDeterminant.det_block_upper
#print axioms ATG.Arithmetic.GammaDeterminant.paired_det
#print axioms ATG.Arithmetic.GammaDeterminant.paired_pencil_det
#print axioms ATG.Arithmetic.GammaDeterminant.paired_pencil_pos
#print axioms ATG.Arithmetic.GammaDeterminant.kernel_zero
#print axioms ATG.Arithmetic.GammaDeterminant.kernel_signs
#print axioms ATG.Arithmetic.GammaDeterminant.shifted_upper
#print axioms ATG.Arithmetic.GammaDeterminant.shifted_two
#print axioms ATG.Arithmetic.GammaDeterminant.det_empty
#print axioms ATG.Arithmetic.GammaDeterminant.pencil_three
#print axioms ATG.Arithmetic.GammaDeterminant.det_residue
#print axioms ATG.Arithmetic.GammaDeterminant.pairedReduction_det
#print axioms ATG.Arithmetic.GammaDeterminant.kernel_residue
#print axioms ATG.Arithmetic.GammaDeterminant.det_scale
#print axioms ATG.Arithmetic.GammaDeterminant.paired_prime_regression
#print axioms ATG.Arithmetic.GammaDeterminant.paired_odd_prime

-- OverlapExtinction (Wall 3 · Signed-overlap extinction, Thue-Morse, prime exclusion & cutoff invariant)
#print axioms ATG.Dynamics.OverlapExtinction.splitBlock
#print axioms ATG.Dynamics.OverlapExtinction.smallBlock
#print axioms ATG.Dynamics.OverlapExtinction.bothSigns
#print axioms ATG.Dynamics.OverlapExtinction.complementBlock
#print axioms ATG.Dynamics.OverlapExtinction.equalBlock
#print axioms ATG.Dynamics.OverlapExtinction.signedOverlap
#print axioms ATG.Dynamics.OverlapExtinction.tm_digit
#print axioms ATG.Dynamics.OverlapExtinction.tm_even
#print axioms ATG.Dynamics.OverlapExtinction.tm_odd
#print axioms ATG.Dynamics.OverlapExtinction.tm_complement
#print axioms ATG.Dynamics.OverlapExtinction.tm_zeroScore
#print axioms ATG.Dynamics.OverlapExtinction.iterateRatio
#print axioms ATG.Dynamics.OverlapExtinction.cutoffInvariant
#print axioms ATG.Dynamics.OverlapExtinction.cutoffGrowth
#print axioms ATG.Dynamics.OverlapExtinction.cutoffDoubling
#print axioms ATG.Dynamics.OverlapExtinction.radialBandWidth
#print axioms ATG.Dynamics.OverlapExtinction.fordSpacing
#print axioms ATG.Dynamics.OverlapExtinction.cauchySchwarzIdentity
#print axioms ATG.Dynamics.OverlapExtinction.cauchySchwarz
#print axioms ATG.Dynamics.OverlapExtinction.cosetPartition_exists
#print axioms ATG.Dynamics.OverlapExtinction.cosetDifferences
#print axioms ATG.Dynamics.OverlapExtinction.cosetOrthogonality
#print axioms ATG.Dynamics.OverlapExtinction.centered_sum
#print axioms ATG.Dynamics.OverlapExtinction.centered_energy
#print axioms ATG.Dynamics.OverlapExtinction.avoided_dot
#print axioms ATG.Dynamics.OverlapExtinction.primeCosetExclusion
#print axioms ATG.Dynamics.OverlapExtinction.primeOrderExclusion
#print axioms ATG.Dynamics.OverlapExtinction.fullLiftDistance
#print axioms ATG.Dynamics.OverlapExtinction.fullLiftScore
#print axioms ATG.Dynamics.OverlapExtinction.fibres_of_order
#print axioms ATG.Dynamics.OverlapExtinction.binaryReturn
#print axioms ATG.Dynamics.OverlapExtinction.binaryStrictHit
#print axioms ATG.Dynamics.OverlapExtinction.binaryOrderHit
#print axioms ATG.Dynamics.OverlapExtinction.cellMeets_iff
#print axioms ATG.Dynamics.OverlapExtinction.cellInside_iff
#print axioms ATG.Dynamics.OverlapExtinction.twoSubcells
#print axioms ATG.Dynamics.OverlapExtinction.gridGap
#print axioms ATG.Dynamics.OverlapExtinction.prefixPacking
#print axioms ATG.Dynamics.OverlapExtinction.suffixLossCount
#print axioms ATG.Dynamics.OverlapExtinction.Endpoint
#print axioms ATG.Dynamics.OverlapExtinction.markForward
#print axioms ATG.Dynamics.OverlapExtinction.Walk
#print axioms ATG.Dynamics.OverlapExtinction.branchCertificate
#print axioms ATG.Dynamics.OverlapExtinction.rankLength
#print axioms ATG.Dynamics.OverlapExtinction.rankDecode
#print axioms ATG.Dynamics.OverlapExtinction.rankLoopUnique
#print axioms ATG.Dynamics.OverlapExtinction.periodicNumerator
#print axioms ATG.Dynamics.OverlapExtinction.reduceShift
#print axioms ATG.Dynamics.OverlapExtinction.firstLoss_iff
#print axioms ATG.Dynamics.OverlapExtinction.lastLoss_iff

-- GaloisDescent (Ch. XXIII · Galois action on spectral prices, square collapse & F4/F2 descent)
#print axioms ATG.Arithmetic.GaloisDescent.pull_one
#print axioms ATG.Arithmetic.GaloisDescent.pull_mul
#print axioms ATG.Arithmetic.GaloisDescent.pullCopies
#print axioms ATG.Arithmetic.GaloisDescent.logInt
#print axioms ATG.Arithmetic.GaloisDescent.squarePrice
#print axioms ATG.Arithmetic.GaloisDescent.coordinate
#print axioms ATG.Arithmetic.GaloisDescent.gibbs
#print axioms ATG.Arithmetic.GaloisDescent.gibbsRoots
#print axioms ATG.Arithmetic.GaloisDescent.Binary.rankThree
#print axioms ATG.Arithmetic.GaloisDescent.Binary.noRankTwo
#print axioms ATG.Arithmetic.GaloisDescent.Binary.linear
#print axioms ATG.Arithmetic.GaloisDescent.Binary.inverse
#print axioms ATG.Arithmetic.GaloisDescent.Binary.intertwines
#print axioms ATG.Arithmetic.GaloisDescent.Ensemble.rootChoice
#print axioms ATG.Arithmetic.GaloisDescent.Ensemble.cancel
#print axioms ATG.Arithmetic.GaloisDescent.Ensemble.localMean
#print axioms ATG.Arithmetic.GaloisDescent.Ensemble.adelic

-- SimplicialHolonomy (Ch. XXIV · Cut-metric Möbius curvature, bosonic/fermionic duality & diversity)
#print axioms ATG.SimplicialHolonomy.mobius_sign
#print axioms ATG.SimplicialHolonomy.cut_indicator
#print axioms ATG.SimplicialHolonomy.cut_alt
#print axioms ATG.SimplicialHolonomy.cut_mobius_exact
#print axioms ATG.SimplicialHolonomy.cut_curvature_zero
#print axioms ATG.SimplicialHolonomy.contact_gap
#print axioms ATG.SimplicialHolonomy.tensor_ratio
#print axioms ATG.SimplicialHolonomy.bosonic_triangle_defect
#print axioms ATG.SimplicialHolonomy.fermionic_triangle_zero_defect
#print axioms ATG.SimplicialHolonomy.bosonic_square_defect
#print axioms ATG.SimplicialHolonomy.fermionic_square_defect
#print axioms ATG.SimplicialHolonomy.kasteleyn_square
#print axioms ATG.SimplicialHolonomy.reversal
#print axioms ATG.SimplicialHolonomy.odd_cycle_reversal_cancellation
#print axioms ATG.SimplicialHolonomy.diversity_triangle

-- SpectralZeta (Ch. XXV · Projective height zeta, orbit stratification & Ruelle cyclotomic collapse)
#print axioms ATG.Spectral.SpectralZeta.zero_mul
#print axioms ATG.Spectral.SpectralZeta.one_mul
#print axioms ATG.Spectral.SpectralZeta.shift_mul
#print axioms ATG.Spectral.SpectralZeta.sub_mul
#print axioms ATG.Spectral.SpectralZeta.linear_mul
#print axioms ATG.Spectral.SpectralZeta.geom_inverse
#print axioms ATG.Spectral.SpectralZeta.clear_projective
#print axioms ATG.Spectral.SpectralZeta.Z_N_coeff
#print axioms ATG.Spectral.SpectralZeta.proj_zeta_identity
#print axioms ATG.Spectral.SpectralZeta.proj_zeta_cleared
#print axioms ATG.Spectral.SpectralZeta.rank1_plus_rank2
#print axioms ATG.Spectral.SpectralZeta.pure_coeff_deg1
#print axioms ATG.Spectral.SpectralZeta.pair_coeff_deg0
#print axioms ATG.Spectral.SpectralZeta.pair_coeff_deg1
#print axioms ATG.Spectral.SpectralZeta.binary_values
#print axioms ATG.Spectral.SpectralZeta.shell_sum_deg1
#print axioms ATG.Spectral.SpectralZeta.total_const
#print axioms ATG.Spectral.SpectralZeta.total_pick
#print axioms ATG.Spectral.SpectralZeta.cycle_power
#print axioms ATG.Spectral.SpectralZeta.return_iff
#print axioms ATG.Spectral.SpectralZeta.cycle_trace
#print axioms ATG.Spectral.SpectralZeta.cycle_trace_iff
#print axioms ATG.Spectral.SpectralZeta.increasing_power
#print axioms ATG.Spectral.SpectralZeta.dag_trace
#print axioms ATG.Spectral.SpectralZeta.mul_prefix
#print axioms ATG.Spectral.SpectralZeta.det_unique
#print axioms ATG.Spectral.SpectralZeta.mono_mul
#print axioms ATG.Spectral.SpectralZeta.cycle_det
#print axioms ATG.Spectral.SpectralZeta.cycle_zeta
#print axioms ATG.Spectral.SpectralZeta.dag_det
#print axioms ATG.Spectral.SpectralZeta.dag_zeta

-- OperadicContraction (Ch. XXVI · Tensor-network Steiner energy, entanglement swapping & loop-tree gap)
#print axioms ATG.Core.OperadicContraction.wires_price
#print axioms ATG.Core.OperadicContraction.steiner_upper_bound
#print axioms ATG.Core.OperadicContraction.steiner_minimum
#print axioms ATG.Core.OperadicContraction.steiner_infimum
#print axioms ATG.Core.OperadicContraction.bell_chain_triangle
#print axioms ATG.Core.OperadicContraction.wire_chain_bound
#print axioms ATG.Core.OperadicContraction.surplus_nonneg
#print axioms ATG.Core.OperadicContraction.surplus_additive_on_disjoint
#print axioms ATG.Core.OperadicContraction.bell_contract_exact
#print axioms ATG.Core.OperadicContraction.W_contract_flattening_rank
#print axioms ATG.Core.OperadicContraction.W_mixed_inverse
#print axioms ATG.Core.OperadicContraction.W_pair_minor
#print axioms ATG.Core.OperadicContraction.square_tree_bound
#print axioms ATG.Core.OperadicContraction.square_loop_tree_gap
#print axioms ATG.Core.OperadicContraction.square_steiner_witness
#print axioms ATG.Core.OperadicContraction.square_squared_gap

-- BerkovichSkeleton (Ch. XXVII · Bruhat-Tits discrete Laplacian, Green symmetry & A2 four-point defect)
#print axioms ATG.Arithmetic.BerkovichSkeleton.lap_mono_at
#print axioms ATG.Arithmetic.BerkovichSkeleton.lap_contact
#print axioms ATG.Arithmetic.BerkovichSkeleton.max_subharmonic
#print axioms ATG.Arithmetic.BerkovichSkeleton.root_harmonic
#print axioms ATG.Arithmetic.BerkovichSkeleton.thermal_nonnegative
#print axioms ATG.Arithmetic.BerkovichSkeleton.thermal_lap
#print axioms ATG.Arithmetic.BerkovichSkeleton.thermal_subharmonic
#print axioms ATG.Arithmetic.BerkovichSkeleton.sum_by_edges
#print axioms ATG.Arithmetic.BerkovichSkeleton.outward_flux
#print axioms ATG.Arithmetic.BerkovichSkeleton.dirichlet_identity
#print axioms ATG.Arithmetic.BerkovichSkeleton.green_symmetry
#print axioms ATG.Arithmetic.BerkovichSkeleton.apartment_four_point

-- QuantumFreeATG (Ch. XXVIII · Catalan/double-factorial moments, Pauli GT curvature & |C4> cluster ranks)
#print axioms ATG.Spectral.QuantumFreeATG.fact_succ
#print axioms ATG.Spectral.QuantumFreeATG.fact_pos
#print axioms ATG.Spectral.QuantumFreeATG.doubleFact_pos
#print axioms ATG.Spectral.QuantumFreeATG.paths_fact
#print axioms ATG.Spectral.QuantumFreeATG.catalan_central
#print axioms ATG.Spectral.QuantumFreeATG.even_fact
#print axioms ATG.Spectral.QuantumFreeATG.catalan_factorial
#print axioms ATG.Spectral.QuantumFreeATG.moment_ratio
#print axioms ATG.Spectral.QuantumFreeATG.pow_le_fact
#print axioms ATG.Spectral.QuantumFreeATG.catalan_le_doubleFact
#print axioms ATG.Spectral.QuantumFreeATG.catalan_lt_doubleFact
#print axioms ATG.Spectral.QuantumFreeATG.ratio_decay
#print axioms ATG.Spectral.QuantumFreeATG.pauli_commutator
#print axioms ATG.Spectral.QuantumFreeATG.pauli_commutator_frobenius
#print axioms ATG.Spectral.QuantumFreeATG.commuting_zero_defect
#print axioms ATG.Spectral.QuantumFreeATG.commuting_zero_of_mul
#print axioms ATG.Spectral.QuantumFreeATG.pauli_quartic_gap
#print axioms ATG.Spectral.QuantumFreeATG.cluster_parity_factor
#print axioms ATG.Spectral.QuantumFreeATG.diagonal_factor
#print axioms ATG.Spectral.QuantumFreeATG.diagonal_rank_two
#print axioms ATG.Spectral.QuantumFreeATG.adjacent_rank_four
#print axioms ATG.Spectral.QuantumFreeATG.cluster_cyclic
#print axioms ATG.Spectral.QuantumFreeATG.singleton_rank_two
#print axioms ATG.Spectral.QuantumFreeATG.w_ratio_certificates
