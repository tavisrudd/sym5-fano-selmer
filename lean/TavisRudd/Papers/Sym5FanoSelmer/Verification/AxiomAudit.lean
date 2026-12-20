import TavisRudd.Papers.Sym5FanoSelmer.PaperInterface

/-!
# Axiom dependencies of the arithmetic, linear algebra, analytic and cohomological declarations

Each query lists the transitive axioms of the named declaration. Numerical
input values are definitions. The audit of a proof about these values does
not certify the geometric or arithmetic computations that supplied them.
-/

#print axioms TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.independent_of_minor
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.rescale_minor_iff
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.change_columns_iff
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.proportional_minor
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.three_minors
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.simultaneous_vanishing
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.family_minors
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.independent_of_two_rows

#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.Five
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.Markings
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.h2
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.h6
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.relation
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.dot
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.detector_invariant
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.z23
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.w23
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.z97
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.w97
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.z653
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.w653
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.satisfiesRelation
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.relation_checks
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.marked
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.marked_values
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.rootLog
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.half_sums
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.transport
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.row23
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.row97
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.row653
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.row23_eq
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.row97_eq
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.row653_eq
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.changed_transport

#print axioms TavisRudd.Papers.Sym5FanoSelmer.IntegralPair.spans_of_independent_image
#print axioms TavisRudd.Papers.Sym5FanoSelmer.IntegralPair.basis_of_residual_pair

#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.Coordinates
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.rows
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.rows_surjective
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.mem_ker_rows_iff
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.finrank_ker_rows
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.finrank_ker_eq_two_add
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.finrank_le_two_add

#print axioms TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation.eq_of_gap
#print axioms TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation.boundary_example
#print axioms TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation.endpoint_bounds
#print axioms TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation.index_eq_of_enclosure
#print axioms TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation.index_eq_of_real_bounds

#print axioms TavisRudd.Papers.Sym5FanoSelmer.SevenAdic.Reduction
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SevenAdic.residueScalars
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SevenAdic.finrank_reduction
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SevenAdic.basis_of_reduction

#print axioms TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.independent_of_transport
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.defect_eq_zero
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.residual_bound
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.unit_plane
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.reduced
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.image_spans_unit_plane
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.rational_dimension
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.basis_of_detector_and_index_data
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.root
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.quotient
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.multiplier
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.reciprocal_coefficients
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.target
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.scale
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.reciprocal_specialization
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.targetChange
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.reciprocalChange
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.quotient_to_target
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.reciprocal_to_quotient
#print axioms TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.elliptic_models
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.directLogs
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.inverseLogs
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.direct_det
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.inverse_det
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.span_of_logs
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.projections
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.full_image
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.finite_coprime
#print axioms TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.index_of_logs
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.basis_of_detector_and_unit_logs
#print axioms TavisRudd.Papers.Sym5FanoSelmer.EllipsoidBox.radius
#print axioms TavisRudd.Papers.Sym5FanoSelmer.EllipsoidBox.coordinate_sq
#print axioms TavisRudd.Papers.Sym5FanoSelmer.EllipsoidBox.mem_box
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding.shifted
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding.excess
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding.charge
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding.excess_le
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding.charge_le
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding.suffix_bound
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch.extend
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch.candidates
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch.suffix_reached
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch.reached
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration.passes
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration.enumeration
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration.passes_suffix
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration.reaches_ellipsoid
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration.charge_suffix
#print axioms TavisRudd.Papers.Sym5FanoSelmer.RealLevel.width
#print axioms TavisRudd.Papers.Sym5FanoSelmer.RealLevel.spent
#print axioms TavisRudd.Papers.Sym5FanoSelmer.RealLevel.search
#print axioms TavisRudd.Papers.Sym5FanoSelmer.RealLevel.spent_iff
#print axioms TavisRudd.Papers.Sym5FanoSelmer.RealLevel.spent_suffix
#print axioms TavisRudd.Papers.Sym5FanoSelmer.RealLevel.reaches_ellipsoid
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.allowed
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.either_sign
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.spent_neg
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.representatives
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.reflected
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.representative_mem
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.reflected_mem
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.reflected_of_bounds
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.norm_test_neg
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate.value
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate.error_le
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate.corrected
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate.corrected_le
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate.index_bound
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate.absolute_error
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PackingSearch.reduced_bound
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SelmerComparison.basis_of_ambient_detectors
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SelmerComparison.basis_of_ambient_classes
#print axioms TavisRudd.Papers.Sym5FanoSelmer.TorsionQuotient.kernel_of_coordinates
#print axioms TavisRudd.Papers.Sym5FanoSelmer.TorsionQuotient.separate
#print axioms TavisRudd.Papers.Sym5FanoSelmer.TorsionQuotient.loss
#print axioms TavisRudd.Papers.Sym5FanoSelmer.TorsionQuotient.nilpotent_obstruction
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PrincipalExtension.quotient_baer
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PrincipalExtension.prescribe
#print axioms TavisRudd.Papers.Sym5FanoSelmer.CoefficientMap.annihilator
#print axioms TavisRudd.Papers.Sym5FanoSelmer.CoefficientMap.extend
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SeparatingCharacter.exists_detecting
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SeparatingCharacter.annihilates_values
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Truncation.survives
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Truncation.pairing_unit
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Truncation.depth
#print axioms TavisRudd.Papers.Sym5FanoSelmer.OnePlace.killed
#print axioms TavisRudd.Papers.Sym5FanoSelmer.OnePlace.zero
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Reciprocity.tests
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Reciprocity.exclude
#print axioms TavisRudd.Papers.Sym5FanoSelmer.RationalFactor.nonzero
#print axioms TavisRudd.Papers.Sym5FanoSelmer.RationalFactor.isolate
#print axioms TavisRudd.Papers.Sym5FanoSelmer.CentralOrder.order_two
#print axioms TavisRudd.Papers.Sym5FanoSelmer.LocalConditions.graphs
#print axioms TavisRudd.Papers.Sym5FanoSelmer.LocalConditions.laws
#print axioms TavisRudd.Papers.Sym5FanoSelmer.LocalConditions.assemble
#print axioms TavisRudd.Papers.Sym5FanoSelmer.AnalyticOrder.order_two
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Restriction.fixed
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Restriction.correct
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Restriction.injective
#print axioms TavisRudd.Papers.Sym5FanoSelmer.OddTorsion.zero
#print axioms TavisRudd.Papers.Sym5FanoSelmer.OddTorsion.injective
#print axioms TavisRudd.Papers.Sym5FanoSelmer.OddTorsion.index_kills
#print axioms TavisRudd.Papers.Sym5FanoSelmer.TrivialRestriction.kernel
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PrimitiveCorrection.exists_primitive
#print axioms TavisRudd.Papers.Sym5FanoSelmer.QuadraticSigns.vanish_of_two_restrictions
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PrimitiveRestriction.survives
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PairExtension.extend
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PairExtension.split
#print axioms TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.denominator
#print axioms TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.correction
#print axioms TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.numerator
#print axioms TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.sign
#print axioms TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.weights
#print axioms TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.rows71
#print axioms TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.rows971
#print axioms TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.lifts
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.sub
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.inv
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.add
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.bits
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.velu
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.reciprocal
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.minimal
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.kernelTest
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.linear
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.root_points
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.transport
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.averages
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.target_logs
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.controls
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.onChart
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.full
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.generators
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.constantTerm
#print axioms TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.charts
#print axioms TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive.power
#print axioms TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive.determinant
#print axioms TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive.fixed_zero
#print axioms TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive.no_invariants
#print axioms TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive.survives
#print axioms TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive.restricted
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Saturation.minor
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Saturation.Reduction
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Saturation.residueScalars
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Saturation.independent
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Saturation.saturated
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PrimaryLift.exhaust
#print axioms TavisRudd.Papers.Sym5FanoSelmer.PrimaryLift.obstruction
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient.Coordinate
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient.project
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient.cancel
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient.divisible
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient.same
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient.count
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Discrete.killed
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Discrete.image
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Discrete.finish
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Discrete.upper
#print axioms TavisRudd.Papers.Sym5FanoSelmer.Discrete.quotient
#print axioms TavisRudd.Papers.Sym5FanoSelmer.LatticeImage.coordinates
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SevenComparison.indexData
#print axioms TavisRudd.Papers.Sym5FanoSelmer.SevenComparison.basis_and_quotient
#print axioms TavisRudd.Papers.Sym5FanoSelmer.GraphProjection.inputs
#print axioms TavisRudd.Papers.Sym5FanoSelmer.GraphProjection.graphs
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DetectorDepth.full
#print axioms TavisRudd.Papers.Sym5FanoSelmer.DirectOrder.order_two

/-!
# Elaborated types

Print each type with its implicit arguments exposed. This complements
the comparison of source headers and definition values.
-/

#check @TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.independent_of_minor
#check @TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.rescale_minor_iff
#check @TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.change_columns_iff
#check @TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.proportional_minor
#check @TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.independent_of_two_rows
#check @TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.family_minors
#check @TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.simultaneous_vanishing
#check @TavisRudd.Papers.Sym5FanoSelmer.ResidualPair.three_minors
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.Five
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.Markings
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.h2
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.h6
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.dot
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.relation
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.satisfiesRelation
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.relation_checks
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.detector_invariant
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.z23
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.z97
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.z653
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.w23
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.w97
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.w653
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.marked
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.marked_values
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.half_sums
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.rootLog
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.transport
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.row23
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.row97
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.row653
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.row23_eq
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.row97_eq
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.row653_eq
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorRows.changed_transport
#check @TavisRudd.Papers.Sym5FanoSelmer.IntegralPair.spans_of_independent_image
#check @TavisRudd.Papers.Sym5FanoSelmer.IntegralPair.basis_of_residual_pair
#check @TavisRudd.Papers.Sym5FanoSelmer.SevenAdic.Reduction
#check @TavisRudd.Papers.Sym5FanoSelmer.SevenAdic.basis_of_reduction
#check @TavisRudd.Papers.Sym5FanoSelmer.SevenAdic.finrank_reduction
#check @TavisRudd.Papers.Sym5FanoSelmer.SevenAdic.residueScalars
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.Coordinates
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.rows
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.rows_surjective
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.mem_ker_rows_iff
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.finrank_ker_rows
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.finrank_ker_eq_two_add
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitKernel.finrank_le_two_add
#check @TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation.boundary_example
#check @TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation.endpoint_bounds
#check @TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation.eq_of_gap
#check @TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation.index_eq_of_enclosure
#check @TavisRudd.Papers.Sym5FanoSelmer.RationalSeparation.index_eq_of_real_bounds
#check @TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.basis_of_detector_and_index_data
#check @TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.basis_of_detector_and_unit_logs
#check @TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.defect_eq_zero
#check @TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.image_spans_unit_plane
#check @TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.independent_of_transport
#check @TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.rational_dimension
#check @TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.reduced
#check @TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.residual_bound
#check @TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis.unit_plane
#check @TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.elliptic_models
#check @TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.multiplier
#check @TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.quotient
#check @TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.quotient_to_target
#check @TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.reciprocalChange
#check @TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.reciprocal_coefficients
#check @TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.reciprocal_specialization
#check @TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.reciprocal_to_quotient
#check @TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.root
#check @TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.scale
#check @TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.target
#check @TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels.targetChange
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.directLogs
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.direct_det
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.finite_coprime
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.full_image
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.index_of_logs
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.inverseLogs
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.inverse_det
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.projections
#check @TavisRudd.Papers.Sym5FanoSelmer.UnitIndex.span_of_logs
#check @TavisRudd.Papers.Sym5FanoSelmer.EllipsoidBox.coordinate_sq
#check @TavisRudd.Papers.Sym5FanoSelmer.EllipsoidBox.mem_box
#check @TavisRudd.Papers.Sym5FanoSelmer.EllipsoidBox.radius
#check @TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding.charge
#check @TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding.charge_le
#check @TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding.excess
#check @TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding.excess_le
#check @TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding.shifted
#check @TavisRudd.Papers.Sym5FanoSelmer.DirectedRounding.suffix_bound
#check @TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch.candidates
#check @TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch.extend
#check @TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch.reached
#check @TavisRudd.Papers.Sym5FanoSelmer.DescendingSearch.suffix_reached
#check @TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration.charge_suffix
#check @TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration.enumeration
#check @TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration.passes
#check @TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration.passes_suffix
#check @TavisRudd.Papers.Sym5FanoSelmer.DirectedEnumeration.reaches_ellipsoid
#check @TavisRudd.Papers.Sym5FanoSelmer.RealLevel.reaches_ellipsoid
#check @TavisRudd.Papers.Sym5FanoSelmer.RealLevel.search
#check @TavisRudd.Papers.Sym5FanoSelmer.RealLevel.spent
#check @TavisRudd.Papers.Sym5FanoSelmer.RealLevel.spent_iff
#check @TavisRudd.Papers.Sym5FanoSelmer.RealLevel.spent_suffix
#check @TavisRudd.Papers.Sym5FanoSelmer.RealLevel.width
#check @TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.allowed
#check @TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.either_sign
#check @TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.spent_neg
#check @TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.representatives
#check @TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.reflected
#check @TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.representative_mem
#check @TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.reflected_mem
#check @TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.reflected_of_bounds
#check @TavisRudd.Papers.Sym5FanoSelmer.SignedSearch.norm_test_neg
#check @TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate.value
#check @TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate.error_le
#check @TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate.corrected
#check @TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate.corrected_le
#check @TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate.index_bound
#check @TavisRudd.Papers.Sym5FanoSelmer.PackingEstimate.absolute_error
#check @TavisRudd.Papers.Sym5FanoSelmer.PackingSearch.reduced_bound
#check @TavisRudd.Papers.Sym5FanoSelmer.SelmerComparison.basis_of_ambient_classes
#check @TavisRudd.Papers.Sym5FanoSelmer.SelmerComparison.basis_of_ambient_detectors
#check @TavisRudd.Papers.Sym5FanoSelmer.TorsionQuotient.kernel_of_coordinates
#check @TavisRudd.Papers.Sym5FanoSelmer.TorsionQuotient.separate
#check @TavisRudd.Papers.Sym5FanoSelmer.TorsionQuotient.loss
#check @TavisRudd.Papers.Sym5FanoSelmer.TorsionQuotient.nilpotent_obstruction
#check @TavisRudd.Papers.Sym5FanoSelmer.PrincipalExtension.quotient_baer
#check @TavisRudd.Papers.Sym5FanoSelmer.PrincipalExtension.prescribe
#check @TavisRudd.Papers.Sym5FanoSelmer.CoefficientMap.annihilator
#check @TavisRudd.Papers.Sym5FanoSelmer.CoefficientMap.extend
#check @TavisRudd.Papers.Sym5FanoSelmer.SeparatingCharacter.exists_detecting
#check @TavisRudd.Papers.Sym5FanoSelmer.SeparatingCharacter.annihilates_values
#check @TavisRudd.Papers.Sym5FanoSelmer.Truncation.survives
#check @TavisRudd.Papers.Sym5FanoSelmer.Truncation.pairing_unit
#check @TavisRudd.Papers.Sym5FanoSelmer.Truncation.depth
#check @TavisRudd.Papers.Sym5FanoSelmer.OnePlace.killed
#check @TavisRudd.Papers.Sym5FanoSelmer.OnePlace.zero
#check @TavisRudd.Papers.Sym5FanoSelmer.Reciprocity.tests
#check @TavisRudd.Papers.Sym5FanoSelmer.Reciprocity.exclude
#check @TavisRudd.Papers.Sym5FanoSelmer.RationalFactor.nonzero
#check @TavisRudd.Papers.Sym5FanoSelmer.RationalFactor.isolate
#check @TavisRudd.Papers.Sym5FanoSelmer.CentralOrder.order_two
#check @TavisRudd.Papers.Sym5FanoSelmer.LocalConditions.graphs
#check @TavisRudd.Papers.Sym5FanoSelmer.LocalConditions.laws
#check @TavisRudd.Papers.Sym5FanoSelmer.LocalConditions.assemble
#check @TavisRudd.Papers.Sym5FanoSelmer.AnalyticOrder.order_two
#check @TavisRudd.Papers.Sym5FanoSelmer.Restriction.fixed
#check @TavisRudd.Papers.Sym5FanoSelmer.Restriction.correct
#check @TavisRudd.Papers.Sym5FanoSelmer.Restriction.injective
#check @TavisRudd.Papers.Sym5FanoSelmer.OddTorsion.zero
#check @TavisRudd.Papers.Sym5FanoSelmer.OddTorsion.injective
#check @TavisRudd.Papers.Sym5FanoSelmer.OddTorsion.index_kills
#check @TavisRudd.Papers.Sym5FanoSelmer.TrivialRestriction.kernel
#check @TavisRudd.Papers.Sym5FanoSelmer.PrimitiveCorrection.exists_primitive
#check @TavisRudd.Papers.Sym5FanoSelmer.QuadraticSigns.vanish_of_two_restrictions
#check @TavisRudd.Papers.Sym5FanoSelmer.PrimitiveRestriction.survives
#check @TavisRudd.Papers.Sym5FanoSelmer.PairExtension.extend
#check @TavisRudd.Papers.Sym5FanoSelmer.PairExtension.split
#check @TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.denominator
#check @TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.correction
#check @TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.numerator
#check @TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.sign
#check @TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.weights
#check @TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.rows71
#check @TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.rows971
#check @TavisRudd.Papers.Sym5FanoSelmer.GraphWeights.lifts
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.sub
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.inv
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.add
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.bits
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.velu
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.reciprocal
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.minimal
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.kernelTest
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.linear
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.root_points
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.transport
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.averages
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.target_logs
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.controls
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.onChart
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.full
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.generators
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.constantTerm
#check @TavisRudd.Papers.Sym5FanoSelmer.MarkedPoints.charts
#check @TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive.power
#check @TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive.determinant
#check @TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive.fixed_zero
#check @TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive.no_invariants
#check @TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive.survives
#check @TavisRudd.Papers.Sym5FanoSelmer.FrobeniusFive.restricted
#check @TavisRudd.Papers.Sym5FanoSelmer.Saturation.minor
#check @TavisRudd.Papers.Sym5FanoSelmer.Saturation.Reduction
#check @TavisRudd.Papers.Sym5FanoSelmer.Saturation.residueScalars
#check @TavisRudd.Papers.Sym5FanoSelmer.Saturation.independent
#check @TavisRudd.Papers.Sym5FanoSelmer.Saturation.saturated
#check @TavisRudd.Papers.Sym5FanoSelmer.PrimaryLift.exhaust
#check @TavisRudd.Papers.Sym5FanoSelmer.PrimaryLift.obstruction
#check @TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient.Coordinate
#check @TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient.project
#check @TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient.cancel
#check @TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient.divisible
#check @TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient.same
#check @TavisRudd.Papers.Sym5FanoSelmer.SevenQuotient.count
#check @TavisRudd.Papers.Sym5FanoSelmer.Discrete.killed
#check @TavisRudd.Papers.Sym5FanoSelmer.Discrete.image
#check @TavisRudd.Papers.Sym5FanoSelmer.Discrete.finish
#check @TavisRudd.Papers.Sym5FanoSelmer.Discrete.upper
#check @TavisRudd.Papers.Sym5FanoSelmer.Discrete.quotient
#check @TavisRudd.Papers.Sym5FanoSelmer.LatticeImage.coordinates
#check @TavisRudd.Papers.Sym5FanoSelmer.SevenComparison.indexData
#check @TavisRudd.Papers.Sym5FanoSelmer.SevenComparison.basis_and_quotient
#check @TavisRudd.Papers.Sym5FanoSelmer.GraphProjection.inputs
#check @TavisRudd.Papers.Sym5FanoSelmer.GraphProjection.graphs
#check @TavisRudd.Papers.Sym5FanoSelmer.DetectorDepth.full
#check @TavisRudd.Papers.Sym5FanoSelmer.DirectOrder.order_two
