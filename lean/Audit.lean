import Shifts

-- Public conclusions and all their assumptions
#check Shifts.two_bilateral_shifts
#check Shifts.shiftSeparation
#check Shifts.prescribed_shift
#check Shifts.exists_shift_pair
#check Shifts.multiplicity_descent
#check Shifts.weaklyClosed_separation
#check Shifts.weaklyClosed_separation_unconditional
#check Shifts.phaseB6_countable
#check Shifts.simpleShift_iff_rank_one
#check Shifts.adjoint_op

-- The exact meanings of the hypotheses and conclusions
#print Shifts.ShiftSeparation
#print Shifts.SimpleShift
#print Shifts.FourierGenerator
#print Shifts.InfiniteShift
#print Shifts.Wold.IsBilateralWith
#print Shifts.ampShift
#print Shifts.pairAlg
#print Shifts.generated
#print Shifts.orbit
#print Shifts.TransitiveAt
#print Shifts.coeff
#print Shifts.wotClosure
#print Shifts.ExactOrder
#print Shifts.B3.words
#print Shifts.B3.CommonWitness

-- Kernel dependencies of the public theorems
#print axioms Shifts.phaseB5Descent_unconditional
#print axioms Shifts.phaseB4TupleConstantRange_of_finite_coeffBase
#print axioms Shifts.phaseB6_countable
#print axioms Shifts.multiplicity_descent
#print axioms Shifts.simpleShift_iff_rank_one
#print axioms Shifts.prescribed_shift
#print axioms Shifts.shiftSeparation
#print axioms Shifts.exists_simple_shift
#print axioms Shifts.exists_shift_pair
#print axioms Shifts.weaklyClosed_separation
#print axioms Shifts.weaklyClosed_separation_unconditional
#print axioms Shifts.two_bilateral_shifts

-- The exact corollaries, the operator topologies, and the actual generated algebra
#check Shifts.fixed_shift_threshold
#check Shifts.rosenthal_prescribed_bilateral
#check Shifts.ExactOrder.consequences
#check Shifts.wot_eq_sot
#print Shifts.sotClosure
#print Shifts.wotAlgebra
#print axioms Shifts.shift_is_normal
#print axioms Shifts.transitive_one_no_common_closed_invariant
#print axioms Shifts.rosenthal_prescribed_bilateral
#print axioms Shifts.fixed_shift_threshold
