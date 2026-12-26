import OrderPair
import SieveProduct
import PeriodMean
import PrefixApply
import QuadraticFamilies
import SuffixIndices
import SuffixCube
import BandTriple
import SuffixDivisor
import SuffixCenter
import RootMultiplicity
import SmallBlock
import AfterChoice
import RankedSieve
import ResidueAverage
import SieveRows
import VariablePrefix
import TailTotals
import StrideFamily
import JointConflict
import JointLabel
import IndexFamily
import SparsePrefix
import SparseThree
import MarkPowers
import SplitRadical
import LayerCover
import TailWeights
import TailForced
import TripleResult
import FourthCount
import EnergyTest
import WeightedAvoid
import GiantCoefficient
import NinePrefix
import DenominatorPower
import TailPrime
import HitPowers
import SameDigits
import SiftPeriods
import PrimitivePrefix
import PairChain
import NarrowSixteen
import NormDigits
import SplitTest
import MixTable
import OverlapTerms
import PhasePair
import ReverseFixed
import SharedFew
import SharedDigits
import TinyDecode
import TinyDigits
import ClearCycle
import ClearRecover
import ReadLimit
import SparseExtent
import CycleSixty
import PowerCross
import PairRay
import GapSupport
import SparseTwo
import SparsePair
import PeriodCube
import CutWidth
import PeriodPlus
import PeriodStrict
import LastUnit
import TileOrder
import TileFour
import TileTriple
import OnesLinear
import LowWord
import TileResult
import PeriodDet
import PeriodEnds
import OnesRange
import OnesLength
import OnesResult
import LastPower
import WindowRuns
import PairWindow
import SplitChoice
import PairIsolate
import SharedShape
import SharedGap
import PairOrder
import OrderTerms
import PeriodWord
import SplitDigits
import GapLift
import BatchBlocks
import BatchSolutions
import TriFurther
import PairLong
import TemplateGaps
import BlockPeriod
import RoughBlocks
import CubicWords
import Smooth
import LocalChecked
import RayResidues
import PolyWords
import SuffixLift
import BalanceWords
import PairMid
import Affine
import SmallSupport
import CardCover
import PairRough
import FourPrimes
import Uniform
import MiddleSquare
import SparseAsymptotics
import TriNext
import Savings
import PairCover
import TriLarge
import ThreePrimes
import PairLarge
import Powerful
import Reduction
import Odd
import PairBound
import Progression
import Triple
import Rays
import Density
import TriFamilies
import Neighbors
import TripleCheck
import TripleFinish

/-! # Check the scope and dependencies of the A067599 results. -/

#check OeisA67599.conjecture
#print axioms OeisA67599.conjecture
#check DecimalFixedPoint.classify
#print axioms DecimalFixedPoint.classify
#check DecimalFixedPoint.pair_iff
#print axioms DecimalFixedPoint.pair_iff
#check DecimalFixedPoint.ten_thousand_digits
#print axioms DecimalFixedPoint.ten_thousand_digits
#check DecimalFixedPoint.repeated_bound
#print axioms DecimalFixedPoint.repeated_bound
#check DecimalFixedPoint.small_multiplicity
#print axioms DecimalFixedPoint.small_multiplicity
#check DecimalFixedPoint.powerful_last
#print axioms DecimalFixedPoint.powerful_last
#check DecimalFixedPoint.no_perfect_power
#print axioms DecimalFixedPoint.no_perfect_power
#check DecimalFixedPoint.powerful_ends_two
#print axioms DecimalFixedPoint.powerful_ends_two
#check DecimalFixedPoint.repeated_digits_le
#print axioms DecimalFixedPoint.repeated_digits_le
#check DecimalFixedPoint.repeated_part_lt
#print axioms DecimalFixedPoint.repeated_part_lt
#check DecimalFixedPoint.repeated_last_lt
#print axioms DecimalFixedPoint.repeated_last_lt
#check DecimalFixedPoint.coprime_repeated_digits
#print axioms DecimalFixedPoint.coprime_repeated_digits
#check DecimalFixedPoint.coprime_repeated_part_lt
#print axioms DecimalFixedPoint.coprime_repeated_part_lt
#check DecimalFixedPoint.append_prime
#print axioms DecimalFixedPoint.append_prime
#check DecimalFixedPoint.last_prime_iff
#print axioms DecimalFixedPoint.last_prime_iff
#check DecimalFixedPoint.prefix_range
#print axioms DecimalFixedPoint.prefix_range
#check DecimalFixedPoint.fixed_not_prime
#print axioms DecimalFixedPoint.fixed_not_prime
#check DecimalFixedPoint.small_or_powerful_prefix
#print axioms DecimalFixedPoint.small_or_powerful_prefix
#check DecimalFixedPoint.Progression.period_bounds
#print axioms DecimalFixedPoint.Progression.period_bounds
#check DecimalFixedPoint.Progression.fits_iff
#print axioms DecimalFixedPoint.Progression.fits_iff
#check DecimalFixedPoint.Progression.fixed_iff
#print axioms DecimalFixedPoint.Progression.fixed_iff
#check DecimalFixedPoint.Progression.composite_advance
#print axioms DecimalFixedPoint.Progression.composite_advance
#check DecimalFixedPoint.three_prefix_lt
#print axioms DecimalFixedPoint.three_prefix_lt
#check DecimalFixedPoint.Triple.first_power
#print axioms DecimalFixedPoint.Triple.first_power
#check DecimalFixedPoint.Triple.two_last_iff
#print axioms DecimalFixedPoint.Triple.two_last_iff
#check DecimalFixedPoint.Rays.first_sieve
#print axioms DecimalFixedPoint.Rays.first_sieve
#check DecimalFixedPoint.Rays.first_count
#print axioms DecimalFixedPoint.Rays.first_count
#check DecimalFixedPoint.Rays.second_sieve
#print axioms DecimalFixedPoint.Rays.second_sieve
#check DecimalFixedPoint.Rays.second_count
#print axioms DecimalFixedPoint.Rays.second_count
#check DecimalFixedPoint.Rays.third_sieve
#print axioms DecimalFixedPoint.Rays.third_sieve
#check DecimalFixedPoint.Rays.third_count
#print axioms DecimalFixedPoint.Rays.third_count
#check DecimalFixedPoint.Rays.third_ray
#print axioms DecimalFixedPoint.Rays.third_ray
#check DecimalFixedPoint.Rays.third_min
#print axioms DecimalFixedPoint.Rays.third_min
#check DecimalFixedPoint.Counting.crossing_exists
#print axioms DecimalFixedPoint.Counting.crossing_exists
#check DecimalFixedPoint.Counting.near_exists
#print axioms DecimalFixedPoint.Counting.near_exists
#check DecimalFixedPoint.Counting.encode_multiple
#print axioms DecimalFixedPoint.Counting.encode_multiple
#check DecimalFixedPoint.Counting.encodable
#print axioms DecimalFixedPoint.Counting.encodable
#check DecimalFixedPoint.fixedCount_le
#print axioms DecimalFixedPoint.fixedCount_le
#check DecimalFixedPoint.fixedCount_isBigO
#print axioms DecimalFixedPoint.fixedCount_isBigO
#check DecimalFixedPoint.density_zero
#print axioms DecimalFixedPoint.density_zero
#check DecimalFixedPoint.Tri.verified
#print axioms DecimalFixedPoint.Tri.verified
#check DecimalFixedPoint.Tri.exhaustive
#print axioms DecimalFixedPoint.Tri.exhaustive
#check DecimalFixedPoint.Tri.size
#print axioms DecimalFixedPoint.Tri.size
#check DecimalFixedPoint.Tri.blocked
#print axioms DecimalFixedPoint.Tri.blocked
#check DecimalFixedPoint.Tri.survivors
#print axioms DecimalFixedPoint.Tri.survivors
#check DecimalFixedPoint.Tri.distinct
#print axioms DecimalFixedPoint.Tri.distinct
#check DecimalFixedPoint.Tri.distinct_live
#print axioms DecimalFixedPoint.Tri.distinct_live
#check DecimalFixedPoint.Tri.constant_factor
#print axioms DecimalFixedPoint.Tri.constant_factor
#check DecimalFixedPoint.Tri.integral_iff
#print axioms DecimalFixedPoint.Tri.integral_iff
#check DecimalFixedPoint.Tri.classify
#print axioms DecimalFixedPoint.Tri.classify
#check DecimalFixedPoint.Tri.exists_iff
#print axioms DecimalFixedPoint.Tri.exists_iff
#check DecimalFixedPoint.Tri.min_width
#print axioms DecimalFixedPoint.Tri.min_width
#check DecimalFixedPoint.ThreeEnd.first
#print axioms DecimalFixedPoint.ThreeEnd.first
#check DecimalFixedPoint.ThreeEnd.middle
#print axioms DecimalFixedPoint.ThreeEnd.middle
#check DecimalFixedPoint.ThreeEnd.last_of_once
#print axioms DecimalFixedPoint.ThreeEnd.last_of_once
#check DecimalFixedPoint.Neighbors.coprime
#print axioms DecimalFixedPoint.Neighbors.coprime
#check DecimalFixedPoint.Neighbors.first
#print axioms DecimalFixedPoint.Neighbors.first
#check DecimalFixedPoint.Neighbors.second
#print axioms DecimalFixedPoint.Neighbors.second
#check DecimalFixedPoint.Tri.checked_neighbors
#print axioms DecimalFixedPoint.Tri.checked_neighbors
#check DecimalFixedPoint.Tri.adjacent
#print axioms DecimalFixedPoint.Tri.adjacent
#check DecimalFixedPoint.Tri.uniform_iff
#print axioms DecimalFixedPoint.Tri.uniform_iff
#check DecimalFixedPoint.Even.checked
#print axioms DecimalFixedPoint.Even.checked
#check DecimalFixedPoint.Even.even_impossible
#print axioms DecimalFixedPoint.Even.even_impossible
#check DecimalFixedPoint.singleton
#print axioms DecimalFixedPoint.singleton
#check DecimalFixedPoint.prime_once
#print axioms DecimalFixedPoint.prime_once
#check DecimalFixedPoint.DecimalFermat.fail37
#print axioms DecimalFixedPoint.DecimalFermat.fail37
#check DecimalFixedPoint.DecimalFermat.fail74
#print axioms DecimalFixedPoint.DecimalFermat.fail74
#check DecimalFixedPoint.pair_large
#print axioms DecimalFixedPoint.pair_large
#check DecimalFixedPoint.three_last
#print axioms DecimalFixedPoint.three_last
#check DecimalFixedPoint.three_iff
#print axioms DecimalFixedPoint.three_iff
#check DecimalFixedPoint.Tri.exceptional
#print axioms DecimalFixedPoint.Tri.exceptional
#check DecimalFixedPoint.Tri.large
#print axioms DecimalFixedPoint.Tri.large
#check DecimalFixedPoint.Tri.min_digits
#print axioms DecimalFixedPoint.Tri.min_digits
#check DecimalFixedPoint.Span.both
#print axioms DecimalFixedPoint.Span.both
#check DecimalFixedPoint.Span.first_clean
#print axioms DecimalFixedPoint.Span.first_clean
#check DecimalFixedPoint.Span.second_clean
#print axioms DecimalFixedPoint.Span.second_clean
#check DecimalFixedPoint.Span.uncovered
#print axioms DecimalFixedPoint.Span.uncovered
#check DecimalFixedPoint.many_saving
#print axioms DecimalFixedPoint.many_saving
#check DecimalFixedPoint.repeated_last_saving
#print axioms DecimalFixedPoint.repeated_last_saving
#check DecimalFixedPoint.Tri.only_five
#print axioms DecimalFixedPoint.Tri.only_five
#check DecimalFixedPoint.Tri.bound_of_tests
#print axioms DecimalFixedPoint.Tri.bound_of_tests
#check DecimalFixedPoint.Sparse.divisors_le
#print axioms DecimalFixedPoint.Sparse.divisors_le
#check DecimalFixedPoint.Sparse.split
#print axioms DecimalFixedPoint.Sparse.split
#check DecimalFixedPoint.Sparse.estimate
#print axioms DecimalFixedPoint.Sparse.estimate
#check DecimalFixedPoint.Sparse.singleton_bound
#print axioms DecimalFixedPoint.Sparse.singleton_bound
#check DecimalFixedPoint.Sparse.uniform_power
#print axioms DecimalFixedPoint.Sparse.uniform_power
#check DecimalFixedPoint.at_most_two
#print axioms DecimalFixedPoint.at_most_two
#check DecimalFixedPoint.at_most_three
#print axioms DecimalFixedPoint.at_most_three
#check DecimalFixedPoint.Middle.encode
#print axioms DecimalFixedPoint.Middle.encode
#check DecimalFixedPoint.Middle.classify
#print axioms DecimalFixedPoint.Middle.classify
#check DecimalFixedPoint.Middle.projection
#print axioms DecimalFixedPoint.Middle.projection
#check DecimalFixedPoint.fifteen_digits
#print axioms DecimalFixedPoint.fifteen_digits
#check DecimalFixedPoint.four_last
#print axioms DecimalFixedPoint.four_last
#check DecimalFixedPoint.Four.exclude_high
#print axioms DecimalFixedPoint.Four.exclude_high
#check DecimalFixedPoint.Four.exclude_two
#print axioms DecimalFixedPoint.Four.exclude_two
#check DecimalFixedPoint.Span.arbitrary_divisors
#print axioms DecimalFixedPoint.Span.arbitrary_divisors
#check DecimalFixedPoint.Span.rough_pair
#print axioms DecimalFixedPoint.Span.rough_pair
#check DecimalFixedPoint.Span.joint_pair
#print axioms DecimalFixedPoint.Span.joint_pair
#check DecimalFixedPoint.small_support
#print axioms DecimalFixedPoint.small_support
#check DecimalFixedPoint.five_of_digit_ne_one
#print axioms DecimalFixedPoint.five_of_digit_ne_one
#check DecimalFixedPoint.Affine.checked
#print axioms DecimalFixedPoint.Affine.checked
#check DecimalFixedPoint.Affine.nonzero
#print axioms DecimalFixedPoint.Affine.nonzero
#check DecimalFixedPoint.Affine.affine_bound
#print axioms DecimalFixedPoint.Affine.affine_bound
#check DecimalFixedPoint.Affine.quadratic
#print axioms DecimalFixedPoint.Affine.quadratic
#check DecimalFixedPoint.Affine.repeated_word
#print axioms DecimalFixedPoint.Affine.repeated_word
#check DecimalFixedPoint.pair_mid
#print axioms DecimalFixedPoint.pair_mid
#check DecimalFixedPoint.Balance.bound
#print axioms DecimalFixedPoint.Balance.bound
#check DecimalFixedPoint.Balance.repeated_words
#print axioms DecimalFixedPoint.Balance.repeated_words
#check DecimalFixedPoint.SuffixLift.recover
#print axioms DecimalFixedPoint.SuffixLift.recover
#check DecimalFixedPoint.PolyTail.no_quotient
#print axioms DecimalFixedPoint.PolyTail.no_quotient
#check DecimalFixedPoint.PolyTail.force
#print axioms DecimalFixedPoint.PolyTail.force
#check DecimalFixedPoint.PolyTail.every_D
#print axioms DecimalFixedPoint.PolyTail.every_D
#check DecimalFixedPoint.PolyTail.quadratic
#print axioms DecimalFixedPoint.PolyTail.quadratic
#check DecimalFixedPoint.PolyTail.words_every_D
#print axioms DecimalFixedPoint.PolyTail.words_every_D
#check DecimalFixedPoint.PolyTail.repeated_words
#print axioms DecimalFixedPoint.PolyTail.repeated_words
#check DecimalFixedPoint.PolyTail.one_thousand
#print axioms DecimalFixedPoint.PolyTail.one_thousand
#check DecimalFixedPoint.Rays.IntegralRay.lift
#print axioms DecimalFixedPoint.Rays.IntegralRay.lift
#check DecimalFixedPoint.Rays.IntegralRay.congruence
#print axioms DecimalFixedPoint.Rays.IntegralRay.congruence
#check DecimalFixedPoint.Rays.first_full
#print axioms DecimalFixedPoint.Rays.first_full
#check DecimalFixedPoint.Rays.second_full
#print axioms DecimalFixedPoint.Rays.second_full
#check DecimalFixedPoint.Rays.third_full
#print axioms DecimalFixedPoint.Rays.third_full
#check DecimalFixedPoint.Rays.second_two
#print axioms DecimalFixedPoint.Rays.second_two
#check DecimalFixedPoint.Rays.first_7
#print axioms DecimalFixedPoint.Rays.first_7
#check DecimalFixedPoint.Rays.first_49
#print axioms DecimalFixedPoint.Rays.first_49
#check DecimalFixedPoint.Rays.first_311
#print axioms DecimalFixedPoint.Rays.first_311
#check DecimalFixedPoint.Rays.second_797
#print axioms DecimalFixedPoint.Rays.second_797
#check DecimalFixedPoint.Rays.third_83339
#print axioms DecimalFixedPoint.Rays.third_83339
#check DecimalFixedPoint.Affine.rescale
#print axioms DecimalFixedPoint.Affine.rescale
#check DecimalFixedPoint.Affine.possible_of_rescaled
#print axioms DecimalFixedPoint.Affine.possible_of_rescaled
#check DecimalFixedPoint.Affine.pass_of_zero
#print axioms DecimalFixedPoint.Affine.pass_of_zero
#check DecimalFixedPoint.Affine.fail_of_digit
#print axioms DecimalFixedPoint.Affine.fail_of_digit
#check DecimalFixedPoint.Affine.sharper
#print axioms DecimalFixedPoint.Affine.sharper
#check DecimalFixedPoint.Affine.last_two_info
#print axioms DecimalFixedPoint.Affine.last_two_info
#check DecimalFixedPoint.Affine.digit_bound
#print axioms DecimalFixedPoint.Affine.digit_bound
#check DecimalFixedPoint.Affine.word_bound
#print axioms DecimalFixedPoint.Affine.word_bound
#check DecimalFixedPoint.Affine.last_two_word
#print axioms DecimalFixedPoint.Affine.last_two_word
#check DecimalFixedPoint.Affine.of_power
#print axioms DecimalFixedPoint.Affine.of_power
#check DecimalFixedPoint.Affine.equal_word
#print axioms DecimalFixedPoint.Affine.equal_word
#check DecimalFixedPoint.Affine.thousand
#print axioms DecimalFixedPoint.Affine.thousand
#check DecimalFixedPoint.Smooth.checked
#print axioms DecimalFixedPoint.Smooth.checked
#check DecimalFixedPoint.Smooth.exclude
#print axioms DecimalFixedPoint.Smooth.exclude
#check DecimalFixedPoint.Smooth.large_factor
#print axioms DecimalFixedPoint.Smooth.large_factor
#check DecimalFixedPoint.smooth_bound
#print axioms DecimalFixedPoint.smooth_bound
#check DecimalFixedPoint.Cubic.impossible
#print axioms DecimalFixedPoint.Cubic.impossible
#check DecimalFixedPoint.Cubic.reject
#print axioms DecimalFixedPoint.Cubic.reject
#check DecimalFixedPoint.PolyTail.affine_forced
#print axioms DecimalFixedPoint.PolyTail.affine_forced
#check DecimalFixedPoint.PolyTail.cubic
#print axioms DecimalFixedPoint.PolyTail.cubic
#check DecimalFixedPoint.PolyTail.cubic_words
#print axioms DecimalFixedPoint.PolyTail.cubic_words
#check DecimalFixedPoint.PolyTail.example_gap
#print axioms DecimalFixedPoint.PolyTail.example_gap
#check DecimalFixedPoint.Rays.many_prime_divisors
#print axioms DecimalFixedPoint.Rays.many_prime_divisors
#check DecimalFixedPoint.Rays.prime_blocks
#print axioms DecimalFixedPoint.Rays.prime_blocks
#check DecimalFixedPoint.Span.rough_blocks
#print axioms DecimalFixedPoint.Span.rough_blocks
#check DecimalFixedPoint.BlockPeriod.length
#print axioms DecimalFixedPoint.BlockPeriod.length
#check DecimalFixedPoint.BlockPeriod.four
#print axioms DecimalFixedPoint.BlockPeriod.four
#check DecimalFixedPoint.TemplateGaps.chord
#print axioms DecimalFixedPoint.TemplateGaps.chord
#check DecimalFixedPoint.TemplateGaps.strictly_above
#print axioms DecimalFixedPoint.TemplateGaps.strictly_above
#check DecimalFixedPoint.TemplateGaps.no_flat_end
#print axioms DecimalFixedPoint.TemplateGaps.no_flat_end
#check DecimalFixedPoint.TemplateGaps.same_value
#print axioms DecimalFixedPoint.TemplateGaps.same_value
#check DecimalFixedPoint.TemplateGaps.next_to_last
#print axioms DecimalFixedPoint.TemplateGaps.next_to_last
#check DecimalFixedPoint.TemplateGaps.last_four
#print axioms DecimalFixedPoint.TemplateGaps.last_four
#check DecimalFixedPoint.TemplateGaps.last_pattern
#print axioms DecimalFixedPoint.TemplateGaps.last_pattern
#check DecimalFixedPoint.pair_long
#print axioms DecimalFixedPoint.pair_long
#check DecimalFixedPoint.Tri.further_digits
#print axioms DecimalFixedPoint.Tri.further_digits
#check DecimalFixedPoint.Batch.origin
#print axioms DecimalFixedPoint.Batch.origin
#check DecimalFixedPoint.Batch.recover
#print axioms DecimalFixedPoint.Batch.recover
#check DecimalFixedPoint.Batch.count
#print axioms DecimalFixedPoint.Batch.count
#check DecimalFixedPoint.Batch.read_prefix
#print axioms DecimalFixedPoint.Batch.read_prefix
#check DecimalFixedPoint.Batch.read_suffix
#print axioms DecimalFixedPoint.Batch.read_suffix
#check DecimalFixedPoint.Batch.split
#print axioms DecimalFixedPoint.Batch.split
#check DecimalFixedPoint.Batch.four_solutions
#print axioms DecimalFixedPoint.Batch.four_solutions
#check DecimalFixedPoint.Batch.five_solutions
#print axioms DecimalFixedPoint.Batch.five_solutions
#check DecimalFixedPoint.Batch.Window.room
#print axioms DecimalFixedPoint.Batch.Window.room
#check DecimalFixedPoint.Batch.Window.walks
#print axioms DecimalFixedPoint.Batch.Window.walks
#check DecimalFixedPoint.Batch.Walk.lower
#print axioms DecimalFixedPoint.Batch.Walk.lower
#check DecimalFixedPoint.Batch.Walk.origin
#print axioms DecimalFixedPoint.Batch.Walk.origin
#check DecimalFixedPoint.Batch.Cut.recover
#print axioms DecimalFixedPoint.Batch.Cut.recover
#check DecimalFixedPoint.Batch.Cut.fourth
#print axioms DecimalFixedPoint.Batch.Cut.fourth
#check DecimalFixedPoint.Batch.Decimal.read
#print axioms DecimalFixedPoint.Batch.Decimal.read
#check DecimalFixedPoint.Batch.Decimal.Split.readout
#print axioms DecimalFixedPoint.Batch.Decimal.Split.readout
#check DecimalFixedPoint.Batch.Decimal.block_solutions
#print axioms DecimalFixedPoint.Batch.Decimal.block_solutions
#check DecimalFixedPoint.Batch.Decimal.total
#print axioms DecimalFixedPoint.Batch.Decimal.total
#check DecimalFixedPoint.Gap.detect
#print axioms DecimalFixedPoint.Gap.detect
#check DecimalFixedPoint.Gap.vanish_power
#print axioms DecimalFixedPoint.Gap.vanish_power
#check DecimalFixedPoint.Gap.different
#print axioms DecimalFixedPoint.Gap.different
#check DecimalFixedPoint.Gap.roots
#print axioms DecimalFixedPoint.Gap.roots
#check DecimalFixedPoint.Gap.bound
#print axioms DecimalFixedPoint.Gap.bound
#check DecimalFixedPoint.Gap.cluster
#print axioms DecimalFixedPoint.Gap.cluster
#check DecimalFixedPoint.Gap.split_bound
#print axioms DecimalFixedPoint.Gap.split_bound
#check DecimalFixedPoint.Affine.split_last
#print axioms DecimalFixedPoint.Affine.split_last
#check DecimalFixedPoint.Affine.Split.limit
#print axioms DecimalFixedPoint.Affine.Split.limit
#check DecimalFixedPoint.Affine.three_digit_bound
#print axioms DecimalFixedPoint.Affine.three_digit_bound
#check DecimalFixedPoint.Affine.three_word_bound
#print axioms DecimalFixedPoint.Affine.three_word_bound
#check DecimalFixedPoint.Progression.order_iff
#print axioms DecimalFixedPoint.Progression.order_iff
#check DecimalFixedPoint.Progression.short
#print axioms DecimalFixedPoint.Progression.short
#check DecimalFixedPoint.Progression.short_gcd
#print axioms DecimalFixedPoint.Progression.short_gcd
#check DecimalFixedPoint.Progression.complement
#print axioms DecimalFixedPoint.Progression.complement
#check DecimalFixedPoint.Progression.at_period
#print axioms DecimalFixedPoint.Progression.at_period
#check DecimalFixedPoint.Progression.period_seven
#print axioms DecimalFixedPoint.Progression.period_seven
#check DecimalFixedPoint.PowerOrder.quadratic
#print axioms DecimalFixedPoint.PowerOrder.quadratic
#check DecimalFixedPoint.PowerOrder.even74
#print axioms DecimalFixedPoint.PowerOrder.even74
#check DecimalFixedPoint.PowerOrder.common
#print axioms DecimalFixedPoint.PowerOrder.common
#check DecimalFixedPoint.PowerOrder.reciprocal
#print axioms DecimalFixedPoint.PowerOrder.reciprocal
#check DecimalFixedPoint.PowerOrder.pair_reciprocal
#print axioms DecimalFixedPoint.PowerOrder.pair_reciprocal
#check DecimalFixedPoint.Shared.offset
#print axioms DecimalFixedPoint.Shared.offset
#check DecimalFixedPoint.Shared.lower
#print axioms DecimalFixedPoint.Shared.lower
#check DecimalFixedPoint.Shared.direct
#print axioms DecimalFixedPoint.Shared.direct
#check DecimalFixedPoint.Shared.distinct_rates
#print axioms DecimalFixedPoint.Shared.distinct_rates
#check DecimalFixedPoint.Shared.equal_rates
#print axioms DecimalFixedPoint.Shared.equal_rates
#check DecimalFixedPoint.Diamond.relation
#print axioms DecimalFixedPoint.Diamond.relation
#check DecimalFixedPoint.Diamond.cross
#print axioms DecimalFixedPoint.Diamond.cross
#check DecimalFixedPoint.Diamond.separate
#print axioms DecimalFixedPoint.Diamond.separate
#check DecimalFixedPoint.Diamond.million
#print axioms DecimalFixedPoint.Diamond.million
#check DecimalFixedPoint.Diamond.long_range
#print axioms DecimalFixedPoint.Diamond.long_range
#check DecimalFixedPoint.Diamond.isolate
#print axioms DecimalFixedPoint.Diamond.isolate
#check DecimalFixedPoint.Diamond.pair_unique
#print axioms DecimalFixedPoint.Diamond.pair_unique
#check DecimalFixedPoint.Affine.split_monic
#print axioms DecimalFixedPoint.Affine.split_monic
#check DecimalFixedPoint.Affine.split_scale
#print axioms DecimalFixedPoint.Affine.split_scale
#check DecimalFixedPoint.Affine.split_interval
#print axioms DecimalFixedPoint.Affine.split_interval
#check DecimalFixedPoint.Affine.split_lengths
#print axioms DecimalFixedPoint.Affine.split_lengths
#check DecimalFixedPoint.Affine.split_or_short
#print axioms DecimalFixedPoint.Affine.split_or_short
#check DecimalFixedPoint.Affine.split_word
#print axioms DecimalFixedPoint.Affine.split_word
#check DecimalFixedPoint.Progression.window_fixed
#print axioms DecimalFixedPoint.Progression.window_fixed
#check DecimalFixedPoint.Progression.pair_window
#print axioms DecimalFixedPoint.Progression.pair_window
#check DecimalFixedPoint.Progression.window_iff
#print axioms DecimalFixedPoint.Progression.window_iff
#check DecimalFixedPoint.Progression.runs_bound
#print axioms DecimalFixedPoint.Progression.runs_bound
#check DecimalFixedPoint.Progression.run_bound
#print axioms DecimalFixedPoint.Progression.run_bound
#check DecimalFixedPoint.Affine.last_height
#print axioms DecimalFixedPoint.Affine.last_height
#check DecimalFixedPoint.Affine.last_split
#print axioms DecimalFixedPoint.Affine.last_split
#check DecimalFixedPoint.Affine.last_power
#print axioms DecimalFixedPoint.Affine.last_power
#check DecimalFixedPoint.Ones.long
#print axioms DecimalFixedPoint.Ones.long
#check DecimalFixedPoint.Ones.cofactor
#print axioms DecimalFixedPoint.Ones.cofactor
#check DecimalFixedPoint.Ones.leading_bound
#print axioms DecimalFixedPoint.Ones.leading_bound
#check DecimalFixedPoint.Ones.prefix_size
#print axioms DecimalFixedPoint.Ones.prefix_size
#check DecimalFixedPoint.Ones.three
#print axioms DecimalFixedPoint.Ones.three
#check DecimalFixedPoint.Ones.many
#print axioms DecimalFixedPoint.Ones.many
#check DecimalFixedPoint.Ones.no_repunit
#print axioms DecimalFixedPoint.Ones.no_repunit
#check DecimalFixedPoint.Ones.no_copies
#print axioms DecimalFixedPoint.Ones.no_copies
#check DecimalFixedPoint.Ones.length_prime
#print axioms DecimalFixedPoint.Ones.length_prime
#check DecimalFixedPoint.Ones.short_lengths
#print axioms DecimalFixedPoint.Ones.short_lengths
#check DecimalFixedPoint.Ones.carry
#print axioms DecimalFixedPoint.Ones.carry
#check DecimalFixedPoint.Ones.master
#print axioms DecimalFixedPoint.Ones.master
#check DecimalFixedPoint.Ones.three_blocks
#print axioms DecimalFixedPoint.Ones.three_blocks
#check DecimalFixedPoint.Ones.bounds
#print axioms DecimalFixedPoint.Ones.bounds
#check DecimalFixedPoint.Ones.early
#print axioms DecimalFixedPoint.Ones.early
#check DecimalFixedPoint.Ones.before_three
#print axioms DecimalFixedPoint.Ones.before_three
#check DecimalFixedPoint.Progression.period_cut
#print axioms DecimalFixedPoint.Progression.period_cut
#check DecimalFixedPoint.Progression.prime_position
#print axioms DecimalFixedPoint.Progression.prime_position
#check DecimalFixedPoint.Progression.regular
#print axioms DecimalFixedPoint.Progression.regular
#check DecimalFixedPoint.Progression.crossing
#print axioms DecimalFixedPoint.Progression.crossing
#check DecimalFixedPoint.Progression.leading
#print axioms DecimalFixedPoint.Progression.leading
#check DecimalFixedPoint.Progression.next_digit
#print axioms DecimalFixedPoint.Progression.next_digit
#check DecimalFixedPoint.Progression.two_jumps
#print axioms DecimalFixedPoint.Progression.two_jumps
#check DecimalFixedPoint.Progression.equal_jumps
#print axioms DecimalFixedPoint.Progression.equal_jumps
#check DecimalFixedPoint.Progression.one_large
#print axioms DecimalFixedPoint.Progression.one_large
#check DecimalFixedPoint.Progression.reference_vanish
#print axioms DecimalFixedPoint.Progression.reference_vanish
#check DecimalFixedPoint.Progression.two_large
#print axioms DecimalFixedPoint.Progression.two_large
#check DecimalFixedPoint.Tiles.no_short_period
#print axioms DecimalFixedPoint.Tiles.no_short_period
#check DecimalFixedPoint.Tiles.not_all_ones
#print axioms DecimalFixedPoint.Tiles.not_all_ones
#check DecimalFixedPoint.Tiles.few_ones
#print axioms DecimalFixedPoint.Tiles.few_ones
#check DecimalFixedPoint.Tiles.read_entry
#print axioms DecimalFixedPoint.Tiles.read_entry
#check DecimalFixedPoint.Tiles.sieve
#print axioms DecimalFixedPoint.Tiles.sieve
#check DecimalFixedPoint.Tiles.impossible
#print axioms DecimalFixedPoint.Tiles.impossible
#check DecimalFixedPoint.LowLast.recover_period
#print axioms DecimalFixedPoint.LowLast.recover_period
#check DecimalFixedPoint.Tiles.recover
#print axioms DecimalFixedPoint.Tiles.recover
#check DecimalFixedPoint.LowLast.offset
#print axioms DecimalFixedPoint.LowLast.offset
#check DecimalFixedPoint.LowLast.identity
#print axioms DecimalFixedPoint.LowLast.identity
#check DecimalFixedPoint.LowLast.quadratic
#print axioms DecimalFixedPoint.LowLast.quadratic
#check DecimalFixedPoint.CodeNorm.bound
#print axioms DecimalFixedPoint.CodeNorm.bound
#check DecimalFixedPoint.CodeNorm.elementary
#print axioms DecimalFixedPoint.CodeNorm.elementary
#check DecimalFixedPoint.LowLast.repeated_prefix
#print axioms DecimalFixedPoint.LowLast.repeated_prefix
#check DecimalFixedPoint.LowLast.last_multiple
#print axioms DecimalFixedPoint.LowLast.last_multiple
#check DecimalFixedPoint.LowLast.two_cases
#print axioms DecimalFixedPoint.LowLast.two_cases
#check DecimalFixedPoint.LowLast.either
#print axioms DecimalFixedPoint.LowLast.either
#check DecimalFixedPoint.LowLast.digits
#print axioms DecimalFixedPoint.LowLast.digits
#check DecimalFixedPoint.LowLast.repunit
#print axioms DecimalFixedPoint.LowLast.repunit
#check DecimalFixedPoint.LowLast.repeated_word
#print axioms DecimalFixedPoint.LowLast.repeated_word
#check DecimalFixedPoint.LowLast.short
#print axioms DecimalFixedPoint.LowLast.short
#check DecimalFixedPoint.Opposite.rounded
#print axioms DecimalFixedPoint.Opposite.rounded
#check DecimalFixedPoint.Opposite.divides
#print axioms DecimalFixedPoint.Opposite.divides
#check DecimalFixedPoint.Opposite.height
#print axioms DecimalFixedPoint.Opposite.height
#check DecimalFixedPoint.Ones.square
#print axioms DecimalFixedPoint.Ones.square
#check DecimalFixedPoint.Ones.inner_prime
#print axioms DecimalFixedPoint.Ones.inner_prime
#check DecimalFixedPoint.Ones.repunit_short
#print axioms DecimalFixedPoint.Ones.repunit_short
#check DecimalFixedPoint.BlockSpan.cover
#print axioms DecimalFixedPoint.BlockSpan.cover
#check DecimalFixedPoint.Ones.edge_bound
#print axioms DecimalFixedPoint.Ones.edge_bound
#check DecimalFixedPoint.Ones.excess
#print axioms DecimalFixedPoint.Ones.excess
#check DecimalFixedPoint.Ones.repunit_excess
#print axioms DecimalFixedPoint.Ones.repunit_excess
#check DecimalFixedPoint.Ones.linear
#print axioms DecimalFixedPoint.Ones.linear
#check DecimalFixedPoint.Ones.repunit_linear
#print axioms DecimalFixedPoint.Ones.repunit_linear
#check DecimalFixedPoint.Progression.suffix_digits
#print axioms DecimalFixedPoint.Progression.suffix_digits
#check DecimalFixedPoint.Triples.Pattern.read
#print axioms DecimalFixedPoint.Triples.Pattern.read
#check DecimalFixedPoint.Triples.Pattern.coprime
#print axioms DecimalFixedPoint.Triples.Pattern.coprime
#check DecimalFixedPoint.Triples.Pattern.exclude
#print axioms DecimalFixedPoint.Triples.Pattern.exclude
#check DecimalFixedPoint.Triples.Pattern.leading
#print axioms DecimalFixedPoint.Triples.Pattern.leading
#check DecimalFixedPoint.Triples.Pattern.capacity
#print axioms DecimalFixedPoint.Triples.Pattern.capacity
#check DecimalFixedPoint.Triples.large_primes
#print axioms DecimalFixedPoint.Triples.large_primes
#check DecimalFixedPoint.Triples.last_budget
#print axioms DecimalFixedPoint.Triples.last_budget
#check DecimalFixedPoint.Triples.Pattern.exponent
#print axioms DecimalFixedPoint.Triples.Pattern.exponent
#check DecimalFixedPoint.Triples.Pattern.options
#print axioms DecimalFixedPoint.Triples.Pattern.options
#check DecimalFixedPoint.Triples.Pattern.mod80
#print axioms DecimalFixedPoint.Triples.Pattern.mod80
#check DecimalFixedPoint.Triples.impossible
#print axioms DecimalFixedPoint.Triples.impossible
#check DecimalFixedPoint.Tiles.no_three
#print axioms DecimalFixedPoint.Tiles.no_three
#check DecimalFixedPoint.Tiles.no_period_le_three
#print axioms DecimalFixedPoint.Tiles.no_period_le_three
#check DecimalFixedPoint.Quads.Pattern.avoid_count
#print axioms DecimalFixedPoint.Quads.Pattern.avoid_count
#check DecimalFixedPoint.Quads.Pattern.large
#print axioms DecimalFixedPoint.Quads.Pattern.large
#check DecimalFixedPoint.Quads.split_sum
#print axioms DecimalFixedPoint.Quads.split_sum
#check DecimalFixedPoint.Quads.Split.force
#print axioms DecimalFixedPoint.Quads.Split.force
#check DecimalFixedPoint.Quads.impossible
#print axioms DecimalFixedPoint.Quads.impossible
#check DecimalFixedPoint.Tiles.no_four
#print axioms DecimalFixedPoint.Tiles.no_four
#check DecimalFixedPoint.Tiles.no_period_le_four
#print axioms DecimalFixedPoint.Tiles.no_period_le_four
#check DecimalFixedPoint.Tiles.Box.bound
#print axioms DecimalFixedPoint.Tiles.Box.bound
#check DecimalFixedPoint.Tiles.no_sparse_turn
#print axioms DecimalFixedPoint.Tiles.no_sparse_turn
#check DecimalFixedPoint.Tiles.rotation_length
#print axioms DecimalFixedPoint.Tiles.rotation_length
#check DecimalFixedPoint.Tiles.all_lengths
#print axioms DecimalFixedPoint.Tiles.all_lengths
#check DecimalFixedPoint.Affine.strip_zeros
#print axioms DecimalFixedPoint.Affine.strip_zeros
#check DecimalFixedPoint.Affine.no_last_value
#print axioms DecimalFixedPoint.Affine.no_last_value
#check DecimalFixedPoint.Affine.last_unit
#print axioms DecimalFixedPoint.Affine.last_unit
#check DecimalFixedPoint.Affine.last_leading
#print axioms DecimalFixedPoint.Affine.last_leading
#check DecimalFixedPoint.Progression.repdigit_cut
#print axioms DecimalFixedPoint.Progression.repdigit_cut
#check DecimalFixedPoint.Progression.repdigit_prime
#print axioms DecimalFixedPoint.Progression.repdigit_prime
#check DecimalFixedPoint.Progression.no_repdigit
#print axioms DecimalFixedPoint.Progression.no_repdigit
#check DecimalFixedPoint.Progression.period_strict
#print axioms DecimalFixedPoint.Progression.period_strict
#check DecimalFixedPoint.ShortPeriod.Data.all_large
#print axioms DecimalFixedPoint.ShortPeriod.Data.all_large
#check DecimalFixedPoint.ShortPeriod.Data.last
#print axioms DecimalFixedPoint.ShortPeriod.Data.last
#check DecimalFixedPoint.ShortPeriod.Data.capacity
#print axioms DecimalFixedPoint.ShortPeriod.Data.capacity
#check DecimalFixedPoint.ShortPeriod.Data.impossible
#print axioms DecimalFixedPoint.ShortPeriod.Data.impossible
#check DecimalFixedPoint.Progression.multiple_large
#print axioms DecimalFixedPoint.Progression.multiple_large
#check DecimalFixedPoint.Progression.period_plus
#print axioms DecimalFixedPoint.Progression.period_plus
#check DecimalFixedPoint.Progression.two_lengths
#print axioms DecimalFixedPoint.Progression.two_lengths
#check DecimalFixedPoint.Progression.cut_width
#print axioms DecimalFixedPoint.Progression.cut_width
#check DecimalFixedPoint.Progression.cut_height
#print axioms DecimalFixedPoint.Progression.cut_height
#check DecimalFixedPoint.Progression.cut_interior
#print axioms DecimalFixedPoint.Progression.cut_interior
#check DecimalFixedPoint.Progression.all_blocks
#print axioms DecimalFixedPoint.Progression.all_blocks
#check DecimalFixedPoint.Sparse.rotation_bound
#print axioms DecimalFixedPoint.Sparse.rotation_bound
#check DecimalFixedPoint.Sparse.three_terms
#print axioms DecimalFixedPoint.Sparse.three_terms
#check DecimalFixedPoint.Progression.gcd_cube
#print axioms DecimalFixedPoint.Progression.gcd_cube
#check DecimalFixedPoint.Progression.period_cube
#print axioms DecimalFixedPoint.Progression.period_cube
#check DecimalFixedPoint.Progression.triple_cube
#print axioms DecimalFixedPoint.Progression.triple_cube
#check DecimalFixedPoint.SparseDigits.two_digits
#print axioms DecimalFixedPoint.SparseDigits.two_digits
#check DecimalFixedPoint.SparseDigits.rotate
#print axioms DecimalFixedPoint.SparseDigits.rotate
#check DecimalFixedPoint.SparseDigits.shape
#print axioms DecimalFixedPoint.SparseDigits.shape
#check DecimalFixedPoint.SparseDigits.trinomial
#print axioms DecimalFixedPoint.SparseDigits.trinomial
#check DecimalFixedPoint.SparseDigits.rounded
#print axioms DecimalFixedPoint.SparseDigits.rounded
#check DecimalFixedPoint.SparseDigits.fixed_bound
#print axioms DecimalFixedPoint.SparseDigits.fixed_bound
#check DecimalFixedPoint.SparseDigits.no_two
#print axioms DecimalFixedPoint.SparseDigits.no_two
#check DecimalFixedPoint.SparseDigits.pair_three
#print axioms DecimalFixedPoint.SparseDigits.pair_three
#check DecimalFixedPoint.Progression.proportional
#print axioms DecimalFixedPoint.Progression.proportional
#check DecimalFixedPoint.Progression.support_gap
#print axioms DecimalFixedPoint.Progression.support_gap
#check DecimalFixedPoint.PowerOrder.binomial_fold
#print axioms DecimalFixedPoint.PowerOrder.binomial_fold
#check DecimalFixedPoint.PowerOrder.binomial_period
#print axioms DecimalFixedPoint.PowerOrder.binomial_period
#check DecimalFixedPoint.PowerOrder.binomial_sum
#print axioms DecimalFixedPoint.PowerOrder.binomial_sum
#check DecimalFixedPoint.PowerOrder.short_sum
#print axioms DecimalFixedPoint.PowerOrder.short_sum
#check DecimalFixedPoint.PowerOrder.fixed_period
#print axioms DecimalFixedPoint.PowerOrder.fixed_period
#check DecimalFixedPoint.PowerOrder.effective
#print axioms DecimalFixedPoint.PowerOrder.effective
#check DecimalFixedPoint.PowerRead.unique
#print axioms DecimalFixedPoint.PowerRead.unique
#check DecimalFixedPoint.PowerOrder.pair_period
#print axioms DecimalFixedPoint.PowerOrder.pair_period
#check DecimalFixedPoint.PowerOrder.pair_separation
#print axioms DecimalFixedPoint.PowerOrder.pair_separation
#check DecimalFixedPoint.PowerOrder.pair_no_two
#print axioms DecimalFixedPoint.PowerOrder.pair_no_two
#check DecimalFixedPoint.PowerOrder.euclidean_shift
#print axioms DecimalFixedPoint.PowerOrder.euclidean_shift
#check DecimalFixedPoint.PowerOrder.quotient_gcd
#print axioms DecimalFixedPoint.PowerOrder.quotient_gcd
#check DecimalFixedPoint.PowerOrder.primitive_shift
#print axioms DecimalFixedPoint.PowerOrder.primitive_shift
#check DecimalFixedPoint.PowerOrder.million_extended
#print axioms DecimalFixedPoint.PowerOrder.million_extended
#check DecimalFixedPoint.ShortCycle.from_lucas
#print axioms DecimalFixedPoint.ShortCycle.from_lucas
#check DecimalFixedPoint.ShortCycle.match_period
#print axioms DecimalFixedPoint.ShortCycle.match_period
#check DecimalFixedPoint.Progression.period_sixty
#print axioms DecimalFixedPoint.Progression.period_sixty
#check DecimalFixedPoint.SparseDigits.rotate_half
#print axioms DecimalFixedPoint.SparseDigits.rotate_half
#check DecimalFixedPoint.SparseDigits.half_bound
#print axioms DecimalFixedPoint.SparseDigits.half_bound
#check DecimalFixedPoint.SparseDigits.pair_half
#print axioms DecimalFixedPoint.SparseDigits.pair_half
#check DecimalFixedPoint.ReadBack.multiple
#print axioms DecimalFixedPoint.ReadBack.multiple
#check DecimalFixedPoint.ReadBack.length
#print axioms DecimalFixedPoint.ReadBack.length
#check DecimalFixedPoint.ReadBack.hidden
#print axioms DecimalFixedPoint.ReadBack.hidden
#check DecimalFixedPoint.Progression.prefix_size
#print axioms DecimalFixedPoint.Progression.prefix_size
#check DecimalFixedPoint.Clear.recover
#print axioms DecimalFixedPoint.Clear.recover
#check DecimalFixedPoint.Clear.honest
#print axioms DecimalFixedPoint.Clear.honest
#check DecimalFixedPoint.Clear.negative
#print axioms DecimalFixedPoint.Clear.negative
#check DecimalFixedPoint.Clear.decode
#print axioms DecimalFixedPoint.Clear.decode
#check DecimalFixedPoint.Clear.word
#print axioms DecimalFixedPoint.Clear.word
#check DecimalFixedPoint.Clear.sixty
#print axioms DecimalFixedPoint.Clear.sixty
#check DecimalFixedPoint.Tri.order_sound
#print axioms DecimalFixedPoint.Tri.order_sound
#check DecimalFixedPoint.Tiny.statistics
#print axioms DecimalFixedPoint.Tiny.statistics
#check DecimalFixedPoint.Tiny.exact_row
#print axioms DecimalFixedPoint.Tiny.exact_row
#check DecimalFixedPoint.Tiny.complete
#print axioms DecimalFixedPoint.Tiny.complete
#check DecimalFixedPoint.Tiny.classified
#print axioms DecimalFixedPoint.Tiny.classified
#check DecimalFixedPoint.Tiny.small_first
#print axioms DecimalFixedPoint.Tiny.small_first
#check DecimalFixedPoint.Tiny.other
#print axioms DecimalFixedPoint.Tiny.other
#check DecimalFixedPoint.Tiny.digits_bound
#print axioms DecimalFixedPoint.Tiny.digits_bound
#check DecimalFixedPoint.Tiny.short_fraction
#print axioms DecimalFixedPoint.Tiny.short_fraction
#check DecimalFixedPoint.Tiny.only_two
#print axioms DecimalFixedPoint.Tiny.only_two
#check DecimalFixedPoint.Shared.collision
#print axioms DecimalFixedPoint.Shared.collision
#check DecimalFixedPoint.Shared.square_form
#print axioms DecimalFixedPoint.Shared.square_form
#check DecimalFixedPoint.Shared.vanish_exact
#print axioms DecimalFixedPoint.Shared.vanish_exact
#check DecimalFixedPoint.Shared.forced_zero
#print axioms DecimalFixedPoint.Shared.forced_zero
#check DecimalFixedPoint.Shared.incompatible
#print axioms DecimalFixedPoint.Shared.incompatible
#check DecimalFixedPoint.Shared.stopping_step
#print axioms DecimalFixedPoint.Shared.stopping_step
#check DecimalFixedPoint.Shared.shared_digits
#print axioms DecimalFixedPoint.Shared.shared_digits
#check DecimalFixedPoint.Shared.reciprocal_line
#print axioms DecimalFixedPoint.Shared.reciprocal_line
#check DecimalFixedPoint.Shared.no_power_line
#print axioms DecimalFixedPoint.Shared.no_power_line
#check DecimalFixedPoint.Shared.line_of_fixed
#print axioms DecimalFixedPoint.Shared.line_of_fixed
#check DecimalFixedPoint.Shared.no_three_powers
#print axioms DecimalFixedPoint.Shared.no_three_powers
#check DecimalFixedPoint.Shared.no_three
#print axioms DecimalFixedPoint.Shared.no_three
#check DecimalFixedPoint.Shared.at_most_two
#print axioms DecimalFixedPoint.Shared.at_most_two
#check DecimalFixedPoint.Reverse.equal_widths
#print axioms DecimalFixedPoint.Reverse.equal_widths
#check DecimalFixedPoint.Reverse.prescribed
#print axioms DecimalFixedPoint.Reverse.prescribed
#check DecimalFixedPoint.Span.first_split
#print axioms DecimalFixedPoint.Span.first_split
#check DecimalFixedPoint.Span.second_split
#print axioms DecimalFixedPoint.Span.second_split
#check DecimalFixedPoint.Span.prime_power_periods
#print axioms DecimalFixedPoint.Span.prime_power_periods
#check DecimalFixedPoint.Overlap.mesh_dvd
#print axioms DecimalFixedPoint.Overlap.mesh_dvd
#check DecimalFixedPoint.Overlap.within
#print axioms DecimalFixedPoint.Overlap.within
#check DecimalFixedPoint.Overlap.product_lcm
#print axioms DecimalFixedPoint.Overlap.product_lcm
#check DecimalFixedPoint.Span.Tenth.table
#print axioms DecimalFixedPoint.Span.Tenth.table
#check DecimalFixedPoint.Span.Tenth.squarefree_and_powers
#print axioms DecimalFixedPoint.Span.Tenth.squarefree_and_powers
#check DecimalFixedPoint.Affine.split_near
#print axioms DecimalFixedPoint.Affine.split_near
#check DecimalFixedPoint.Affine.near_by_length
#print axioms DecimalFixedPoint.Affine.near_by_length
#check DecimalFixedPoint.Affine.Near.distance
#print axioms DecimalFixedPoint.Affine.Near.distance
#check DecimalFixedPoint.Affine.Near.exact_gap
#print axioms DecimalFixedPoint.Affine.Near.exact_gap
#check DecimalFixedPoint.Affine.squareGap_pos
#print axioms DecimalFixedPoint.Affine.squareGap_pos
#check DecimalFixedPoint.Affine.near_word
#print axioms DecimalFixedPoint.Affine.near_word
#check DecimalFixedPoint.Affine.Split.small
#print axioms DecimalFixedPoint.Affine.Split.small
#check DecimalFixedPoint.NormWheel.norm_equation
#print axioms DecimalFixedPoint.NormWheel.norm_equation
#check DecimalFixedPoint.NormWheel.single_root
#print axioms DecimalFixedPoint.NormWheel.single_root
#check DecimalFixedPoint.NormWheel.residue
#print axioms DecimalFixedPoint.NormWheel.residue
#check DecimalFixedPoint.NormWheel.forced_gap
#print axioms DecimalFixedPoint.NormWheel.forced_gap
#check DecimalFixedPoint.NormWheel.separated
#print axioms DecimalFixedPoint.NormWheel.separated
#check DecimalFixedPoint.NormWheel.assigned
#print axioms DecimalFixedPoint.NormWheel.assigned
#check DecimalFixedPoint.NormWheel.last_denominator
#print axioms DecimalFixedPoint.NormWheel.last_denominator
#check DecimalFixedPoint.NormWheel.before_denominator
#print axioms DecimalFixedPoint.NormWheel.before_denominator
#check DecimalFixedPoint.Narrow.check16
#print axioms DecimalFixedPoint.Narrow.check16
#check DecimalFixedPoint.Narrow.sixteen_digits
#print axioms DecimalFixedPoint.Narrow.sixteen_digits
#check DecimalFixedPoint.pair_chain
#print axioms DecimalFixedPoint.pair_chain
#check DecimalFixedPoint.Tiny.chain_bound
#print axioms DecimalFixedPoint.Tiny.chain_bound
#check DecimalFixedPoint.Progression.primitive_start
#print axioms DecimalFixedPoint.Progression.primitive_start
#check DecimalFixedPoint.Progression.coprime_word
#print axioms DecimalFixedPoint.Progression.coprime_word
#check DecimalFixedPoint.Progression.primitive_family
#print axioms DecimalFixedPoint.Progression.primitive_family
#check DecimalFixedPoint.Progression.paired_dvd
#print axioms DecimalFixedPoint.Progression.paired_dvd
#check DecimalFixedPoint.Progression.paired_index
#print axioms DecimalFixedPoint.Progression.paired_index
#check DecimalFixedPoint.Progression.hit_class
#print axioms DecimalFixedPoint.Progression.hit_class
#check DecimalFixedPoint.Progression.short_period_unique
#print axioms DecimalFixedPoint.Progression.short_period_unique
#check DecimalFixedPoint.Progression.paired_threshold
#print axioms DecimalFixedPoint.Progression.paired_threshold
#check DecimalFixedPoint.Progression.common_difference
#print axioms DecimalFixedPoint.Progression.common_difference
#check DecimalFixedPoint.Progression.same_length_coprime
#print axioms DecimalFixedPoint.Progression.same_length_coprime
#check DecimalFixedPoint.Progression.large_parts_coprime
#print axioms DecimalFixedPoint.Progression.large_parts_coprime
#check DecimalFixedPoint.Progression.common_phase
#print axioms DecimalFixedPoint.Progression.common_phase
#check DecimalFixedPoint.Progression.phase_fits
#print axioms DecimalFixedPoint.Progression.phase_fits
#check DecimalFixedPoint.Progression.phase_sieve
#print axioms DecimalFixedPoint.Progression.phase_sieve
#check DecimalFixedPoint.Progression.same_digits
#print axioms DecimalFixedPoint.Progression.same_digits
#check DecimalFixedPoint.Progression.term_hit
#print axioms DecimalFixedPoint.Progression.term_hit
#check DecimalFixedPoint.Progression.hit_power
#print axioms DecimalFixedPoint.Progression.hit_power
#check DecimalFixedPoint.Progression.hit_orbit
#print axioms DecimalFixedPoint.Progression.hit_orbit
#check DecimalFixedPoint.Progression.unique_hit
#print axioms DecimalFixedPoint.Progression.unique_hit
#check DecimalFixedPoint.Progression.join_digits
#print axioms DecimalFixedPoint.Progression.join_digits
#check DecimalFixedPoint.Progression.join_left_cancel
#print axioms DecimalFixedPoint.Progression.join_left_cancel
#check DecimalFixedPoint.Progression.append_ordered
#print axioms DecimalFixedPoint.Progression.append_ordered
#check DecimalFixedPoint.Progression.join_shift
#print axioms DecimalFixedPoint.Progression.join_shift
#check DecimalFixedPoint.Progression.quotient_word
#print axioms DecimalFixedPoint.Progression.quotient_word
#check DecimalFixedPoint.Progression.quotient_fixed_iff
#print axioms DecimalFixedPoint.Progression.quotient_fixed_iff
#check DecimalFixedPoint.Progression.word_width
#print axioms DecimalFixedPoint.Progression.word_width
#check DecimalFixedPoint.Progression.coprime_word_width
#print axioms DecimalFixedPoint.Progression.coprime_word_width
#check DecimalFixedPoint.Progression.tail_width
#print axioms DecimalFixedPoint.Progression.tail_width
#check DecimalFixedPoint.Progression.tail_radical
#print axioms DecimalFixedPoint.Progression.tail_radical
#check DecimalFixedPoint.Progression.squarefree_quotient
#print axioms DecimalFixedPoint.Progression.squarefree_quotient
#check DecimalFixedPoint.Progression.quotient_split
#print axioms DecimalFixedPoint.Progression.quotient_split
#check DecimalFixedPoint.Progression.dominant_prime
#print axioms DecimalFixedPoint.Progression.dominant_prime
#check DecimalFixedPoint.Progression.power_of_order_index
#print axioms DecimalFixedPoint.Progression.power_of_order_index
#check DecimalFixedPoint.Progression.hit_index
#print axioms DecimalFixedPoint.Progression.hit_index
#check DecimalFixedPoint.Progression.hit_stride
#print axioms DecimalFixedPoint.Progression.hit_stride
#check DecimalFixedPoint.Progression.denominator_walk
#print axioms DecimalFixedPoint.Progression.denominator_walk
#check DecimalFixedPoint.Progression.denominator_stride
#print axioms DecimalFixedPoint.Progression.denominator_stride
#check DecimalFixedPoint.Progression.denominator_lift
#print axioms DecimalFixedPoint.Progression.denominator_lift
#check DecimalFixedPoint.Progression.denominator_both
#print axioms DecimalFixedPoint.Progression.denominator_both
#check DecimalFixedPoint.Progression.denominator_always
#print axioms DecimalFixedPoint.Progression.denominator_always
#check DecimalFixedPoint.Progression.prefix_unique
#print axioms DecimalFixedPoint.Progression.prefix_unique
#check DecimalFixedPoint.Progression.composite_local
#print axioms DecimalFixedPoint.Progression.composite_local
#check DecimalFixedPoint.Progression.composite_progression
#print axioms DecimalFixedPoint.Progression.composite_progression
#check DecimalFixedPoint.Progression.nine_prefix
#print axioms DecimalFixedPoint.Progression.nine_prefix
#check DecimalFixedPoint.Progression.shared_lift
#print axioms DecimalFixedPoint.Progression.shared_lift
#check DecimalFixedPoint.Progression.giant_unique
#print axioms DecimalFixedPoint.Progression.giant_unique
#check DecimalFixedPoint.Progression.giant_coefficient
#print axioms DecimalFixedPoint.Progression.giant_coefficient
#check DecimalFixedPoint.Progression.giant_uncancelled
#print axioms DecimalFixedPoint.Progression.giant_uncancelled
#check DecimalFixedPoint.Sieve.period_cost
#print axioms DecimalFixedPoint.Sieve.period_cost
#check DecimalFixedPoint.Sieve.weighted_avoid
#print axioms DecimalFixedPoint.Sieve.weighted_avoid
#check DecimalFixedPoint.Sieve.rough_quotient
#print axioms DecimalFixedPoint.Sieve.rough_quotient
#check DecimalFixedPoint.Sieve.capped_loss
#print axioms DecimalFixedPoint.Sieve.capped_loss
#check DecimalFixedPoint.Sieve.root_loss
#print axioms DecimalFixedPoint.Sieve.root_loss
#check DecimalFixedPoint.Sieve.energy_test
#print axioms DecimalFixedPoint.Sieve.energy_test
#check DecimalFixedPoint.Sieve.fourth_remainder
#print axioms DecimalFixedPoint.Sieve.fourth_remainder
#check DecimalFixedPoint.Sieve.fourth_indicator
#print axioms DecimalFixedPoint.Sieve.fourth_indicator
#check DecimalFixedPoint.Sieve.fourth_count
#print axioms DecimalFixedPoint.Sieve.fourth_count
#check DecimalFixedPoint.Triple.independent
#print axioms DecimalFixedPoint.Triple.independent
#check DecimalFixedPoint.Triple.labels
#print axioms DecimalFixedPoint.Triple.labels
#check DecimalFixedPoint.Triple.mesh_pos
#print axioms DecimalFixedPoint.Triple.mesh_pos
#check DecimalFixedPoint.Triple.mesh_dvd
#print axioms DecimalFixedPoint.Triple.mesh_dvd
#check DecimalFixedPoint.Triple.mesh_le
#print axioms DecimalFixedPoint.Triple.mesh_le
#check DecimalFixedPoint.Triple.charge
#print axioms DecimalFixedPoint.Triple.charge
#check DecimalFixedPoint.Triple.charge_prod
#print axioms DecimalFixedPoint.Triple.charge_prod
#check DecimalFixedPoint.Triple.row_product
#print axioms DecimalFixedPoint.Triple.row_product
#check DecimalFixedPoint.Triple.product_lcm_sq
#print axioms DecimalFixedPoint.Triple.product_lcm_sq
#check DecimalFixedPoint.Progression.tail_carries
#print axioms DecimalFixedPoint.Progression.tail_carries
#check DecimalFixedPoint.Progression.carry_square
#print axioms DecimalFixedPoint.Progression.carry_square
#check DecimalFixedPoint.Progression.fifth_power_lt
#print axioms DecimalFixedPoint.Progression.fifth_power_lt
#check DecimalFixedPoint.Progression.carry_width
#print axioms DecimalFixedPoint.Progression.carry_width
#check DecimalFixedPoint.Progression.carry_roots
#print axioms DecimalFixedPoint.Progression.carry_roots
#check DecimalFixedPoint.Progression.cube_or_fourth
#print axioms DecimalFixedPoint.Progression.cube_or_fourth
#check DecimalFixedPoint.Progression.fourth_root_test
#print axioms DecimalFixedPoint.Progression.fourth_root_test
#check DecimalFixedPoint.Progression.fifth_root_test
#print axioms DecimalFixedPoint.Progression.fifth_root_test
#check DecimalFixedPoint.Progression.unique_small_root
#print axioms DecimalFixedPoint.Progression.unique_small_root
#check DecimalFixedPoint.Progression.forced_root
#print axioms DecimalFixedPoint.Progression.forced_root
#check DecimalFixedPoint.TailWeights.no_inversion
#print axioms DecimalFixedPoint.TailWeights.no_inversion
#check DecimalFixedPoint.TailWeights.rational_ray
#print axioms DecimalFixedPoint.TailWeights.rational_ray
#check DecimalFixedPoint.Span.Classes.layers
#print axioms DecimalFixedPoint.Span.Classes.layers
#check DecimalFixedPoint.Span.layered_progression
#print axioms DecimalFixedPoint.Span.layered_progression
#check DecimalFixedPoint.Span.bounded_layered
#print axioms DecimalFixedPoint.Span.bounded_layered
#check DecimalFixedPoint.Affine.split_radical
#print axioms DecimalFixedPoint.Affine.split_radical
#check DecimalFixedPoint.Marks.inside
#print axioms DecimalFixedPoint.Marks.inside
#check DecimalFixedPoint.Marks.product_lower
#print axioms DecimalFixedPoint.Marks.product_lower
#check DecimalFixedPoint.Marks.length_bound
#print axioms DecimalFixedPoint.Marks.length_bound
#check DecimalFixedPoint.Marks.compress
#print axioms DecimalFixedPoint.Marks.compress
#check DecimalFixedPoint.Marks.power_sum
#print axioms DecimalFixedPoint.Marks.power_sum
#check DecimalFixedPoint.Marks.signed_width
#print axioms DecimalFixedPoint.Marks.signed_width
#check DecimalFixedPoint.Barcode.prefix_dvd
#print axioms DecimalFixedPoint.Barcode.prefix_dvd
#check DecimalFixedPoint.Barcode.no_three
#print axioms DecimalFixedPoint.Barcode.no_three
#check DecimalFixedPoint.Barcode.word_radical
#print axioms DecimalFixedPoint.Barcode.word_radical
#check DecimalFixedPoint.Barcode.excess
#print axioms DecimalFixedPoint.Barcode.excess
#check DecimalFixedPoint.Barcode.no_two
#print axioms DecimalFixedPoint.Barcode.no_two
#check DecimalFixedPoint.Span.choose_digit
#print axioms DecimalFixedPoint.Span.choose_digit
#check DecimalFixedPoint.Span.anchor_periods
#print axioms DecimalFixedPoint.Span.anchor_periods
#check DecimalFixedPoint.Span.avoid_terms
#print axioms DecimalFixedPoint.Span.avoid_terms
#check DecimalFixedPoint.Span.old_indices
#print axioms DecimalFixedPoint.Span.old_indices
#check DecimalFixedPoint.Span.coprime_set
#print axioms DecimalFixedPoint.Span.coprime_set
#check DecimalFixedPoint.Sieve.joint_mass
#print axioms DecimalFixedPoint.Sieve.joint_mass
#check DecimalFixedPoint.Sieve.label_loss
#print axioms DecimalFixedPoint.Sieve.label_loss
#check DecimalFixedPoint.Progression.common_integer
#print axioms DecimalFixedPoint.Progression.common_integer
#check DecimalFixedPoint.Progression.joint_row
#print axioms DecimalFixedPoint.Progression.joint_row
#check DecimalFixedPoint.Progression.unique_conflict
#print axioms DecimalFixedPoint.Progression.unique_conflict
#check DecimalFixedPoint.Span.stride_eliminate
#print axioms DecimalFixedPoint.Span.stride_eliminate
#check DecimalFixedPoint.Span.stride_gcd
#print axioms DecimalFixedPoint.Span.stride_gcd
#check DecimalFixedPoint.Span.smooth_clean
#print axioms DecimalFixedPoint.Span.smooth_clean
#check DecimalFixedPoint.Span.stride_family
#print axioms DecimalFixedPoint.Span.stride_family
#check DecimalFixedPoint.Span.stride_block
#print axioms DecimalFixedPoint.Span.stride_block
#check DecimalFixedPoint.Gap.low_cluster
#print axioms DecimalFixedPoint.Gap.low_cluster
#check DecimalFixedPoint.Gap.binary_cluster
#print axioms DecimalFixedPoint.Gap.binary_cluster
#check DecimalFixedPoint.Gap.binary_product
#print axioms DecimalFixedPoint.Gap.binary_product
#check DecimalFixedPoint.Gap.cyclic_cost
#print axioms DecimalFixedPoint.Gap.cyclic_cost
#check DecimalFixedPoint.Gap.half_row
#print axioms DecimalFixedPoint.Gap.half_row
#check DecimalFixedPoint.Gap.interval_totals
#print axioms DecimalFixedPoint.Gap.interval_totals
#check DecimalFixedPoint.Progression.variable_prefix
#print axioms DecimalFixedPoint.Progression.variable_prefix
#check DecimalFixedPoint.Sieve.row_exceptions
#print axioms DecimalFixedPoint.Sieve.row_exceptions
#check DecimalFixedPoint.Sieve.progression_mean
#print axioms DecimalFixedPoint.Sieve.progression_mean
#check DecimalFixedPoint.Sieve.correction_mean
#print axioms DecimalFixedPoint.Sieve.correction_mean
#check DecimalFixedPoint.Sieve.dual_gram
#print axioms DecimalFixedPoint.Sieve.dual_gram
#check DecimalFixedPoint.Sieve.geometric_spacing
#print axioms DecimalFixedPoint.Sieve.geometric_spacing
#check DecimalFixedPoint.Sieve.ranked_sieve
#print axioms DecimalFixedPoint.Sieve.ranked_sieve
#check DecimalFixedPoint.Sieve.after_choice
#print axioms DecimalFixedPoint.Sieve.after_choice
#check DecimalFixedPoint.Progression.prefix_quadratic
#print axioms DecimalFixedPoint.Progression.prefix_quadratic
#check DecimalFixedPoint.Progression.small_block_test
#print axioms DecimalFixedPoint.Progression.small_block_test
#check DecimalFixedPoint.Progression.small_block_unique
#print axioms DecimalFixedPoint.Progression.small_block_unique
#check DecimalFixedPoint.Sieve.choices_cap
#print axioms DecimalFixedPoint.Sieve.choices_cap
#check DecimalFixedPoint.Sieve.root_moment
#print axioms DecimalFixedPoint.Sieve.root_moment
#check DecimalFixedPoint.Sieve.trim_choices
#print axioms DecimalFixedPoint.Sieve.trim_choices
#check DecimalFixedPoint.Fiber.from_center
#print axioms DecimalFixedPoint.Fiber.from_center
#check DecimalFixedPoint.Fiber.to_direction
#print axioms DecimalFixedPoint.Fiber.to_direction
#check DecimalFixedPoint.Fiber.fiber_center
#print axioms DecimalFixedPoint.Fiber.fiber_center
#check DecimalFixedPoint.Fiber.product_cost
#print axioms DecimalFixedPoint.Fiber.product_cost
#check DecimalFixedPoint.Fiber.short_divisor
#print axioms DecimalFixedPoint.Fiber.short_divisor
#check DecimalFixedPoint.Fiber.five_cost
#print axioms DecimalFixedPoint.Fiber.five_cost
#check DecimalFixedPoint.Fiber.line_div
#print axioms DecimalFixedPoint.Fiber.line_div
#check DecimalFixedPoint.Fiber.line_height
#print axioms DecimalFixedPoint.Fiber.line_height
#check DecimalFixedPoint.Fiber.line_cube
#print axioms DecimalFixedPoint.Fiber.line_cube
#check DecimalFixedPoint.Fiber.large_pair
#print axioms DecimalFixedPoint.Fiber.large_pair
#check DecimalFixedPoint.Fiber.extend_pair
#print axioms DecimalFixedPoint.Fiber.extend_pair
#check DecimalFixedPoint.Fiber.small_quadratic
#print axioms DecimalFixedPoint.Fiber.small_quadratic
#check DecimalFixedPoint.Fiber.repeated_forced
#print axioms DecimalFixedPoint.Fiber.repeated_forced
#check DecimalFixedPoint.Fiber.index_det
#print axioms DecimalFixedPoint.Fiber.index_det
#check DecimalFixedPoint.Fiber.interpolation_det
#print axioms DecimalFixedPoint.Fiber.interpolation_det
#check DecimalFixedPoint.Fiber.digit_residue
#print axioms DecimalFixedPoint.Fiber.digit_residue
#check DecimalFixedPoint.Fiber.partial_zero
#print axioms DecimalFixedPoint.Fiber.partial_zero
#check DecimalFixedPoint.Fiber.two_projections
#print axioms DecimalFixedPoint.Fiber.two_projections
#check DecimalFixedPoint.Fiber.index_divisor
#print axioms DecimalFixedPoint.Fiber.index_divisor
#check DecimalFixedPoint.DecimalLift.decimal_lift
#print axioms DecimalFixedPoint.DecimalLift.decimal_lift
#check DecimalFixedPoint.DecimalLift.norm_lift
#print axioms DecimalFixedPoint.DecimalLift.norm_lift
#check DecimalFixedPoint.DecimalLift.scalar_lift
#print axioms DecimalFixedPoint.DecimalLift.scalar_lift
#check DecimalFixedPoint.DecimalLift.part_dvd
#print axioms DecimalFixedPoint.DecimalLift.part_dvd
#check DecimalFixedPoint.DecimalLift.fourth_part
#print axioms DecimalFixedPoint.DecimalLift.fourth_part
#check DecimalFixedPoint.DecimalLift.family37
#print axioms DecimalFixedPoint.DecimalLift.family37
#check DecimalFixedPoint.DecimalLift.family74
#print axioms DecimalFixedPoint.DecimalLift.family74
#check DecimalFixedPoint.DecimalLift.neighbors
#print axioms DecimalFixedPoint.DecimalLift.neighbors
#check DecimalFixedPoint.DecimalLift.quadratic_split
#print axioms DecimalFixedPoint.DecimalLift.quadratic_split
#check DecimalFixedPoint.DecimalLift.prime_split
#print axioms DecimalFixedPoint.DecimalLift.prime_split
#check DecimalFixedPoint.DecimalLift.norm_neighbor
#print axioms DecimalFixedPoint.DecimalLift.norm_neighbor
#check DecimalFixedPoint.DecimalLift.quadratic_bound
#print axioms DecimalFixedPoint.DecimalLift.quadratic_bound
#check DecimalFixedPoint.DecimalLift.Witness.bound
#print axioms DecimalFixedPoint.DecimalLift.Witness.bound
#check DecimalFixedPoint.DecimalLift.seed37even
#print axioms DecimalFixedPoint.DecimalLift.seed37even
#check DecimalFixedPoint.DecimalLift.seed37odd
#print axioms DecimalFixedPoint.DecimalLift.seed37odd
#check DecimalFixedPoint.DecimalLift.seed74even
#print axioms DecimalFixedPoint.DecimalLift.seed74even
#check DecimalFixedPoint.DecimalLift.seed74odd
#print axioms DecimalFixedPoint.DecimalLift.seed74odd
#check DecimalFixedPoint.DecimalLift.bound37even
#print axioms DecimalFixedPoint.DecimalLift.bound37even
#check DecimalFixedPoint.DecimalLift.bound37odd
#print axioms DecimalFixedPoint.DecimalLift.bound37odd
#check DecimalFixedPoint.DecimalLift.bound74even
#print axioms DecimalFixedPoint.DecimalLift.bound74even
#check DecimalFixedPoint.DecimalLift.bound74odd
#print axioms DecimalFixedPoint.DecimalLift.bound74odd
#check DecimalFixedPoint.Period.disc
#print axioms DecimalFixedPoint.Period.disc
#check DecimalFixedPoint.Period.C_prime
#print axioms DecimalFixedPoint.Period.C_prime
#check DecimalFixedPoint.Period.divides
#print axioms DecimalFixedPoint.Period.divides
#check DecimalFixedPoint.Period.rep_eq_one
#print axioms DecimalFixedPoint.Period.rep_eq_one
#check DecimalFixedPoint.Period.denom_three
#print axioms DecimalFixedPoint.Period.denom_three
#check DecimalFixedPoint.Period.large_order
#print axioms DecimalFixedPoint.Period.large_order
#check DecimalFixedPoint.Period.larger
#print axioms DecimalFixedPoint.Period.larger
#check DecimalFixedPoint.Period.disc_square
#print axioms DecimalFixedPoint.Period.disc_square
#check DecimalFixedPoint.Period.denom_pos
#print axioms DecimalFixedPoint.Period.denom_pos
#check DecimalFixedPoint.Period.root_disc
#print axioms DecimalFixedPoint.Period.root_disc
#check DecimalFixedPoint.Period.unit_small
#print axioms DecimalFixedPoint.Period.unit_small
#check DecimalFixedPoint.Period.unit_root
#print axioms DecimalFixedPoint.Period.unit_root
#check DecimalFixedPoint.Period.class_fits
#print axioms DecimalFixedPoint.Period.class_fits
#check DecimalFixedPoint.Period.linear
#print axioms DecimalFixedPoint.Period.linear
#check DecimalFixedPoint.Period.lift_period
#print axioms DecimalFixedPoint.Period.lift_period
#check DecimalFixedPoint.Period.joint_period
#print axioms DecimalFixedPoint.Period.joint_period
#check DecimalFixedPoint.Period.quotient_step
#print axioms DecimalFixedPoint.Period.quotient_step
#check DecimalFixedPoint.Period.forbidden_lift
#print axioms DecimalFixedPoint.Period.forbidden_lift
#check DecimalFixedPoint.Period.plus_one
#print axioms DecimalFixedPoint.Period.plus_one
#check DecimalFixedPoint.Period.auto_part
#print axioms DecimalFixedPoint.Period.auto_part
#check DecimalFixedPoint.Period.combine
#print axioms DecimalFixedPoint.Period.combine
#check DecimalFixedPoint.Period.step_bound
#print axioms DecimalFixedPoint.Period.step_bound
#check DecimalFixedPoint.Period.symbol_root
#print axioms DecimalFixedPoint.Period.symbol_root
#check DecimalFixedPoint.Period.prefix_progression
#print axioms DecimalFixedPoint.Period.prefix_progression
#check DecimalFixedPoint.Period.one_class
#print axioms DecimalFixedPoint.Period.one_class
#check DecimalFixedPoint.Period.class_error
#print axioms DecimalFixedPoint.Period.class_error
#check DecimalFixedPoint.Period.hit_mean
#print axioms DecimalFixedPoint.Period.hit_mean
#check DecimalFixedPoint.Period.sum_error
#print axioms DecimalFixedPoint.Period.sum_error
#check DecimalFixedPoint.Sieve.error_product
#print axioms DecimalFixedPoint.Sieve.error_product
#check DecimalFixedPoint.Sieve.signed_lower
#print axioms DecimalFixedPoint.Sieve.signed_lower
#check DecimalFixedPoint.Sieve.model_gain
#print axioms DecimalFixedPoint.Sieve.model_gain
#check DecimalFixedPoint.Span.offset_dvd
#print axioms DecimalFixedPoint.Span.offset_dvd
#check DecimalFixedPoint.Span.move_periods
#print axioms DecimalFixedPoint.Span.move_periods
#check DecimalFixedPoint.Span.select_support
#print axioms DecimalFixedPoint.Span.select_support
#check DecimalFixedPoint.Span.Support.narrow
#print axioms DecimalFixedPoint.Span.Support.narrow
#check DecimalFixedPoint.Span.Support.count
#print axioms DecimalFixedPoint.Span.Support.count
#check DecimalFixedPoint.Span.Support.large
#print axioms DecimalFixedPoint.Span.Support.large
#check DecimalFixedPoint.Span.first_narrow
#print axioms DecimalFixedPoint.Span.first_narrow
#check DecimalFixedPoint.Span.second_narrow
#print axioms DecimalFixedPoint.Span.second_narrow
