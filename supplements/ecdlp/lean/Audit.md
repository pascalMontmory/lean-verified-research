# Audit

[Source](Audit.lean) · [Guide](../README.md)

~~~lean
import ECDLP

set_option linter.hashCommand false

#print axioms ExponentEnvelope.gap
#print axioms ExponentEnvelope.unique_min
#print axioms ExponentEnvelope.sqrt12_min
#print axioms ExponentEnvelope.improvement_iff
#print axioms ExponentEnvelope.eventually_below_linear
#print axioms ExponentEnvelope.crossing_min
#print axioms ExponentEnvelope.eventual_exp_comparison
#print axioms ExponentEnvelope.zero_counterexample
#print axioms ExponentEnvelope.log_sum_rate
#print axioms CostTransfer.of_limit
#print axioms CostTransfer.dominated
#print axioms CostTransfer.product
#print axioms CostTransfer.sum
#print axioms CostTransfer.constant
#print axioms CostTransfer.ceil_bound
#print axioms CostTransfer.trace_bound
#print axioms CostTransfer.exp_rate
#print axioms CostTransfer.strict_majorant
#print axioms CostTransfer.same_rate_iff
#print axioms CostTransfer.missing_overhead
#print axioms MeanWorst.mean_le_cap
#print axioms MeanWorst.event_bound
#print axioms MeanWorst.uniform_factor_iff
#print axioms MeanWorst.peak_rate
#print axioms MeanWorst.rare_pair
#print axioms MeanWorst.separation
#print axioms MeanWorst.tail_decay
~~~
