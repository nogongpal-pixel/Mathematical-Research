import LadderBox

/- Inspect the public endpoints, including their hypotheses.
   Replay.lean checks all local declarations and their dependencies. -/
open LadderBox

#check Ordered.four_coefficients
#print axioms Ordered.four_coefficients
#check Ordered.equation_one
#print axioms Ordered.equation_one
#check Ordered.appendix_A3_A6
#print axioms Ordered.appendix_A3_A6
#check BesselFormal.all_loops
#print axioms BesselFormal.all_loops
