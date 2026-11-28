import TwinFreeLFunctions

/-!
# Reproducible Axiom Audit

Run `lake env lean VerifyAxioms.lean` from the `lean/` directory to verify that every
major theorem in `TwinFreeLFunctions` depends strictly on Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms TwinFreeLFunctions.exists_twin_free_weighting
#print axioms TwinFreeLFunctions.exists_twin_free_weighting_unweighted
#print axioms TwinFreeLFunctions.exists_twin_free_weighting_core
#print axioms TwinFreeLFunctions.prime_gap_preservation_full
#print axioms TwinFreeLFunctions.twinFreeWeight_no_twins
#print axioms TwinFreeLFunctions.twinFreeWeight_eq_one_of_not_prime_not_dvd_three
#print axioms TwinFreeLFunctions.online_prefix_balancing
#print axioms TwinFreeLFunctions.mcdiarmid_fin
#print axioms TwinFreeLFunctions.linear_test_prefix_bound
#print axioms TwinFreeLFunctions.linear_test_rpow_bound
#print axioms TwinFreeLFunctions.differentiableOn_logRatioSeries
#print axioms TwinFreeLFunctions.hasProd_modifiedLFunction
#print axioms TwinFreeLFunctions.hasProd_modifiedRiemannZeta
#print axioms TwinFreeLFunctions.meromorphicOrderAt_modifiedLFunction
#print axioms TwinFreeLFunctions.exists_universal_coins_for_constellations
