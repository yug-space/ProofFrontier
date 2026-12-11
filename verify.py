"""Recheck the Lean declarations in this directory and audit their printed axioms."""

import argparse
from functools import cache
import os
from pathlib import Path
import re
import subprocess
import sys

from TierA.FlagCertificates import replay_modules
import tempfile


ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CORE = {
    "TierA/BalancedCutArithmetic.lean": [
        "BalancedCutArithmetic.collision_bound", "BalancedCutArithmetic.sparse_threshold",
    ],
    "A262922/SlopeCertificate.lean": [
        "A262922.PositiveSlope.finite_obstruction", "A262922.PositiveSlope.no_integral_trace",
    ],
    "SequenceLemmas/A177356.lean": ["A177356.prescribed_first_zero"],
    "SequenceLemmas/A262922.lean": [
        "A262922.drop_in_four", "A262922.no_period_one", "A262922.four_term_formula",
    ],
    "RumorReduction.lean": ["RumorReduction.diagonal_reduction"],
    "TierA/SparseCut.lean": ["SparseCut.at_most_54_edges"],
}
FLAGS = {
    **replay_modules.AUDITS,
    "TierA/FlagHistogram.lean": [
        "FlagHistogram.index_iso",
        "FlagHistogram.counts_mass",
        "FlagHistogram.counts_nonempty",
        "FlagHistogram.eval_samples",
        "FlagHistogram.cut_of_local_rows",
    ],
    "TierA/FlagRootRows.lean": [
        "FlagRootRows.Recipe.valid",
    ],
    "TierA/FlagRange.lean": [
        "FlagRange.cut_of_row_identities",
    ],
    "TierA/Flag77Graph.lean": ["Flag77Graph.cut_of_77_edges"],
    "TierA/Erdos23Continuation.lean": [
        "Erdos23Maximal.cut_at_most_77", "Erdos23Maximal.n5_of_residual_from_78",
    ],
    "TierA/FlagRootTransport.lean": [
        "FlagRoots.sum_induced_roots",
        "FlagRoots.sum_iso_roots",
    ],
    "TierA/FlagEdgeRows.lean": [
        "FlagEdgeRows.edgeScale_eq",
    ],
    "TierA/FlagFixedHistogram.lean": [
        "FlagFixedHistogram.induced_edges_total",
        "FlagFixedHistogram.evaluation_zero",
    ],
    "TierA/FlagFixedOne.lean": [
        "FlagFixedOne.rootedSum_eq",
        "FlagFixedOne.coefficient_eq",
    ],
    "TierA/FlagFixedIdentity.lean": [
        "FlagFixedOne.coefficient_eq_fixed",
        "FlagFixedOne.fixed_eq_rootedSum",
    ],
    "TierA/FlagCutThree.lean": [
        "FlagCutThree.coefficient_eq",
    ],
    "TierA/FlagMomentOneSemantics.lean": [
        "FlagMomentOne.total_nonpositive",
        "FlagMomentOne.atlasScore_eq",
    ],
    "TierA/FlagMomentOne.lean": [
        "FlagMomentOne.row386_satisfied",
        "FlagMomentOne.row519_satisfied",
    ],
    "TierA/FlagTupleEnum.lean": [
        "FlagTupleEnum.sum_embeddings",
        "FlagTupleEnum.sum_validRoots",
    ],
    "TierA/FlagCertificates/Replay/Reduced77.lean": [
        "FlagDual.Reduced77.valid",
    ],
    "TierA/FiniteFlagAtlas.lean": [
        "FiniteFlagAtlas.representative_index_eq",
        "FiniteFlagAtlas.representative_cliqueFree",
        "FiniteFlagAtlas.classify_seven",
        "FiniteFlagAtlas.unique_induced_class",
        "FiniteFlagAtlas.sampleIndex_iso",
    ],
    "TierA/FiniteFlagSampling.lean": [
        "FiniteFlagSampling.jointFlagTotal_eq",
        "FiniteFlagSampling.integer_matrix_row_nonpositive",
        "FiniteFlagSampling.psd_matrix_row_nonpositive",
        "FiniteFlagSampling.cut_row_nonpositive",
        "FiniteFlagSampling.fixed_edge_row_zero",
        "FiniteFlagSampling.sampledEdges_total",
        "FiniteFlagSampling.edge_scale_60",
        "FiniteFlagSampling.sample_rooted_support",
        "FiniteFlagSampling.sampled_flag_product",
        "FiniteFlagSampling.psd_row_nonpositive",
        "FiniteFlagSampling.integer_row_nonpositive",
    ],
    "TierA/FlagCutPolicy.lean": [
        "FlagCutPolicy.rational_policy_bound",
        "FlagCutPolicy.weighted_policy_bound",
        "FlagCutPolicy.policy_bound",
    ],
    "TierA/FlagPolicySampling.lean": [
        "FlagCutPolicy.losses_of_no_bipartite_cut",
        "FlagPolicySampling.sampled_policy_le_zero",
    ],
}
MATHLIB = {
    "TierA/Erdos23Cubelike.lean": [
        "Erdos23Cubelike.eigenvalue_eq_twice_generators", "Erdos23Cubelike.small_character",
        "Erdos23Cubelike.cut_of_small_eigenvalue",
    ],
    "TierA/Erdos23ThreeRootRetention.lean": ["Erdos23ThreeRootRetention.one_gain_negative"],
    "A262922/ProportionalReset.lean": [
        "A262922.proportional_of_eventually_constant", "A262922.denominator_dvd_after_ordinary_steps",
        "A262922.quasiperiodic_bounds_of_zero_slope", "A262922.reset_free_has_periodic_gcd_word",
        "OMA.R_oeis_a262922_R2.main", "A262922.positive_tail_has_fractional_slope",
    ],
    "TierA/Erdos23Search/Sharpness.lean": [
        "Erdos23Sharpness.sharp",
    ],
    "TierA/BalancedCutAveraging.lean": [
        "BalancedCutAveraging.cut_of_correlation_bound", "BalancedCutAveraging.cut_of_correlations",
    ],
    "TierA/BalancedCutSampling.lean": [
        "BalancedCutSampling.edge_collision_bound", "BalancedCutSampling.uniform_profile_count",
        "BalancedCutSampling.edge_correlation",
    ],
    "TierA/BalancedCutGraph.lean": [
        "BalancedCutGraph.at_most_74_edges", "BalancedCutGraph.at_most_75_of_degree_le_eleven",
    ],
    "TierA/BalancedCutMixture.lean": ["BalancedCutMixture.at_most_76_of_degree_le_eleven"],
    "TierA/Erdos23ThreeColour.lean": [
        "Erdos23ThreeColour.cut_of_three_colour_off_vertex", "Erdos23ThreeColour.cut_of_degree",
        "Erdos23ThreeColour.cut_at_most_84",
    ],
    "TierA/Erdos23Search/ExtensionGraph.lean": ["Erdos23Extensions.exists_bipartite_of_induced_core"],
    "TierA/Erdos23Search/Extensions.lean": [
        "Erdos23Extensions.rowMask_matches_graph6", "Erdos23Extensions.independent_covered",
        "Erdos23Extensions.two_vertex_extensions",
    ],
    "TierA/DenseCut.lean": ["DenseCut.at_least_123"],
    "TierA/SmallPlanes/WeightEnumerator.lean": ["SmallPlanes.WeightEnumerator.weight_nineteen"],
    "TierA/Erdos23Reduction.lean": [
        "Erdos23Reduction.from_dense_and_sparse", "Erdos23FiveCycle.of_vertex_deletion_hom",
        "Erdos23TwoVertex.arithmetic_certificate", "Erdos23TwoVertex.of_two_vertex_deletion_hom",
        "Erdos23TwoVertex.from_resistant_case",
        "Erdos23Catalogue.catalogue_edge_counts", "Erdos23Catalogue.from_dense_and_census",
        "Erdos23Maximal.n5_of_residual", "Erdos23Maximal.n5_of_residual_from_75",
        "Erdos23Maximal.cut_at_most_76", "Erdos23Maximal.n5_of_residual_from_77",
        "Erdos23Neighborhood.cut_of_degree_ge_fourteen",
        "Erdos23HighDegree.cut_of_max_degree_ge_twelve",
        "Erdos23LowDegree.cut_of_at_least_117_edges",
        "Erdos23LowDegree.E23Indep.cut_of_independent15",
    ],
    "SequenceLemmas/RumorPeriodic.lean": [
        "RumorPeriodic.affine_of_periodic", "RumorPeriodic.periodic_digits_force_zero",
        "RumorPeriodic.eventually_zero_of_rational_sum", "OMA.R_oeis_a177356_R4.main",
    ],
    "A307804/A307804.lean": ["OMA.S_oeis_a307804.main"],
    "A215594/A215594.lean": ["OMA.S_oeis_a215594.main"],
    "A269304/A269304.lean": [
        "OMA.S_oeis_a269304.five_parents", "OMA.S_oeis_a269304.dyadic_orbits",
        "OMA.S_oeis_a269304.published_example_tail", "OMA.S_oeis_a269304.linear_predecessors",
        "OMA.R_oeis_a269304_R3.main",
    ],
    "TierA/Targets.lean": [
        "TierATargets.almostLinearDegree_of_largeFamilyPacking",
        "TierATargets.izhboldin_of_diagonal_forms",
        "TierATargets.TreeDichotomy.from_leaf_and_bare_path_packing",
        "TierATargets.LeafMatching.match_remaining_leaves",
        "TierATargets.OutdegreePreparation.repair_outdegrees",
        "TierATargets.from_core_preparation_and_bare_path_packing",
        "TierATargets.UndirectedCorePacking.orient_with_estimates",
        "TierATargets.from_undirected_core_and_bare_path_packing",
    ],
    "TierA/SmallPlanes/SmallPlanes.lean": [
        "SmallPlanes.leq_eleven_except_ten", "SmallPlanes.order_ten_even_support",
        "SmallPlanes.order_ten_minimum_blocking", "SmallPlanes.binary_even_weight_bound",
    ],
    "TierA/IzhboldinTower.lean": [
        "IzhboldinTower.initialEssentialForm", "IzhboldinTower.from_quadric_inputs",
        "IzhboldinPreservation.clifford_index_preserved", "IzhboldinTower.from_anisotropy_and_pfister",
        "IzhboldinAlternative.octonion_composition", "IzhboldinAlternative.double_normalization",
        "IzhboldinAlternative.pure_frame", "IzhboldinAlternative.preserves_non_pfister",
        "IzhboldinAlternative.from_anisotropy_and_pure_frame",
    ],
    "TierA/Green65/Green65.lean": ["Green65.green_65.variants.prime_minus_one"],
}


@cache
def local_dependencies(relative):
    # These modules are checked in the pinned Mathlib project, outside its Lake targets.
    imports = re.findall(r"^import (TierA(?:\.\w+)+)\s*$", (ROOT / relative).read_text(), re.MULTILINE)
    direct = [name.replace(".", "/") + ".lean" for name in imports]
    if relative == "A262922/ProportionalReset.lean":
        direct.append("A262922/SlopeCertificate.lean")
    ordered = {}
    for dependency in direct:
        ordered.update(dict.fromkeys(local_dependencies(dependency)))
        ordered[dependency] = None
    return tuple(ordered)


def elaborate(command, environment, source, compiled, reusable):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(compiled), env.get("LEAN_PATH")]))
    options = dict(cwd=environment, text=True, stdout=subprocess.PIPE,
                   stderr=subprocess.STDOUT, env=env)

    def run_module(relative):
        module = ROOT / relative
        if relative not in reusable:
            return subprocess.run([*command, str(module)], **options)
        output = compiled / Path(relative).with_suffix(".olean")
        audit = output.with_suffix(".log")
        if output.is_file() and audit.is_file():
            return subprocess.CompletedProcess(command, 0, stdout=audit.read_text())
        output.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run([*command, "-R", str(ROOT), "-o", str(output), str(module)], **options)
        if result.returncode == 0:
            audit.write_text(result.stdout)
        return result

    for relative in local_dependencies(source.relative_to(ROOT).as_posix()):
        result = run_module(relative)
        if result.returncode:
            return result
    return run_module(source.relative_to(ROOT).as_posix())


def printed_axioms(output, theorem):
    label = re.escape(theorem)
    if re.search(rf"^'{label}' does not depend on any axioms$", output, re.MULTILINE):
        return set()
    report = re.search(rf"^'{label}' depends on axioms:\s*\[([^\]]*)\]", output, re.MULTILINE)
    if report is None:
        return None
    return {item.strip() for item in report[1].split(",") if item.strip()}


def check_bridge():
    project = ROOT / "TierA" / "LeafBridge"
    subprocess.run(["lake", "build", "--wfail"], cwd=project, check=True)
    names = [
        "Erdos23.IndependentFace.second_order",
        "Erdos23.IndependentFace.signed_descent",
        "Erdos23.PositiveSupport.restrict_peak",
        "Erdos23.SupportCore.support_core",
        "Erdos23.CounterExceptionFaces.bipartite_bound",
        "Erdos23.CounterExceptionFaces.pentagon_bound",
        "Erdos23.PeakDegree.degree_lower",
        "Erdos23.PeakDegree.profile_test",
        "Erdos23.IndependentRank.distinct_profile_count",
        "Erdos23.CounterExceptionFaces.pentagon_cone",
        "Erdos23.ExtremalMiddle.general_of_core_bound",
        "Erdos23.SaturatedPeak.minimal_from_bad",
        "Erdos23.MinimalDegree.deletion_bound",
        "Erdos23.PeakDegree.delete_vertex",
        "Erdos23.SaturatedPeak.from_bad",
        "Erdos23.SaturatedPeak.Witness.common",
        "Erdos23.SaturatedPeak.Witness.core",
        "Erdos23.ExceptionalSeventeen.quarter",
        "Erdos23.ExceptionalSeventeen.bound",
        "Erdos23.ComparisonCover.checked",
        "Erdos23.WeightedCover.hom_bound",
        "Erdos23.IndependentCover.bound",
        "Erdos23.MooreObstruction.cubic_or_square",
        "Erdos23.PrismCuts.injective_to_triangle_free",
        "Erdos23.CyclePeakMass.near_critical_independent",
        "Erdos23.CyclePeakMass.pentagon_unique",
        "Erdos23.CyclePeakMass.pentagon_value",
        "Erdos23.CyclePeakMass.equal_fibers",
        "Erdos23.CyclePeakMass.pentagon_pair",
        "Erdos23.CyclePeakMass.radius_upper",
        "Erdos23.CyclePeakMass.radius_attained",
        "Erdos23.PrismSeparation.no_forward_order",
        "Erdos23.PrismSeparation.tree",
        "Erdos23.PrismSeparation.triangle_free",
        "Erdos23.PrismSeparation.no_cyclic_ranking",
        "Erdos23.PrismExtension.core_slack",
        "Erdos23.PrismExtension.unit_core_slack",
        "Erdos23.PrismExtension.fixed_cut_bound",
        "Erdos23.PrismExtension.extension",
        "Erdos23.PrismExtension.extension_bound",
        "Erdos23.OrderedPrism.forward_iff_andrasfai",
        "Erdos23.OrderedPrism.andrasfai_bound",
        "Erdos23.PrismCuts.four_labels",
        "Erdos23.PrismCuts.decompose_four",
        "Erdos23.PrismCuts.tree_four_bound",
        "Erdos23.RealTwins.value_comap",
        "Erdos23.RealTwins.density_comap",
        "Erdos23.RealTwins.value_sum",
        "Erdos23.RealTwins.density_sum",
        "Erdos23.PrismRounding.quadratic",
        "Erdos23.PrismRounding.round_clique",
        "Erdos23.PrismRounding.exists_min_clique",
        "Erdos23.PrismRounding.exists_min_two",
        "Erdos23.PrismGrid.curvature",
        "Erdos23.PrismGrid.curvature_le",
        "Erdos23.PrismGrid.exists_min_grid",
        "Erdos23.PrismGrid.balanced_eighths",
        "Erdos23.PrismGrid.balanced_quarters",
        "Erdos23.PrismGrid.balanced_quarters_all",
        "Erdos23.PrismGrid.exists_min_half_grid",
        "Erdos23.PrismGrid.Sharp.quarter_necessary",
        "Erdos23.PrismMinimal.clique_mass",
        "Erdos23.TransversalSharpen.peak_transversal",
        "Erdos23.TransversalSharpen.adjacent_degrees",
        "Erdos23.TransversalSharpen.matched_transversal",
        "Erdos23.TransversalSharpen.large_independent",
        "Erdos23.TransversalSharpen.light",
        "Erdos23.CubelikeHull.basis_adj",
        "Erdos23.CubelikeHull.triangle_free",
        "Erdos23.CubelikeHull.general_iff_weighted_cubelike",
        "Erdos23.CubelikeHull.optimal_character",
        "Erdos23.CubelikeHull.value_on_basis",
        "Erdos23.CubelikeHull.bound_and_band",
        "Erdos23.CubelikeHull.general_iff_basis_character",
        "Erdos23.CubelikeCharacterBarrier.expanded_counts",
        "Erdos23.CubelikeCharacterBarrier.expanded_free",
        "Erdos23.CubelikeCharacterBarrier.character_min",
        "Erdos23.CubelikeCharacterBarrier.two_characters",
        "Erdos23.CubelikeCharacterBarrier.in_band",
        "Erdos23.CubelikeCharacterBarrier.explicit_cut",
        "Erdos23.ThreeColorCuts.orbit_template",
        "Erdos23.TransversalMass.incidence",
        "Erdos23.TransversalMass.neighborhood",
        "Erdos23.TransversalMass.light",
        "Erdos23.TransversalMass.finite_light",
        "Erdos23.TransversalMass.four_vertices",
        "Erdos23.OddTransversal.rate3",
        "Erdos23.OddTransversal.rate4",
        "Erdos23.OddTransversal.four_no_isolates",
        "Erdos23.OddTransversal.finite_pullback",
        "Erdos23.OddTransversal.finite_hom",
        "Erdos23.IntegralBlowup.round_representatives",
        "Erdos23.ThreeColorBarrier.clone_42",
        "Erdos23.ThreeColorBarrier.clone_50",
        "Erdos23.ThreeColorCuts.cyclic_prime",
        "Erdos23.ThreeColorCuts.star_average",
        "Erdos23.ThreeColorCuts.small_orbit_bound",
        "Erdos23.TripartiteProfiles.universal_iff",
        "Erdos23.TripartiteProfiles.rate2",
        "Erdos23.TripartiteProfiles.rate3",
        "Erdos23.TripartiteProfiles.rate4",
        "Erdos23.TripartiteProfiles.two_bound",
        "Erdos23.TripartiteProfiles.three_bound",
        "Erdos23.TripartiteProfiles.four_bound",
        "Erdos23.TripartiteProfiles.finite_three",
        "Erdos23.PairSurplusCuts.harmonic_mean",
        "Erdos23.PairSurplusCuts.harmonic",
        "Erdos23.PairSurplusCuts.harmonic_chords",
        "Erdos23.PairSurplusCuts.harmonic_ratio",
        "Erdos23.PairSurplusCuts.harmonic_refined",
        "Erdos23.PairSurplusCuts.balanced_typed",
        "Erdos23.PairSurplusCuts.balanced_six",
        "Erdos23.NeighborhoodRepair.exact_loss",
        "Erdos23.NeighborhoodRepair.sampled_repair",
        "Erdos23.PentagonFractionalCover.extract",
        "Erdos23.PentagonFractionalCover.packing",
        "Erdos23.PentagonFractionalCover.price",
        "Erdos23.PentagonFractionalCover.bounded",
        "Erdos23.PentagonFractionalCover.weighted",
        "Erdos23.PentagonPackingDensity.good_of_unit_bound",
        "Erdos23.PentagonForest.glue",
        "Erdos23.PentagonForest.forest_cuts",
        "Erdos23.PentagonForest.weighted",
        "Erdos23.PentagonForest.finite",
        "Erdos23.PentagonForest.finite_hom",
        "Erdos23.PentagonForest.repair",
        "Erdos23.TwoTerminalBarrier.triangle_free",
        "Erdos23.TwoTerminalBarrier.smaller_graphs",
        "Erdos23.EndpointMinimizerBarrier.fixture",
        "Erdos23.EndpointMinimizerBarrier.profiles",
        "Erdos23.EndpointMinimizerBarrier.witnesses",
        "Erdos23.EndpointMinimizerBarrier.restricted_fails",
        "Erdos23.EndpointMinimizerBarrier.restricted_mix",
        "Erdos23.EndpointMinimizerBarrier.middle_band",
        "Erdos23.TwoTerminalBarrier.cycle_edges",
        "Erdos23.TwoTerminalBarrier.inflated_minima",
        "Erdos23.TwoTerminalBarrier.cycle_minima",
        "Erdos23.TwoTerminalBarrier.rescaled_obstruction",
        "Erdos23.TwoTerminalCuts.radius_after_pair",
        "Erdos23.TwoTerminalCuts.connected_after_pair",
        "Erdos23.TwoTerminalCuts.completion_labels",
        "Erdos23.TwoTerminalCuts.width_two_weighted",
        "Erdos23.TwoTerminalCuts.align",
        "Erdos23.TwoTerminalCuts.glue_two",
        "Erdos23.TwoTerminalCuts.five_iff_clebsch",
        "Erdos23.TwoTerminalCuts.glue_edge",
        "Erdos23.TwoTerminalCuts.singleton_lift",
        "Erdos23.TwoTerminalCuts.colorable_of_degree_hosts",
        "Erdos23.PentagonCycleCoupling.seam_cover",
        "Erdos23.PentagonCycleCoupling.seam_loss",
        "Erdos23.PentagonCycleCoupling.single_loss",
        "Erdos23.PentagonCycleCoupling.quarter",
        "Erdos23.PentagonCycleCoupling.cyclic_seam",
        "Erdos23.PentagonCycleCoupling.cyclic_quarter",
        "Erdos23.PentagonCycleCoupling.mean_degree_sum",
        "Erdos23.PentagonCycleCoupling.long_weighted",
        "Erdos23.PentagonCycleCoupling.finite_hom",
        "Erdos23.PentagonAlternationBarrier.triangleFree",
        "Erdos23.PentagonAlternationBarrier.cyclic",
        "Erdos23.PentagonAlternationBarrier.lower",
        "Erdos23.PentagonAlternationBarrier.blowup_loss",
        "Erdos23.PentagonAlternationBarrier.finite_witness",
        "Erdos23.PentagonAlternationBarrier.restricted",
        "Erdos23.PentagonAlternationBarrier.unrestricted",
        "Erdos23.PentagonPairCoupling.internal",
        "Erdos23.PentagonPairCoupling.matrix_count",
        "Erdos23.PentagonPairCoupling.matrix_pair",
        "Erdos23.PentagonPairCoupling.graph_pair",
        "Erdos23.PentagonPairCoupling.matrix_total",
        "Erdos23.PentagonPairCoupling.sharp",
        "Erdos23.PentagonPackingDensity.Packing.order",
        "Erdos23.PentagonPackingDensity.find_cycle",
        "Erdos23.PentagonPackingDensity.exists_packing",
        "Erdos23.PentagonPackingDensity.insert_bound",
        "Erdos23.PentagonPackingDensity.bipartite_remainder",
        "Erdos23.PentagonPackingDensity.loss_bound",
        "Erdos23.PentagonPackingDensity.bounded",
        "Erdos23.PentagonPackingDensity.finite",
        "Erdos23.PentagonPacking.finite_complement",
        "Erdos23.PentagonPacking.finite_unconditional",
        "Erdos23.PentagonPacking.quarter",
        "Erdos23.PentagonPacking.repair_cost",
        "Erdos23.PentagonPacking.packing_bound",
        "Erdos23.PentagonPacking.finite",
        "Erdos23.PentagonPacking.hom_weight",
        "Erdos23.PentagonPacking.finite_hom",
        "Erdos23.PentagonPacking.twoColorOn_iff",
        "Erdos23.PentagonPacking.finite_large",
        "Erdos23.PentagonConflict.necessary",
        "Erdos23.PentagonConflict.middle",
        "Erdos23.PentagonConflict.hitting",
        "Erdos23.PentagonBias.root_neighbor_with_conflict",
        "Erdos23.PentagonBias.uniform_refined",
        "Erdos23.PentagonBias.peak_bound_refined",
        "Erdos23.PentagonPackingDensity.loss_bound_transport",
        "Erdos23.PentagonPackingDensity.bounded49",
        "Erdos23.PentagonPackingDensity.finite49",
        "Erdos23.PentagonTransport.pair_identity",
        "Erdos23.PentagonTransport.transport",
        "Erdos23.PentagonTransport.moment_with_error",
        "Erdos23.PentagonTransport.peak_moment",
        "Erdos23.PentagonTransport.peak_bound",
        "Erdos23.PentagonTransport.uniform_bound",
        "Erdos23.PentagonPackingDensity.loss_bound_refined",
        "Erdos23.PentagonPackingDensity.bounded55",
        "Erdos23.PentagonPackingDensity.finite55",
        "Erdos23.PairSurplusCuts.charge",
        "Erdos23.PairSurplusCuts.stable",
        "Erdos23.PairSurplusCuts.stable_chords",
        "Erdos23.PairSurplusCuts.balanced",
        "Erdos23.PairSurplusCuts.balanced_chords",
        "Erdos23.PairSurplusCuts.with_remainder",
        "Erdos23.PairSurplusCuts.proper_remainder",
        "Erdos23.SmallPentagonTransversal.bounded",
        "Erdos23.CutInterpolation.cone_bound",
        "Erdos23.CutInterpolation.interpolation",
        "Erdos23.CutInterpolation.affine",
        "Erdos23.CutInterpolation.density_affine",
        "Erdos23.CutInterpolation.compatible",
        "Erdos23.CutInterpolation.one_terminal",
        "Erdos23.MatchedReduction.general_iff_paired",
        "Erdos23.MatchedReduction.general_iff_perfect",
        "Erdos23.IndependentSimplexCertificate.sparse_simplex",
        "Erdos23.IndependentSimplexCertificate.neighborhood_iff",
        "Erdos23.IndependentSimplexCertificate.no_certificate",
        "Erdos23.IndependentSimplexCertificate.nonsingular_omissions",
        "Erdos23.IndependentSimplexCertificate.omit_one",
        "Erdos23.IndependentSimplexCertificate.peak_floor",
        "Erdos23.IndependentSimplexCertificate.omitted_gap",
        "Erdos23.IndependentSimplexCertificate.sparse_matrix",
        "Erdos23.IndependentSimplexCertificate.affine",
        "Erdos23.IndependentSimplexCertificate.simplex_iff",
        "Erdos23.IndependentSimplexCertificate.matrix_iff",
        "Erdos23.StationaryCuts.supported_flow",
        "Erdos23.PeakPivot.degree",
        "Erdos23.StarReset.star",
        "Erdos23.StarReset.constraint",
        "Erdos23.StarReset.middle_edge",
        "Erdos23.StarReset.general_iff",
        "Erdos23.PeakPivot.general_iff",
        "Erdos23.PeakPivot.incident",
        "Erdos23.PeakPivot.pair_density",
        "Erdos23.PeakPivot.middle_edge",
        "Erdos23.PeakAtoms.general_iff",
        "Erdos23.PeakAtoms.neighbors",
        "Erdos23.PeakAtoms.neighbor_floor",
        "Erdos23.PeakAtoms.eligible",
        "Erdos23.PeakAtoms.edge_degree",
        "Erdos23.PeakAtoms.middle_edge",
        "Erdos23.PeakAtoms.expansion",
        "Erdos23.PeakAtoms.atom_bound",
        "Erdos23.PeakAtoms.middle_atom",
        "Erdos23.PairHelly.direction_nonpos",
        "Erdos23.PairHelly.all_pairs",
        "Erdos23.IndependentPairTransfer.face_safe",
        "Erdos23.IndependentPairTransfer.obstruction_margins",
        "Erdos23.IndependentPairTransfer.subsegment_iff",
        "Erdos23.IndependentPairTransfer.certificate_iff_margins",
        "Erdos23.IndependentPairTransfer.segment_iff",
        "Erdos23.IndependentPairTransfer.general_iff",
        "Erdos23.IndependentPairMinimax.two_cut_iff",
        "Erdos23.SmallPentagonMap.small",
        "Erdos23.SmallPentagonMap.placed",
        "Erdos23.SmallPentagonLift.form_eq_score",
        "Erdos23.SmallPentagonLift.model_bound",
        "Erdos23.SmallPentagonGraph.low",
        "Erdos23.SmallPentagonGraph.regular",
        "Erdos23.SmallPentagonGraph.deficit",
        "Erdos23.SmallPentagonGraph.high_blank",
        "Erdos23.IndividualPair.coordinate_table",
        "Erdos23.IndividualPair.global_iff",
        "Erdos23.IndividualPair.residual_iff",
        "Erdos23.PairSurplusBarrier.triangle_free_and_colorable",
        "Erdos23.PairSurplusBarrier.maximum_gain",
        "Erdos23.PairSurplusBarrier.counts",
        "Erdos23.PairSurplusBarrier.pair_gap",
        "Erdos23.ThreeColorCuts.independent_pair",
        "Erdos23.ThreeColorCuts.heavy_bound",
        "Erdos23.ThreeColorCuts.surplus_obstruction",
        "Erdos23.ThreeColorCuts.four_cycle_bound",
        "Erdos23.ThreeColorBarrier.pinned_lower",
        "Erdos23.ThreeColorBarrier.unrestricted_min",
        "Erdos23.ThreeColorBarrier.pinned_attained",
        "Erdos23.SeparatorLift.saturated_lift",
        "Erdos23.SeparatorLift.finite_colorable",
        "Erdos23.SeparatorLift.finite_general_iff",
        "Erdos23.SeparatorLift.colorable_of_separators",
        "Erdos23.SeparatorLift.general_iff",
        "Erdos23.SeparatorSix.hs_square",
        "Erdos23.SeparatorSix.triangle_free",
        "Erdos23.SeparatorSix.diameter_two",
        "Erdos23.SeparatorSix.product_loss_ge",
        "Erdos23.SeparatorSix.expansion_separator_size",
        "Erdos23.SeparatorSix.expansion_edges",
        "Erdos23.SeparatorSix.expansion_triangle_free",
        "Erdos23.SeparatorSix.expansion_diameter_two",
        "Erdos23.SeparatorSix.relative_quarter_fails",
        "Erdos23.SeparatorSix.blowup_loss_ge",
        "Erdos23.SeparatorSix.core_lower",
        "Erdos23.SeparatorSix.single_shores",
        "Erdos23.SeparatorSix.single_counts",
        "Erdos23.SeparatorSix.single_triangle_free",
        "Erdos23.SeparatorSix.single_diameter_two",
        "Erdos23.SeparatorSix.single_loss",
        "Erdos23.SeparatorSix.single_quarter_fails",
        "Erdos23.SeparatorSix.expansion_order",
        "Erdos23.SeparatorSix.expansion_separation",
        "Erdos23.SeparatorProfiles.finite",
        "Erdos23.SeparatorProfiles.quarter",
        "Erdos23.SeparatorProfiles.covered_bound",
        "Erdos23.SeparatorProfiles.robust",
        "Erdos23.SeparatorProfiles.missing_mass",
        "Erdos23.SeparatorProfiles.separator_bound",
        "Erdos23.SeparatorProfiles.necessary",
        "Erdos23.SeparatorProfiles.representation",
        "Erdos23.SeparatorProfiles.fair_extension",
        "Erdos23.SeparatorProfiles.separator_covers",
        "Erdos23.SeparatorProfiles.extend_quarter",
        "Erdos23.SeparatorFour.clebsch",
        "Erdos23.SeparatorFour.fifth",
        "Erdos23.SeparatorFour.bound",
        "Erdos23.SeparatorFour.necessary",
        "Erdos23.SeparatorFiveTemplates.quarter",
        "Erdos23.PentagonTransversal.peak_gap",
        "Erdos23.PentagonTransversal.moment",
        "Erdos23.PentagonTransversal.conflict_needed",
        "Erdos23.PentagonTransversal.pentagon_free",
        "Erdos23.PentagonTransversal.transversal",
        "Erdos23.PentagonBias.peak_gap",
        "Erdos23.PentagonBias.uniform_bound",
        "Erdos23.PentagonBias.transversal",
        "Erdos23.PrismFreeMass.Sharp.quarter_necessary",
        "Erdos23.PrismFreeMass.budget_bound",
        "Erdos23.PrismFreeMass.bounded_of_budget",
        "Erdos23.PrismFreeMass.exists_min_one",
        "Erdos23.PrismFreeMass.exists_min_grid",
        "Erdos23.PrismFreeMass.joint_grid",
        "Erdos23.PrismImbalance.test",
        "Erdos23.PrismImbalance.necessary",
        "Erdos23.PrismImbalance.general_of_cover",
        "Erdos23.PrismMinimal.balanced",
        "Erdos23.PrismMinimal.split",
        "Erdos23.PrismGap.endpoint",
        "Erdos23.PrismGap.one_split",
        "Erdos23.EdgePivot.pair_lt_half",
        "Erdos23.EdgePivot.mantel",
        "Erdos23.EdgePivot.residual",
        "Erdos23.EdgePivot.pair_bound",
        "Erdos23.MycielskiFive.attained",
        "Erdos23.MycielskiFive.quarter",
        "Erdos23.MycielskiFive.bound",
        "Erdos23.PetersenAtomicCuts.split_one_class",
        "Erdos23.PetersenAtomicCuts.exact_halves",
        "Erdos23.PetersenAtomicCuts.unlimited",
        "Erdos23.PetersenAtomicCuts.sharp",
        "Erdos23.TwoSplitPrism.bisection_has_defect",
        "Erdos23.TwoSplitPrism.split_witness",
        "Erdos23.TwoSplitPrism.unbalanced_witness",
        "Erdos23.FractionalPrism.peak_test",
        "Erdos23.FractionalPrism.general_of_fractional_cover",
        "Erdos23.OrderedPrism.tree",
        "Erdos23.OrderedPrism.triangle_free",
        "Erdos23.OrderedPrism.weighted_bound",
        "Erdos23.PrismCuts.three_cuts",
        "Erdos23.PrismCuts.decompose",
        "Erdos23.PrismCuts.balanced_error_four",
        "Erdos23.PrismCuts.balanced_error",
        "Erdos23.PrismCuts.tree_bound",
        "Erdos23.StationaryCuts.subtract_weights",
        "Erdos23.StationaryCuts.independent_residual",
        "Erdos23.StationaryCuts.half_bipartite_complement",
        "Erdos23.MinimalExpansion.two_cuts",
        "Erdos23.MinimalExpansion.minimal_signed",
        "Erdos23.MinimalExpansion.cut_expansion",
        "Erdos23.WeightedCover.template_bound",
        "Erdos23.WeightedCover.stable_quarter",
        "Erdos23.StationaryCuts.balanced",
        "Erdos23.StationaryCuts.flow",
        "Erdos23.StationaryCuts.capacity",
        "Erdos23.StationaryCuts.independent_half",
        "Erdos23.IndependentDeletion.exact_reinsertion",
        "Erdos23.IndependentDeletion.minimizes_reinsertion",
        "Erdos23.IndependentDeletion.minimal_imbalance",
        "Erdos23.DominatingPair.five_bound",
        "Erdos23.DominatingPair.no_pair",
        "Erdos23.DominatingPair.degree_three",
        "Erdos23.DominatingPair.edge_pentagon_at",
        "Erdos23.DominatingPair.path_pentagon",
        "Erdos23.IntegralBlowup.round",
        "Erdos23.IntegralBlowup.minimum",
        "Erdos23.HomDefect.pullback",
        "Erdos23.HomDefect.distance",
        "Erdos23.CounterDeletion.strict_obstruction",
        "Erdos23.CounterDeletion.cost_increment_fails",
        "Erdos23.CounterDeletion.neighborhood_slack",
        "Erdos23.WeightApproximation.of_integral",
        "Erdos23.WeightedTransfer.general_iff_weighted",
        "Erdos23.WeightedTransfer.closed_band",
        "Erdos23.RoundWitness.round_counterexample",
        "Erdos23.WeightedNeighborhood.second_moment",
        "Erdos23.WeightedNeighborhood.one_fifth",
        "Erdos23.ApproxRamsey.lacks_ramsey",
        "Erdos23.ApproxRamsey.lacks_first",
        "Erdos23.DensityEndpoint.strict_band",
        "Erdos23.WeightedObstruction.general_iff",
        "Erdos23.WeightedObstruction.strict_density",
        "Erdos23.IndependentFace.exists_peak",
        "Erdos23.IndependentFace.descent",
        "Erdos23.WeightedExtremum.exists_optimal_peak",
        "Erdos23.WeightedExtremum.from_bad",
        "Erdos23.WeightedExtremum.no_ascent",
        "Erdos23.IndependentRank.detect",
        "Erdos23.IndependentRank.active_count",
        "Erdos23.IndependentRank.optimal_count",
        "Erdos23.CounterRamseyCover.minimum",
        "Erdos23.CounterRamseyCover.good",
        "Erdos23.ExtremalMiddle.general_of_weighted_remaining",
        "Erdos23.TransitiveWeights.translated_cut",
        "Erdos23.DefenderRecursive.independent_recut",
        "Erdos23.DefenderRecursive.adaptive_two_blocks",
        "Erdos23.Blowup.minimum_blowup",
        "Erdos23.LeafBridge.general_of_tails_leaf3",
        "Erdos23.LeafBridge.general_of_tails_middle",
        "Erdos23.LeafBridge.block_bound",
        "Erdos23.LeafBridge.switch_nonnegative",
        "Erdos23.LeafBridge.tails_of_published",
        "Erdos23.LeafBridge.general_of_published_middle",
        "Erdos23.PairedSquare.nonnegative",
        "Erdos23.PairedCertificate.upper_bound",
        "Erdos23.ClebschSquare.negative_square",
        "Erdos23.ClebschSquare.diagonal_counts",
        "Erdos23.ClebschSquare.negative_switch",
        "Erdos23.MatchingCut.rooted_bound",
        "Erdos23.MatchingCut.bound_of_moments",
        "Erdos23.MatchingCut.clebsch_radius",
        "Erdos23.DefenderClebsch.residual_distance",
        "Erdos23.DefenderClebsch.pentagon_switch_sum",
        "Erdos23.DefenderClebsch.good_of_probes",
        "Erdos23.DefenderBarrier.blowup_barrier",
        "Erdos23.DefenderBarrier.order",
        "Erdos23.DefenderBarrier.size",
        "Erdos23.DefenderBarrier.triangle_free",
        "Erdos23.DefenderBarrier.maximal",
        "Erdos23.DefenderBarrier.natural_loss",
        "Erdos23.DefenderBarrier.neighborhood_cut_fails",
        "Erdos23.ChallengerCayley.exists_translate",
        "Erdos23.ChallengerCayley.census_weighted_target",
        "Erdos23.ChallengerHom.c13_good",
        "Erdos23.ChallengerHom.d17_minimum",
        "Erdos23.RegularParameters.graph_parameters",
        "Erdos23.AdversarialMiddle.general_of_remaining",
        "Erdos23.AdversarialMiddle.general_of_remaining_without_binary",
        "Erdos23.BinaryWalsh.orthogonal",
        "Erdos23.BinaryWalsh.parseval",
        "Erdos23.BinaryWalsh.triple_zero",
        "Erdos23.BinaryHyperplane.scalar_sharp",
        "Erdos23.BinaryCosets.coset_cut",
        "Erdos23.BinaryCuts.sparse_kernel",
        "Erdos23.BinaryCuts.cubelike_bound",
        "Erdos23.BinaryFibres.mapped_bound",
        "Erdos23.BinaryFibres.approximate_bound",
        "Erdos23.ChallengerTrace.trace_bound",
        "Erdos23.ChallengerTrace.near_bottom",
        "Erdos23.ChallengerTrace.mean_lower",
        "Erdos23.ChallengerTrace.side_error",
        "Erdos23.ChallengerTrace.approximate_gap",
        "Erdos23.DefenderCoarea.nonnegative",
        "Erdos23.DefenderExtension.biased_extension",
        "Erdos23.ChallengerPentagonWeights.pentagon_target",
        "Erdos23.ChallengerPentagonWeights.perturbation_target",
    ]
    query = ("import DensityTransfer\nimport ClebschSquare\nimport MatchingCut\n"
             "import PentagonAlternationBarrier\nimport PentagonFractionalCover\nimport PentagonForest\nimport PentagonTransport\nimport TwoTerminalCuts\nimport TwoTerminalBarrier\nimport EndpointMinimizerBarrier\nimport PentagonCycleCoupling\nimport PentagonPairCoupling\nimport PentagonPackingDensity\nimport PentagonPacking\nimport PentagonConflict\nimport NeighborhoodRepair\nimport TransversalSharpen\nimport CubelikeHull\nimport CubelikeCharacterBarrier\n"
             "import StarReset\nimport PeakPivot\nimport PeakAtoms\nimport MatchedReduction\nimport IndependentSimplexCertificate\nimport PairHelly\nimport IndependentPairTransfer\nimport IndependentPairMinimax\nimport SmallPentagonMap\nimport SmallPentagonLift\nimport SmallPentagonGraph\nimport SmallPentagonTransversal\nimport IndividualPair\nimport PairSurplusCuts\nimport PairSurplusBarrier\nimport TransversalMass\nimport TripartiteProfiles\nimport ThreeColorCuts\nimport ThreeColorBarrier\n"
             "import SeparatorLift\nimport SeparatorSixBlowup\n"
             "import SeparatorProfiles\nimport SeparatorFour\nimport SeparatorFiveTemplates\nimport PentagonTransversal\nimport PentagonBias\nimport PrismFreeMass\n"
             "import PrismImbalance\nimport PrismMinimal\nimport PrismRounding\nimport PrismGrid\nimport PrismGap\nimport EdgePivot\nimport MycielskiFive\nimport PetersenAtomicCuts\nimport TwoSplitPrism\n"
             "import FractionalPrism\nimport CyclePeakMass\nimport PrismExtension\nimport PrismSeparation\nimport OrderedPrism\nimport PrismCuts\nimport MooreObstruction\nimport MinimalExpansion\n"
             "import IndependentCover\nimport ExceptionalSeventeen\nimport WeightedObstruction\nimport CounterDeletion\n"
             "import CounterExceptionFaces\n"
             "import ExtremalMiddle\nimport DefenderRecursive\nimport TransitiveWeights\n"
             "import AdversarialMiddle\nimport RegularParameters\nimport ChallengerCayley\n"
             "import DefenderBarrier\nimport DefenderExtension\nimport BinaryCosets\n"
             "import ChallengerPentagonWeights\nimport ChallengerTrace\nimport DefenderCoarea\n") + "\n".join(
        f"#print axioms {name}" for name in names
    )
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=project,
                            input=query, text=True, stdout=subprocess.PIPE, check=True)
    print(result.stdout, end="")
    for name in names:
        axioms = printed_axioms(result.stdout, name)
        if axioms is None or axioms - ALLOWED_AXIOMS:
            sys.exit(f"Missing or unexpected axioms for {name}")


def check(group):
    if group == "erdos23-bridge":
        return check_bridge()
    with tempfile.TemporaryDirectory() as compiled:
        check_modules(group, Path(compiled))


def check_modules(group, compiled):
    if group == "core":
        environment = ROOT
        command = ["elan", "run", "leanprover/lean4:v4.19.0", "lean"]
        modules = CORE
    elif group == "code-moments":
        environment = ROOT / "TierA" / "SmallPlanes" / "Codes"
        command = ["lake", "env", "lean"]
        modules = {"TierA/SmallPlanes/Codes/CodeMoments.lean": [
            "SmallPlanes.WeightEnumerator.weight_nineteen_of_binary_code",
        ]}
    else:
        environment = ROOT / "A307804"
        command = ["lake", "env", "lean"]
        modules = FLAGS if group == "flags" else MATHLIB

    reusable = {dep for path in modules for dep in local_dependencies(path)}
    failures = []
    for path, targets in modules.items():
        print(f"Checking {path}", flush=True)
        result = elaborate(command, environment, ROOT / path, compiled, reusable)
        print(result.stdout, flush=True)
        if result.returncode:
            failures.append(f"{path} failed to elaborate")
            continue
        for target in targets:
            axioms = printed_axioms(result.stdout, target)
            if axioms is None:
                failures.append(f"Missing axiom report for {target}")
                continue
            unexpected = axioms - ALLOWED_AXIOMS
            if unexpected:
                failures.append(f"{target} uses {sorted(unexpected)}")
    if failures:
        sys.exit("\n".join(failures))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=["core", "mathlib", "flags", "code-moments", "erdos23-bridge"])
    check(parser.parse_args().group)
