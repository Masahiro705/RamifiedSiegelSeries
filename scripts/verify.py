"""Audit every local declaration and replay its transitive dependencies."""
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = "RamifiedSiegelSeries"
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}


def require(condition, msg):
    if not condition:
        raise RuntimeError(msg)


def check_sources():
    manifest = json.loads(Path("lake-manifest.json").read_text())
    require([p["name"] for p in manifest["packages"] if not p["inherited"]] == ["mathlib"],
            "unexpected direct dependency")
    for pkg in manifest["packages"]:
        folder = Path(manifest["packagesDir"]) / pkg["name"]
        actual = sp.check_output(["git", "-C", folder, "rev-parse", "HEAD"], text=True).strip()
        require(actual == pkg["rev"], f"incorrect revision for {folder}")
        sp.run(["git", "-C", folder, "diff", "--quiet", "HEAD", "--"], check=True)
    modules = set()
    forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)\b")
    for f in [Path(PACKAGE + ".lean"), *Path(PACKAGE).rglob("*.lean")]:
        modules.add(".".join(f.with_suffix("").parts))
        source = f.read_text()
        require(not forbidden.search(source), f"forbidden token in {f}")
        for name in re.findall(r"^(?:public )?import (\S+)", source, re.M):
            require(name.split(".")[0] in {PACKAGE, "Mathlib"}, f"unexpected import {name}")
    return modules


def audit(modules):
    path = Path(".lake/axioms.log")
    with path.open("w") as out:
        proc = sp.run(["lake", "env", "lean", "scripts/Audit.lean"], stdout=out, stderr=sp.STDOUT)
    report = path.read_text()
    if proc.returncode:
        print(report[-3000:])
        proc.check_returncode()
    loaded = set(re.findall(r"^MODULE (\S+)$", report, re.M))
    require(modules == loaded, f"module coverage mismatch: {modules ^ loaded}")
    roots = {}
    for kind, name in re.findall(r"^ROOT (def|thm|inductive|ctor|rec) (\S+) ", report, re.M):
        require(name not in roots, f"duplicate root {name}")
        roots[name] = kind
    require(roots and f"Checked {len(roots)} local declarations" in report, "incomplete audit")
    for theorem in ("P_diff", "G_comm", "L_commute_A", "last_row", "diagonal_polynomial",
                    "M_mul_K", "fourPhiThree_eigen", "M_inversion", "oldG_eq_G", "original_eigen",
                    "diagonalization", "diagonalization_poch",
                    "Full.recurrence", "fullEigen", "fullBlock_commute", "fullM_last",
                    "raw_regular", "rawMatrix_eq", "rawMatrix_continued",
                    "raw_eigen", "raw_diagonalization_poch", "raw_inversion", "fullM_even",
                    "continuedMatrixPoly_reflect", "continuedMatrixPoly_degree",
                    "continuedCore_diagonalization", "continuedCore_inversion",
                    "raw_functional_iff", "raw_reverse", "raw_compatibility",
                    "Local.finite_criterion", "Local.PolarBound.iff_integral_inverse",
                    "Local.hyperbolic_density", "Local.weightedSum_stable",
                    "Local.imageSize_power", "Local.stable_degree",
                    "Local.siegelPolynomial_stable", "Local.density_stable",
                    "Local.exists_primitive", "Local.stable_density_polynomial",
                    "Local.section_compatible", "Local.exists_conductorZero",
                    "Local.exists_tameQuadratic", "Local.normalizedHaar_volume",
                    "Local.standardSection_standard", "Local.weyl_cover",
                    "Local.weylBasis_repr", "Local.sectionSpace_finrank",
                    "Local.pair_trace", "Local.truncatedSeries_eq", "Local.offCenter_sum",
                    "Local.translatedPeriod_factor", "Local.truncated_functional_equation",
                    "Local.stable_functional_equation", "Local.gammaIntegral_stable",
                    "Local.RamifiedSection.intertwiner_section", "Local.intertwiner_expansion",
                    "Local.RamifiedSection.absolute", "Local.RamifiedSection.functional_equation",
                    "Local.intertwiningMatrix_integrable", "Local.siegelSeries_integral",
                    "Local.siegelSeries_polynomial", "Local.siegelSeries_last",
                    "Local.siegelSeries_entire", "Local.siegelSeries_continuation_unique",
                    "Local.intertwiningMatrix_one", "Local.functional_equation_one",
                    "Local.intertwiningMatrix_support", "Local.intertwiningPolynomial_support",
                    "Local.siegelSeries_unit", "Local.localCoefficient_unit",
                    "Local.K1Invariant.hecke_map", "Local.PrincipalSection.iterate_cells",
                    "Local.K1Invariant.tendsto_cells", "Local.transfer_matrix",
                    "Local.matrix_limit_formula", "Local.intertwiningMatrix_formula",
                    "Local.intertwiningMatrix_rational", "Local.polynomialMatrix_edge",
                    "Local.polynomial_functional_equation", "Local.meromorphic_functional_equation",
                    "Local.siegel_equation_integral", "Local.siegel_functional_equation",
                    "Local.siegel_meromorphic_equation", "Local.siegel_germ_equation",
                    "Local.entryTest_iff", "Local.rawMatrix_edge",
                    "Local.exists_adjacency", "Local.RamifiedSection.neighbour",
                    "Local.intertwining_neighbour", "Local.intertwiningMatrix_adjacency",
                    "Local.intertwiningMatrix_fricke_all", "Local.intertwiningMatrix_fricke",
                    "Local.rawMatrix_fricke", "Local.fricke_unique",
                    "Local.intertwiningMatrix_entryTest", "Local.intertwiningMatrix_continuousAt",
                    "Local.intertwiningMatrix_core", "Local.intertwiningMatrix_raw",
                    "Local.intertwiningMatrix_diagonalization", "Local.spectral_regular",
                    "Local.spectral_denominator", "Local.siegel_explicit_polynomial",
                    "Local.siegel_scalar_equation", "Local.PadicModel.scalar_equation",
                    "Local.gammaIntegral_eq_finite", "Local.finite_scalar_equation",
                    "Local.krawtchoukSeries_polynomial", "Local.siegel_ratio_equation",
                    "Local.uncentered_functional_equation", "Local.PadicModel.inverseNorm_eq",
                    "Local.PadicModel.centered_eq", "Local.PadicModel.siegel_equation",
                    "Local.quadratic_average", "Local.shear_average",
                    "Local.weightedSum_difference", "Local.siegel_difference",
                    "Local.siegel_one_step", "Local.siegel_two_step", "Local.siegel_unit_product",
                    "Local.siegel_rank_polynomial", "Local.siegel_recursive",
                    "Local.uncenteredSeries_sharp", "Local.uncenteredSeries_exact_degree",
                    "Local.uncenteredSeries_coeff_zero_iff", "Local.siegel_degree_classification",
                    "Insertion.blockMass_step", "Insertion.tail_block_mass", "Insertion.tail_mass",
                    "Insertion.series_unit", "Insertion.series_swap", "Insertion.valuation_induction",
                    "Insertion.generating_step", "Insertion.poly_coeff_level", "Local.partition_generator",
                    "Local.rankPolynomial_partition", "Local.rankPolynomial_partition_coeff",
                    "Local.periodSum_partition", "Local.siegel_partition_reorder",
                    "Local.siegel_partition", "Local.siegel_partition_sorted", "Local.jacquet_partition",
                    "Local.uncenteredSeries_diagonal",
                    "Local.jacquetPolynomial_vanish",
                    "Local.siegel_sign_step",
                    "Local.SiegelModule.Datum.existsUnique_form",
                    "Local.SiegelModule.Datum.forms_eq",
                    "Local.SiegelModule.Datum.generate_origin",
                    "Local.SiegelModule.Datum.generate_away",
                    "Local.SiegelModule.Datum.ramified_siegel_module",
                    "Local.SiegelModule.Datum.ramified_siegel_polynomial",
                    "Local.SiegelModule.Explicit.top_dvd",
                    "Local.SiegelModule.Explicit.b_criterion",
                    "Local.SiegelModule.Explicit.b_independent",
                    "Local.SiegelModule.Explicit.d_formula",
                    "Local.SiegelModule.Explicit.d_chain",
                    "Local.SiegelModule.Explicit.reflect_iff",
                    "Local.SiegelModule.Datum.basis_span",
                    "Local.SiegelModule.Datum.explicitBasis_apply",
                    "Local.SiegelModule.Datum.smith_coordinates",
                    "Local.SiegelModule.Datum.smith_normal_form",
                    "Local.SiegelModule.Datum.smith_quotient",
                    "Local.SiegelModule.Datum.specialized_basis_span",
                    "Local.SiegelModule.Datum.specialized_active",
                    "Local.SiegelModule.Datum.specialized_zero",
                    "Local.SiegelModule.Datum.specialized_generic",
                    "Local.SiegelModule.Datum.specialized_exceptional",
                    "Local.SiegelModule.Datum.abstract_fiber",
                    "Local.SiegelModule.Datum.finite_diagonal_expansion",
                    "Local.SiegelModule.Datum.ramified_siegel_laurent",
                    "Local.SiegelModule.Datum.integralForms_eq",
                    "Local.SiegelModule.Datum.ramified_siegel_integral",
                    "Local.PadicModel.moduleDatum_hilbert",
                    "Local.PadicModel.ramified_siegel_module",
                    "Local.jacquetPolynomial_unique", "Local.jacquetPolynomial_partition",
                    "Local.jacquetPolynomial_coeff_reorder", "Local.jacquetPolynomial_coeff",
                    "Local.jacquetPolynomial_coeff_monotone", "Local.jacquetPolynomial_bounds",
                    "Local.gunji_pivot", "Local.gunji_density_fourier", "Local.gunji_weight",
                    "Local.GunjiRank.support_iff", "Local.gunjiDensity_generator",
                    "Local.gunjiPartial_periodSum", "Local.gunjiDensity_sum_partials",
                    "Local.gunjiDensity_stable", "Local.gunjiPartial_stable",
                    "Local.gunjiPartial_partition", "Local.gunjiDensity_partition",
                    "Local.exists_gunji_character", "Local.gunjiPartial_siegel",
                    "Local.gunjiDensity_siegel", "Local.gunjiPartial_integral",
                    "Local.gunjiPartial_polynomial_unique", "Local.gunjiDensity_crt_maximal_powers",
                    "Local.gunjiDensity_crt_partials", "Local.gunjiDensity_crt_partition",
                    "Local.intertwiningMatrix_gunji", "Local.intertwiningMatrix_gunji_antidiagonal",
                    "Local.intertwiningMatrix_gunji_krawtchouk",
                    "Local.intertwiningMatrix_gunji_reflection", "Local.siegel_gunji_equation",
                    "Local.gunji_local_factor", "Local.gunji_partition_equation", "Gunji.D_mul_M",
                    "Gunji.B_mul_C", "Gunji.C_mul_B", "Gunji.B_mul_M", "Gunji.M_mul_C",
                    "Gunji.diagonalize", "Gunji.b_product", "Gunji.c_product", "Gunji.transfer",
                    "Gunji.completed_iff", "Gunji.reflection_inv", "Gunji.M_reflection", "Gunji.J_fullK",
                    "Gunji.J_raw", "Gunji.spectralD_tridiagonal", "Gunji.raw_D_transfer",
                    "Gunji.raw_transfer", "Gunji.rise_gamma", "Gunji.channel_eq", "Gunji.raw_reflection",
                    "Gunji.krawtchouk_reflection", "Local.PadicModel.partition_density_equation",
                    "Gunji.polynomial_transfer", "Gunji.core_transfer", "Gunji.continued_transfer",
                    "Gunji.raw_transfer_collision", "Gunji.rawDomain_iff", "Gunji.raw_transfer_of_domain",
                    "Local.PadicModel.congruenceDensity_mul", "Local.PadicModel.congruenceDensity_level",
                    "Local.PadicModel.congruenceDensity_siegel", "Local.PadicModel.congruenceDensity_eventually",
                    "Gunji.gamma_shift", "Gunji.three_levels", "Gunji.zeroth_scaling",
                    "Gunji.reflected_descent", "Local.gunjiStep_ne", "Local.gunjiStep_add_two",
                    "Local.completedSeries_reflected", "Local.characteristic_one_step",
                    "Local.characteristic_two_step", "Local.completed_two_step", "Local.completed_descent",
                    "Local.characteristic_reflected_step", "Local.characteristic_recursion",
                    "Local.PadicModel.characteristic_table", "Local.PadicModel.siegel_by_descent",
                    "GlobalHecke.doubleCoset_eq", "GlobalHecke.unique_digit",
                    "GlobalHecke.toOrbit_bijective", "GlobalHecke.operator_average",
                    "GlobalHecke.operator_fourier", "GlobalHecke.sum_pivot",
                    "GlobalHecke.PivotFamily.stratum", "GlobalHecke.signed_count",
                    "GlobalHecke.unsigned_count", "GlobalHecke.quadratic_entry",
                    "GlobalHecke.trivial_entry", "GlobalHecke.cusp_term",
                    "GlobalHecke.cuspSum_quadratic", "GlobalHecke.cuspSum_trivial",
                    "GlobalHecke.induced_representatives", "GlobalHecke.induced_section",
                    "GlobalHecke.induced_quadratic", "GlobalHecke.induced_trivial",
                    "GlobalHecke.eigen_quadratic", "GlobalHecke.eigen_trivial",
                    "Local.PadicModel.padic_quadratic_action",
                    "Local.PadicModel.padic_trivial_action", "Gunji.Trivial.J_mul_M",
                    "Gunji.Trivial.B_mul_C", "Gunji.Trivial.C_mul_B", "Gunji.Trivial.B_inv",
                    "Gunji.Trivial.diagonalize", "Gunji.Trivial.B_even", "Gunji.Trivial.B_odd",
                    "Gunji.Trivial.C_even", "Gunji.Trivial.C_odd", "Gunji.Trivial.reflection_inv",
                    "Gunji.Trivial.completed_iff", "Gunji.Trivial.M_reflection",
                    "Gunji.Trivial.weight_rec", "Local.Trivial.standard_factor",
                    "Local.Trivial.section_monomial", "Local.Trivial.siegel_equation_integral",
                    "Local.Trivial.siegel_functional_equation", "Local.Trivial.uncentered_rank_sum",
                    "Local.Trivial.sum_uncentered", "Local.Trivial.density_eq_sum",
                    "Hasse.invariant_eq", "Hasse.block_eta", "Hasse.twist_block",
                    "Hasse.coefficient_mul", "Hasse.coefficient_eq", "Hasse.hilbert_iff",
                    "Hasse.hilbert_conic", "Hasse.legendre_eq", "Hasse.conicInvariant_eq",
                    "Hasse.conicEta_eq", "Hasse.hasseStep_eq_conicStep", "Hasse.gunjiStep_conic",
                    "Hasse.exists_conic_recursion", "Local.hasseEpsilon_sq",
                    "Local.gunjiStep_hasse_mul", "Local.gunjiStep_hasse",
                    "Local.siegel_two_step_hasse", "Local.characteristic_recursion_hasse",
                    "Elliptic.theta_inversion", "Elliptic.completed_sum",
                    "Elliptic.completed_meromorphic", "Elliptic.completed_reflection",
                    "Elliptic.residue_zero", "Elliptic.residue_one", "Elliptic.completed_smul",
                    "Elliptic.stabilized_sum", "Elliptic.stabilized_smul", "Elliptic.up_stabilized",
                    "Elliptic.up_partner", "Elliptic.oldform_relation", "Elliptic.legendre_gauss",
                    "Elliptic.gaussFactor_sq", "Elliptic.twisted_inversion",
                    "Elliptic.FourierTwist.cuspA_diff", "Elliptic.FourierTwist.cuspB_diff",
                    "Elliptic.FourierTwist.cuspA_smul", "Elliptic.FourierTwist.cuspB_smul",
                    "Elliptic.FourierTwist.up_A", "Elliptic.FourierTwist.up_B",
                    "Elliptic.completed_primitive", "Elliptic.primitive_meromorphic",
                    "Elliptic.primitive_eq", "Elliptic.primitive_reflection",
                    "Elliptic.primitiveA_meromorphic", "Elliptic.primitiveB_meromorphic",
                    "Elliptic.primitiveA_eq", "Elliptic.primitiveB_eq",
                    "Elliptic.ramified_reflection", "Elliptic.primitive_ramified_reflection",
                    "Elliptic.ramified_fricke", "Elliptic.up_ramifiedVector",
                    "Elliptic.up_analyticVector", "Elliptic.up_holomorphicVector",
                    "Elliptic.up_thetaVector", "Elliptic.macWilliams", "Elliptic.code_card_sq",
                    "Elliptic.hasSum_codeTheta", "Elliptic.codeTheta_S", "Elliptic.codeTheta_T",
                    "Elliptic.codeTheta_eq_E", "Elliptic.latticeTheta_eq_E", "Elliptic.E₈_eq_E₄_sq",
                    "Elliptic.theta_rank_sixteen", "Elliptic.representationNumber_eight",
                    "Elliptic.representationNumber_sixteen", "Elliptic.sameGenus_iff",
                    "Elliptic.frameImage_injective", "Elliptic.representative_complete",
                    "Elliptic.representative_unique", "Elliptic.genusSeries_eq_E",
                    "Spherical.coprimeMinors_iff", "Spherical.CoprimePair.full_rank",
                    "Spherical.Chart.cover", "Spherical.Chart.graph_index",
                    "Spherical.denType_count", "Spherical.denType_summable",
                    "Spherical.sharp_sufficient", "Spherical.sharp_necessary",
                    "Spherical.sharp_height_iff", "Spherical.sharp_oriented_iff",
                    "Spherical.summable_cosets_iff_oriented", "Spherical.sharp_cosets_iff",
                    "Spherical.sharp_cosets_absolute_iff",
                    "Spherical.SiegelPoint.matrixSeries_eq",
                    "Spherical.SiegelPoint.sharp_matrix_iff",
                    "Spherical.SiegelPoint.sharp_matrix_absolute_iff",
                    "Spherical.SiegelPoint.sharp_matrix_real_iff",
                    "Spherical.SiegelPoint.matrix_boundary",
                    "Spherical.SiegelPoint.matrix_all_degrees",
                    "Spherical.series_hasSum_iff", "Spherical.SiegelPoint.classical_hasSum_iff",
                    "Spherical.domain_two_eq", "Spherical.summable_by_smith_type",
                    "Spherical.sublattice_summable", "Spherical.SiegelPoint.allDenominator_factor",
                    "Spherical.SiegelPoint.sharp_all_matrix_iff",
                    "Spherical.SiegelPoint.sharp_all_matrix_absolute_iff",
                    "Spherical.SiegelPoint.sharp_all_matrix_real_iff",
                    "Spherical.SiegelPoint.allMatrix_all_degrees",
                    "Spherical.SiegelPoint.normal_matrix", "Spherical.SiegelPoint.sharp_cusp_iff",
                    "Spherical.SiegelPoint.sharp_cusp_absolute_iff",
                    "Spherical.plucker_ne_zero", "Spherical.plucker_eq_or_neg_iff",
                    "Spherical.signedTuple_bijective", "Spherical.tsum_oriented", "Spherical.binet",
                    "Spherical.metric_height", "Spherical.metric_pos", "Spherical.uniform_strip",
                    "Spherical.differentiableOn_weighted", "Spherical.series_eq_cosets",
                    "Spherical.series_left", "Spherical.series_right", "Spherical.series_diff",
                    "Spherical.cusp_cosets", "Spherical.cusp_odd", "Spherical.cusp_even",
                    "Spherical.cusp_summable", "Spherical.cusp_diff", "Spherical.cusp_left",
                    "Spherical.cusp_right", "Spherical.levelSeries_diff",
                    "Spherical.trivialSeries_diff", "Spherical.levelAction_quadratic",
                    "Spherical.levelAction_trivial",
                    "Spherical.Comparison.saturate", "Spherical.classicalUp_quadratic",
                    "Spherical.classicalUp_trivial", "Spherical.levelSeries_fricke",
                    "Spherical.trivialSeries_fricke", "Spherical.divisor_bound",
                    "Spherical.quadric_count", "Spherical.summable_degree_two",
                    "Spherical.degree_two_diff", "Spherical.series_eq_cosets_two",
                    "Spherical.classicalUp_quadratic_two", "Spherical.classicalUp_trivial_two",
                    "Spherical.levelSeries_diff_two", "Spherical.trivialSeries_diff_two",
                    "Spherical.levelSeries_cosets_two", "Spherical.levelSeries_odd",
                    "Elliptic.regular_strip", "Spherical.Flag.primitive_sum",
                    "Spherical.Flag.residue_one", "Spherical.Flag.residue_zero",
                    "Spherical.Flag.prime_primitive_sum", "Spherical.Flag.prime_meromorphic",
                    "Spherical.Flag.quadratic_residues", "Spherical.Flag.trivial_residues",
                    "Spherical.Flag.exchange_line", "Spherical.Flag.exchange_side",
                    "Spherical.Flag.quotient_det", "Spherical.Flag.plane_line",
                    "Spherical.Flag.overlap", "Spherical.Flag.chart_overlap",
                    "Spherical.Flag.exterior_good", "Hartogs.extension",
                    "Spherical.Flag.Extension.swap", "Spherical.Flag.Extension.neg",
                    "Spherical.Flag.Extension.plane", "Spherical.Flag.Extension.line",
                    "Spherical.Flag.numerator_reflect", "Spherical.Flag.numerator_eq",
                    "Spherical.continued₂_hasSum", "Spherical.continued₂_unique",
                    "Spherical.continued₂_left", "Spherical.continued₂_right",
                    "Spherical.continued₂_meromorphic", "Spherical.continued₂_germ",
                    "Spherical.siegel_two_functional_equation", "Spherical.completed₂_germ",
                    "Spherical.completed₂_meromorphic", "Spherical.completed₂_functional_equation",
                    "Spherical.PrimeTwo.sum_levelSeries", "Spherical.PrimeTwo.det_A",
                    "Spherical.PrimeTwo.det_A_ne", "Spherical.PrimeTwo.continued_eq",
                    "Spherical.PrimeTwo.continued_meromorphic", "Spherical.PrimeTwo.continued_germ",
                    "Spherical.PrimeTwo.reflection_involutive", "Spherical.PrimeTwo.continued_up",
                    "Spherical.PrimeTwo.continued_fricke", "Spherical.PrimeTwo.continued_sum",
                    "Elliptic.EvenUnimodular.hasSum_E", "Elliptic.EvenUnimodular.inGenus_hasSum_E",
                    "Elliptic.EvenUnimodular.finite_genus", "Elliptic.EvenUnimodular.mass_ne",
                    "Elliptic.EvenUnimodular.genusSeries_eq_E", "Gunji.Trivial.mix_step",
                    "Local.Trivial.characteristic_two_step",
                    "Local.Trivial.characteristic_recursion", "Local.Trivial.rank_descent_all",
                    "Local.Trivial.ordinary_polynomial",
                    "Spherical.PrimeTwo.continued_quotient", "Spherical.PrimeTwo.entireVector_diff",
                    "Spherical.PrimeTwo.entireVector_reflect",
                    "Spherical.PrimeTwo.continued_hasSum",
                    "Spherical.PrimeTwo.prime_two_functional_equation",
                    "Spherical.PrimeTwo.reflection_eq_gunji",
                    "Spherical.PrimeTwo.characteristic_germ",
                    "Spherical.PrimeTwo.characteristic_eq",
                    "Spherical.PrimeTwo.characteristic_meromorphic",
                    "Spherical.PrimeTwo.characteristic_up", "Spherical.PrimeTwo.characteristic_sum",
                    "Elliptic.cuspA_primitive", "Elliptic.cuspB'_primitive",
                    "Elliptic.dilate_primitive", "Elliptic.cuspB'_reflection",
                    "Elliptic.cuspA_strip", "Elliptic.cuspB'_strip", "Elliptic.dilate_strip",
                    "Elliptic.GaussLimit.gauss_positive", "Spherical.Flag.side_split",
                    "Spherical.Flag.plane_split", "Spherical.Flag.good_planeD",
                    "Spherical.Flag.lineB_sum", "Spherical.Flag.planeD_sum",
                    "Spherical.Flag.Twin.reflect", "Spherical.QuadraticTwo.gauss_sign",
                    "Spherical.QuadraticTwo.rootNumber_one",
                    "Spherical.QuadraticTwo.standard_cross",
                    "Spherical.QuadraticTwo.gunji_reversal",
                    "Spherical.QuadraticTwo.quadratic_two_functional_equation",
                    "Spherical.QuadraticTwo.Coordinates.exchange_cells",
                    "Spherical.QuadraticTwo.Coordinates.overlap",
                    "Spherical.QuadraticTwo.Coordinates.mid_eq",
                    "Spherical.QuadraticTwo.Coordinates.plus_eq",
                    "Spherical.QuadraticTwo.Coordinates.minus_eq",
                    "Spherical.QuadraticTwo.Coordinates.residue_reflect",
                    "Spherical.QuadraticTwo.Coordinates.continued_meromorphic",
                    "Spherical.QuadraticTwo.Coordinates.continued_hasSum",
                    "Spherical.QuadraticTwo.Coordinates.continued_up",
                    "Spherical.QuadraticTwo.Coordinates.continued_fricke",
                    "Spherical.QuadraticTwo.Coordinates.characteristic_germ",
                    "Spherical.QuadraticTwo.Coordinates.characteristic_up",
                    "Spherical.QuadraticTwo.Coordinates.cusp_germ",
                    "Spherical.CuspLimit.independent_general",
                    "Spherical.CuspLimit.independent_two", "Spherical.CuspLimit.independent_germ",
                    "Spherical.CuspLimit.reflection_unique", "Spherical.SiegelPoint.volSq_det",
                    "Spherical.SiegelPoint.classical_term", "Spherical.SiegelPoint.act_fractional",
                    "Spherical.SiegelPoint.act_det", "Spherical.SiegelPoint.act_fricke",
                    "Spherical.SiegelPoint.bot_cocycle", "Spherical.SiegelPoint.shift_lift_eq",
                    "Spherical.SiegelPoint.independent",
                    "Spherical.SiegelPoint.classical_quadratic_equation",
                    "Spherical.SiegelPoint.classical_trivial_equation",
                    "Spherical.SiegelPoint.hecke_quadratic_initial",
                    "Spherical.SiegelPoint.hecke_trivial_initial",
                    "Spherical.SiegelPoint.hecke_quadratic", "Spherical.SiegelPoint.hecke_trivial",
                    "Spherical.SiegelPoint.quadratic_automorphy",
                    "Spherical.SiegelPoint.quadratic_fricke",
                    "Spherical.SiegelPoint.quadratic_unique",
                    "Spherical.SiegelPoint.trivial_unique", "Hasse.Trivial.block_zeta",
                    "Hasse.Trivial.gunjiStep_regular", "Hasse.Trivial.regularStep_mul",
                    "Hasse.Trivial.gunjiStep_conic", "Hasse.Trivial.matrix_recursion",
                    "Hasse.Trivial.conic_recursion", "Hasse.Trivial.two_step",
                    "Hasse.Trivial.rank_descent", "Hasse.Trivial.regularStep_entire",
                    "Insertion.admissible_ins", "Insertion.delete_last", "Insertion.one_step",
                    "Insertion.two_step", "Insertion.poly_eval", "Insertion.poly_low",
                    "Insertion.poly_bound_sorted", "Insertion.degree_eq",
                    "Insertion.Peak.coeff_zero_iff", "Insertion.Peak.merge_sum",
                    "Insertion.Peak.merge_coeff_zero_iff", "Insertion.Peak.merge_sum_zero_iff",
                    "ChuVandermonde.chu_vandermonde", "Pfaff.cleared", "Pfaff.q_Pfaff_Saalschutz",
                    "FiniteFourier.standard_split", "FiniteFourier.witt_extension",
                    "FiniteFourier.planes_card", "FiniteFourier.null_stratum_card",
                    "FiniteFourier.pairing_exists_iff", "FiniteFourier.pair_orbit_iff",
                    "FiniteFourier.refined_multiplicity", "FiniteFourier.refined_product",
                    "FiniteFourier.multiplicity_sum", "FiniteFourier.multiplicity_phi32",
                    "FiniteFourier.multiplicity_phi31", "FiniteFourier.pair_reciprocity",
                    "FiniteFourier.schrodinger_mul", "FiniteFourier.schrodinger_irreducible",
                    "FiniteFourier.fourier_inversion", "FiniteFourier.fourier_chirp_cube",
                    "FiniteFourier.unipotent_covariance", "FiniteFourier.levi_covariance",
                    "FiniteFourier.fourier_covariance", "FiniteFourier.weilGamma_sq",
                    "FiniteFourier.exists_modulation_fixed",
                    "FiniteFourier.stone_von_neumann", "FiniteFourier.stone_von_neumann_unique",
                    "FiniteFourier.stone_von_neumann_dimension", "FiniteFourier.IsModel.scalar",
                    "FiniteFourier.stone_von_neumann_weil", "FiniteFourier.schrodinger_commutant",
                    "FiniteFourier.Implements.scalar", "FiniteFourier.Implements.reflection_commutes",
                    "FiniteFourier.parityDet_diag", "FiniteFourier.parityDet_mul",
                    "FiniteFourier.weil_normalized_exists", "FiniteFourier.weilLift_unique",
                    "FiniteFourier.phaseForm_nondegenerate", "FiniteFourier.fullWeil_spec",
                    "FiniteFourier.fullWeil_restrict", "FiniteFourier.fullWeil_injective",
                    "FiniteFourier.fullWeil_unitary", "FiniteFourier.sp_decomposition",
                    "FiniteFourier.weilRepresentation_spec", "FiniteFourier.weil_covariance",
                    "FiniteFourier.weilRepresentation_injective", "FiniteFourier.weil_unitary",
                    "FiniteFourier.weil_unique", "FiniteFourier.weil_upper",
                    "FiniteFourier.weil_weyl", "FiniteFourier.weil_levi",
                    "FiniteFourier.gauss_scale_diagonal", "FiniteFourier.weilGamma_sq_general",
                    "FiniteFourier.weil_generators", "FiniteFourier.weil_existsUnique",
                    "FiniteFourier.weil_existsUnique_of_upper", "FiniteFourier.weil_projector",
                    "FiniteFourier.weil_compression", "FiniteFourier.weil_rank_compression",
                    "FiniteFourier.surjection_sum",
                    "FiniteFourier.projector_apply", "FiniteFourier.unipotent_fixed_iff",
                    "FiniteFourier.rankLift_iff", "FiniteFourier.compression_intertwines",
                    "FiniteFourier.C_apply", "FiniteFourier.C_mul_W", "FourierExpansion.expand",
                    "AtInfinity.H_entry", "AtInfinity.H_zero", "AtInfinity.H_from_M",
                    "Local.intertwiningMatrix_limit", "FiniteFourier.local_limit",
                    "FiniteFourier.C_from_M", "FiniteFourier.rank_self_adjoint",
                    "FiniteFourier.C_spectrum", "FiniteFourier.rank_operator_norm",
                    "FiniteFourier.compression_spectrum"):
        require(roots.get(f"{PACKAGE}.{theorem}") == "thm", f"missing theorem {theorem}")
    public = Counter(k for n, k in roots.items() if n.startswith(PACKAGE + "."))
    print(f"Audited {len(roots)} declarations in {len(loaded)} modules. Public: {dict(public)}",
          flush=True)
    return roots


def inspect_export(filename, roots):
    names = {0: ()}
    missing = roots.copy()
    axioms = set()
    with open(filename, "rb") as stream:
        for raw in stream:
            if not any(key in raw for key in (b'"in":', b'"def":', b'"thm":', b'"axiom":', b'"inductive":')):
                continue
            record = json.loads(raw)
            if "in" in record:
                part = record.get("str") or record["num"]
                names[record["in"]] = names[part["pre"]] + (str(part.get("str", part.get("i"))),)
            # leanexport groups each inductive family with its constructors
            # and recursors in one record. Check each root individually.
            if "inductive" in record:
                family = record["inductive"]
                for group, kind in (("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")):
                    for item in family[group]:
                        name = ".".join(names[item["name"]])
                        if name in missing:
                            require(kind == missing.pop(name) and "type" in item
                                    and item["isUnsafe"] is False, f"invalid {kind} {name}")
                            if group == "recs":
                                require(all("rhs" in r for r in item["rules"]),
                                        f"missing recursor body for {name}")
            for kind in ("def", "thm", "axiom"):
                if kind not in record:
                    continue
                data = record[kind]
                name = ".".join(names[data["name"]])
                if kind == "axiom":
                    axioms.add(name)
                if name in missing:
                    require(kind == missing.pop(name) and "value" in data, f"missing body of {name}")
    require(not missing, f"missing export roots: {list(missing)[:10]}")
    require(axioms <= ALLOWED, f"unexpected axioms: {axioms - ALLOWED}")
    print(f"Export contains every root. Axioms: {sorted(axioms)}", flush=True)


def main():
    os.chdir(ROOT)
    modules = check_sources()
    sp.run(["lake", "build"], check=True)
    roots = audit(modules)
    # The Lean 4.37.1 checker reads a different binary olean format. Use the
    # bundled named-root exporter and send the full proof closure to con-leche.
    with tempfile.TemporaryDirectory() as tmp:
        filename = Path(tmp) / "all.ndjson"
        with filename.open("wb") as out:
            sp.run(["lake", "env", "leanexport", PACKAGE, "--", *sorted(roots)],
                   stdout=out, check=True)
        inspect_export(filename, roots)
        sp.run(["lake", "env", "con-leche", "--verified", "--progress=20%",
                "--jobs=" + os.environ.get("LEAN_NUM_THREADS", "2"), filename], check=True)


if __name__ == "__main__":
    main()
