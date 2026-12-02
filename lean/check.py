#!/usr/bin/env python3
"""Typecheck the certificates and audit the axioms reported by Lean."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
VERSION = "4.19.0"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {
    "MatrixCertificate.lean": {
        "SpectralExample.IntegerCertificate." + n: set()
        for n in ("transpose_mul", "mul_transpose", "diagonalizes")
    },
    "EllipseCongruence.lean": {
        "SpectralExample.example01": STANDARD_AXIOMS,
        "SpectralExample.longAxisEndpoints": STANDARD_AXIOMS,
        "SpectralExample.standardAxisExtrema": STANDARD_AXIOMS,
        "SpectralExample.originalLongAxisLength": STANDARD_AXIOMS,
        "SpectralExample.shortNormalization_sq": STANDARD_AXIOMS,
        "SpectralExample.standardShortAxisExtrema": STANDARD_AXIOMS,
        "SpectralExample.shortAxisEndpoints": STANDARD_AXIOMS,
        "SpectralExample.originalShortAxisLength": STANDARD_AXIOMS,
    },
    "RotationAngle.lean": {
        "SpectralExample.rotationAngle_bounds": STANDARD_AXIOMS,
        "SpectralExample.rotationAngle_cos_sin": STANDARD_AXIOMS,
        "SpectralExample.forward_is_rotation": STANDARD_AXIOMS,
    },
    "OrthogonalCoordinates.lean": {
        "OrthogonalCoordinates.transpose_mul_self": STANDARD_AXIOMS,
        "OrthogonalCoordinates.coordinateEquiv": STANDARD_AXIOMS,
        "OrthogonalCoordinates.distance_preserved": STANDARD_AXIOMS,
        "OrthogonalCoordinates.intertwining_level_congruence": STANDARD_AXIOMS,
        "OrthogonalCoordinates.conjugacy_level_congruence": STANDARD_AXIOMS,
    },
    "SpectralTheorem.lean": {
        "SpectralBook.real_symmetric_spectral_theorem": STANDARD_AXIOMS,
        "SpectralBook.real_symmetric_orthogonal_diagonalization": STANDARD_AXIOMS,
    },
    "SpectralCongruence.lean": {
        "SpectralBook.quadraticValue_spectralCoordinates": STANDARD_AXIOMS,
        "SpectralBook.spectralLevelIsometry": STANDARD_AXIOMS,
        "SpectralBook.spectralLevelIsometry_preserves_distance": STANDARD_AXIOMS,
        "SpectralBook.real_symmetric_level_sets_congruent": STANDARD_AXIOMS,
    },
    "Example21.lean": {
        "SpectralExample.Example21.characteristic_polynomial": STANDARD_AXIOMS,
        "SpectralExample.Example21.characteristic_roots": STANDARD_AXIOMS,
        "SpectralExample.Example21.eigenvalue_six_equation": STANDARD_AXIOMS,
        "SpectralExample.Example21.eigenvalue_one_equation": STANDARD_AXIOMS,
        "SpectralExample.Example21.normalized_eigenvectors": STANDARD_AXIOMS,
        "SpectralExample.Example21.real_transpose_mul": STANDARD_AXIOMS,
        "SpectralExample.Example21.real_mul_transpose": STANDARD_AXIOMS,
        "SpectralExample.Example21.real_diagonalizes": STANDARD_AXIOMS,
        "SpectralExample.Example21.determinant_Q": STANDARD_AXIOMS,
        "SpectralExample.Example21.quadratic_standard_form": STANDARD_AXIOMS,
        "SpectralExample.Example21.arbitrary_points_distance": STANDARD_AXIOMS,
        "SpectralExample.Example21.sample_points_on_standard": STANDARD_AXIOMS,
        "SpectralExample.Example21.sample_point_images": STANDARD_AXIOMS,
        "SpectralExample.Example21.sample_points_on_original": STANDARD_AXIOMS,
        "SpectralExample.Example21.sample_squared_distance": STANDARD_AXIOMS,
        "SpectralExample.Example21.sample_euclidean_distance": STANDARD_AXIOMS,
        "SpectralExample.Example21.sample_radical_image": STANDARD_AXIOMS,
    },
    "Example22.lean": {
        "SpectralExample.Hyperbola.standardForm": STANDARD_AXIOMS,
        "SpectralExample.Hyperbola.levelCongruence": STANDARD_AXIOMS,
        "SpectralExample.Hyperbola.vertices": STANDARD_AXIOMS,
        "SpectralExample.Hyperbola.vertexImages": STANDARD_AXIOMS,
        "SpectralExample.Hyperbola.axesCorrespond": STANDARD_AXIOMS,
        "SpectralExample.Hyperbola.axesAsymptotic": STANDARD_AXIOMS,
        "SpectralExample.Hyperbola.unboundedBranches": STANDARD_AXIOMS,
        "SpectralExample.Hyperbola.eigenpairs": STANDARD_AXIOMS,
    },
    "Example23.lean": {
        "SpectralExample.Example23.B_identity_rank_one": STANDARD_AXIOMS,
        "SpectralExample.Example23.quadratic_rank_one": STANDARD_AXIOMS,
        "SpectralExample.Example23.eigenspace_four": STANDARD_AXIOMS,
        "SpectralExample.Example23.eigenspace_one": STANDARD_AXIOMS,
        "SpectralExample.Example23.eigenvectors": STANDARD_AXIOMS,
        "SpectralExample.Example23.orthonormal_columns": STANDARD_AXIOMS,
        "SpectralExample.Example23.coordinates_fromCoordinates": STANDARD_AXIOMS,
        "SpectralExample.Example23.fromCoordinates_coordinates": STANDARD_AXIOMS,
        "SpectralExample.Example23.normSquared_fromCoordinates": STANDARD_AXIOMS,
        "SpectralExample.Example23.distanceSquared_fromCoordinates": STANDARD_AXIOMS,
        "SpectralExample.Example23.diagonal_quadratic": STANDARD_AXIOMS,
        "SpectralExample.Example23.central_plane_form": STANDARD_AXIOMS,
        "SpectralExample.Example23.central_circle": STANDARD_AXIOMS,
        "SpectralExample.Example23.form_on_axes": STANDARD_AXIOMS,
        "SpectralExample.Example23.axis_intersections": STANDARD_AXIOMS,
        "SpectralExample.Example23.semiaxis_lengths": STANDARD_AXIOMS,
    },
    "Example24.lean": {
        "SpectralExample.Example24.P6_polynomial": STANDARD_AXIOMS,
        "SpectralExample.Example24.P1_complement": STANDARD_AXIOMS,
        "SpectralExample.Example24.orthogonal_projection_identities": STANDARD_AXIOMS,
        "SpectralExample.Example24.mutually_annihilating": STANDARD_AXIOMS,
        "SpectralExample.Example24.projections_sum_to_identity": STANDARD_AXIOMS,
        "SpectralExample.Example24.projections_self_adjoint": STANDARD_AXIOMS,
        "SpectralExample.Example24.orthogonal_ranges": STANDARD_AXIOMS,
        "SpectralExample.Example24.vector_decomposition": STANDARD_AXIOMS,
        "SpectralExample.Example24.images_are_eigenvectors": STANDARD_AXIOMS,
        "SpectralExample.Example24.P6_fixed_iff": STANDARD_AXIOMS,
        "SpectralExample.Example24.P1_fixed_iff": STANDARD_AXIOMS,
        "SpectralExample.Example24.spectral_decomposition": STANDARD_AXIOMS,
        "SpectralExample.Example24.squared_spectral_decomposition": STANDARD_AXIOMS,
        "SpectralExample.Example24.components_of_e": STANDARD_AXIOMS,
        "SpectralExample.Example24.components_of_e_sum_and_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example24.A_squared_e": STANDARD_AXIOMS,
        "SpectralExample.Example24.A_applied_twice_e": STANDARD_AXIOMS,
    },
    "Example25.lean": {
        "SpectralExample.Example25.orthogonal_inverse_left": STANDARD_AXIOMS,
        "SpectralExample.Example25.orthogonal_inverse_right": STANDARD_AXIOMS,
        "SpectralExample.Example25.orthogonal_surjective": STANDARD_AXIOMS,
        "SpectralExample.Example25.orthogonal_preserves_distanceSquared": STANDARD_AXIOMS,
        "SpectralExample.Example25.orthogonal_preserves_distance": STANDARD_AXIOMS,
        "SpectralExample.Example25.unit_level_determines_form": STANDARD_AXIOMS,
        "SpectralExample.Example25.polarization_coefficients": STANDARD_AXIOMS,
        "SpectralExample.Example25.qForm_congruence": STANDARD_AXIOMS,
        "SpectralExample.Example25.level_implies_congruence": STANDARD_AXIOMS,
        "SpectralExample.Example25.trace_congruence": STANDARD_AXIOMS,
        "SpectralExample.Example25.orthogonal_det_sq": STANDARD_AXIOMS,
        "SpectralExample.Example25.determinant_congruence": STANDARD_AXIOMS,
        "SpectralExample.Example25.symMatrix_symmetric": STANDARD_AXIOMS,
        "SpectralExample.Example25.symMatrix_charpoly": STANDARD_AXIOMS,
        "SpectralExample.Example25.unit_level_implies_charpoly": STANDARD_AXIOMS,
        "SpectralExample.Example25.matMatrix_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example25.symMatrix_congruence": STANDARD_AXIOMS,
    },
    "EllipseCenter.lean": {
        "SpectralExample.EllipseCenter.surjective_affine_unit_level_forces_zero_offset": STANDARD_AXIOMS,
        "SpectralExample.EllipseCenter.affine_unit_level_forces_zero_offset": STANDARD_AXIOMS,
        "SpectralExample.EllipseCenter.affine_unit_level_determines_form": STANDARD_AXIOMS,
        "SpectralExample.EllipseCenter.affine_unit_level_implies_charpoly": STANDARD_AXIOMS,
    },
    "EllipseForward.lean": {
        "SpectralExample.EllipseForward.charpoly_eq_eigenvalues_match": STANDARD_AXIOMS,
        "SpectralExample.EllipseForward.charpoly_eq_implies_orthogonal_similarity": STANDARD_AXIOMS,
        "SpectralExample.EllipseForward.charpoly_eq_implies_level_isometry": STANDARD_AXIOMS,
    },
    "ChordLandmarks.lean": {
        "SpectralBook.ChordLandmarks.determined_by_three": STANDARD_AXIOMS,
        "SpectralBook.ChordLandmarks.maps_agree_of_three": STANDARD_AXIOMS,
    },
    "EllipseClassification.lean": {
        "SpectralExample.EllipseClassification.rigidCongruent_of_sameSpectrum": STANDARD_AXIOMS,
        "SpectralExample.EllipseClassification.sameSpectrum_of_rigidCongruent": STANDARD_AXIOMS,
        "SpectralExample.EllipseClassification.rigidCongruent_iff_sameSpectrum": STANDARD_AXIOMS,
        "SpectralExample.EllipseClassification.move_preserves_distance": STANDARD_AXIOMS,
        "SpectralExample.EllipseClassification.move_bijective": STANDARD_AXIOMS,
    },
    "Example26Algebra.lean": {
        "SpectralExample.Example26Algebra.C_charpoly": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.J_charpoly": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.same_characteristic_polynomial": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.J_ne_C": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.no_inverse_conjugacy": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.no_unit_conjugacy": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.no_left_invertible_intertwiner": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.identity_shift_kernel": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.jordan_shift_apply": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.jordan_shift_kernel_iff": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.jordan_shift_kernel_parameter": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.different_shift_kernels_witness": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.identity_eigenvalue_one": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.jordan_eigenvalue_one_iff": STANDARD_AXIOMS,
        "SpectralExample.Example26Algebra.same_charpoly_but_no_similarity": STANDARD_AXIOMS,
    },
    "Example26Geometry.lean": {
        "SpectralExample.Example26Geometry.matrixQuadratic_eq_symmetricPart": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.matrixQuadratic_eq_dotProduct": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.symMatrix_symmetricPart": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.identityMatrix_eq_C": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.jordanMatrix_eq_J": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.circle_positiveDefinite": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.jordan_positiveDefinite": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.circle_charpoly": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.jordan_symmetricPart_charpoly": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.symmetricPart_charpoly_ne": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.circle_not_rigidCongruent_jordan": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.no_orthogonal_affine_unit_level_correspondence": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.same_charpoly_but_no_rigid_congruence": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.principalFrame_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.principal_axis_eigenvectors": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.principal_normal_form": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.major_axis_intercepts": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.minor_axis_intercepts": STANDARD_AXIOMS,
        "SpectralExample.Example26Geometry.principal_endpoint_distances": STANDARD_AXIOMS,
    },
    "Example26.lean": {
        "SpectralExample.Example26.circle_bound": STANDARD_AXIOMS,
        "SpectralExample.Example26.circle_attains": STANDARD_AXIOMS,
        "SpectralExample.Example26.jordan_bound": STANDARD_AXIOMS,
        "SpectralExample.Example26.jordan_attains": STANDARD_AXIOMS,
        "SpectralExample.Example26.no_isometry_into_circle": STANDARD_AXIOMS,
        "SpectralExample.Example26.same_spectrum_not_isometric": STANDARD_AXIOMS,
    },
    "Example31.lean": {
        "SpectralExample.Example31.reflection_conjugate": STANDARD_AXIOMS,
        "SpectralExample.Example31.reflection_axis_fixed": STANDARD_AXIOMS,
        "SpectralExample.Example31.reflection_after_horizontal": STANDARD_AXIOMS,
        "SpectralExample.Example31.horizontal_after_reflection": STANDARD_AXIOMS,
        "SpectralExample.Example31.rotation_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example31.reflection_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example31.reflection_involution": STANDARD_AXIOMS,
        "SpectralExample.Example31.reversed_order_is_inverse": STANDARD_AXIOMS,
        "SpectralExample.Example31.rotation_distanceSquared": STANDARD_AXIOMS,
        "SpectralExample.Example31.reflection_distanceSquared": STANDARD_AXIOMS,
        "SpectralExample.Example31.both_composites_preserve_distance": STANDARD_AXIOMS,
        "SpectralExample.Example31.thirty_degree_matrices": STANDARD_AXIOMS,
        "SpectralExample.Example31.thirty_degree_point_images": STANDARD_AXIOMS,
        "SpectralExample.Example31.thirty_degree_inverse_restores": STANDARD_AXIOMS,
        "SpectralExample.Example31.thirty_degree_order_matters": STANDARD_AXIOMS,
        "SpectralExample.Example31.thirty_degree_angles": STANDARD_AXIOMS,
        "SpectralExample.Example31.thirty_degree_intermediate_points": STANDARD_AXIOMS,
        "SpectralExample.Example31.thirty_degree_image_radii": STANDARD_AXIOMS,
        "SpectralExample.Example31.thirty_degree_chord_lengths": STANDARD_AXIOMS,
    },
    "Example32.lean": {
        "SpectralExample.Example32.action_mul": STANDARD_AXIOMS,
        "SpectralExample.Example32.quarterTurn_sq": STANDARD_AXIOMS,
        "SpectralExample.Example32.quarterTurn_four": STANDARD_AXIOMS,
        "SpectralExample.Example32.rotation_eq_power": STANDARD_AXIOMS,
        "SpectralExample.Example32.rotation_injective": STANDARD_AXIOMS,
        "SpectralExample.Example32.rotations_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example32.quarterTurn_action": STANDARD_AXIOMS,
        "SpectralExample.Example32.orbit_set": STANDARD_AXIOMS,
        "SpectralExample.Example32.rotation_fixes_iff": STANDARD_AXIOMS,
        "SpectralExample.Example32.stabilizer_set": STANDARD_AXIOMS,
        "SpectralExample.Example32.witness_on_A": STANDARD_AXIOMS,
        "SpectralExample.Example32.witness_on_B": STANDARD_AXIOMS,
        "SpectralExample.Example32.unit_levels_distinct": STANDARD_AXIOMS,
        "SpectralExample.Example32.A_charpoly": STANDARD_AXIOMS,
        "SpectralExample.Example32.B_charpoly": STANDARD_AXIOMS,
        "SpectralExample.Example32.same_characteristic_polynomial": STANDARD_AXIOMS,
        "SpectralExample.Example32.determinants": STANDARD_AXIOMS,
    },
    "HyperbolaGap.lean": {
        "SpectralExample.HyperbolaGap.gap_isLeast": STANDARD_AXIOMS,
        "SpectralExample.HyperbolaGap.first_equation": STANDARD_AXIOMS,
        "SpectralExample.HyperbolaGap.second_equation": STANDARD_AXIOMS,
        "SpectralExample.HyperbolaGap.concrete_minima": STANDARD_AXIOMS,
        "SpectralExample.HyperbolaGap.scale_inverse": STANDARD_AXIOMS,
        "SpectralExample.HyperbolaGap.change_of_variables": STANDARD_AXIOMS,
    },
    "Example33.lean": {
        "SpectralExample.Example33.Q_formula": STANDARD_AXIOMS,
        "SpectralExample.Example33.Q_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example33.Q_right_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example33.Q_det": STANDARD_AXIOMS,
        "SpectralExample.Example33.Q_conjugates": STANDARD_AXIOMS,
        "SpectralExample.Example33.Q_diagonalizes": STANDARD_AXIOMS,
        "SpectralExample.Example33.diagonal_stabilizer_iff": STANDARD_AXIOMS,
        "SpectralExample.Example33.relative_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example33.relative_fixes": STANDARD_AXIOMS,
        "SpectralExample.Example33.all_solutions_iff": STANDARD_AXIOMS,
        "SpectralExample.Example33.candidate_solves": STANDARD_AXIOMS,
        "SpectralExample.Example33.all_solutions_enumerated": STANDARD_AXIOMS,
        "SpectralExample.Example33.candidate_injective": STANDARD_AXIOMS,
        "SpectralExample.Example33.candidate_zero": STANDARD_AXIOMS,
        "SpectralExample.Example33.candidate_one": STANDARD_AXIOMS,
        "SpectralExample.Example33.candidate_det": STANDARD_AXIOMS,
        "SpectralExample.Example33.candidate_determinants": STANDARD_AXIOMS,
        "SpectralExample.Example33.rotations_iff": STANDARD_AXIOMS,
        "SpectralExample.Example33.reflections_iff": STANDARD_AXIOMS,
        "SpectralExample.Example33.rotation_candidates_distinct": STANDARD_AXIOMS,
        "SpectralExample.Example33.reflection_candidates_distinct": STANDARD_AXIOMS,
    },
    "Example34.lean": {
        "SpectralExample.Example34.stabilizes_iff_commutes": STANDARD_AXIOMS,
        "SpectralExample.Example34.commutes_iff_zeroCrossEntries": STANDARD_AXIOMS,
        "SpectralExample.Example34.tailBlock_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example34.first_entry_sign": STANDARD_AXIOMS,
        "SpectralExample.Example34.orthogonal_stabilizer_classification": STANDARD_AXIOMS,
        "SpectralExample.Example34.blockMatrix_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example34.full_stabilizer_classification": STANDARD_AXIOMS,
        "SpectralExample.Example34.mixing_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example34.mixing_stabilizes": STANDARD_AXIOMS,
        "SpectralExample.Example34.mixing_apply": STANDARD_AXIOMS,
        "SpectralExample.Example34.mixing_witness": STANDARD_AXIOMS,
        "SpectralExample.Example34.mixing_preserves_quadratic": STANDARD_AXIOMS,
        "SpectralExample.Example34.rotation45Plane_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example34.rotation45_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example34.rotation45_stabilizes": STANDARD_AXIOMS,
        "SpectralExample.Example34.rotation45_apply": STANDARD_AXIOMS,
    },
    "Example35.lean": {
        "SpectralExample.Example35.r_sq": STANDARD_AXIOMS,
        "SpectralExample.Example35.contract_form": STANDARD_AXIOMS,
        "SpectralExample.Example35.four_point_profile": STANDARD_AXIOMS,
        "SpectralExample.Example35.no_target_four_point_configuration": STANDARD_AXIOMS,
        "SpectralExample.Example35.no_distance_preserving_map": STANDARD_AXIOMS,
        "SpectralExample.Example35.no_distance_preserving_bijection": STANDARD_AXIOMS,
        "SpectralExample.Example35.coordinates_planePoint": STANDARD_AXIOMS,
        "SpectralExample.Example35.plane_distance": STANDARD_AXIOMS,
        "SpectralExample.Example35.no_euclidean_isometric_map": STANDARD_AXIOMS,
        "SpectralExample.Example35.hyperbolas_not_isometric": STANDARD_AXIOMS,
    },
    "Example36.lean": {
        "SpectralExample.Example36.T_square": STANDARD_AXIOMS,
        "SpectralExample.Example36.T_ne_one": STANDARD_AXIOMS,
        "SpectralExample.Example36.tUnit_ne_one": STANDARD_AXIOMS,
        "SpectralExample.Example36.twoGroup_elements": STANDARD_AXIOMS,
        "SpectralExample.Example36.euclidean_witness": STANDARD_AXIOMS,
        "SpectralExample.Example36.not_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example36.average": STANDARD_AXIOMS,
        "SpectralExample.Example36.invariant": STANDARD_AXIOMS,
        "SpectralExample.Example36.qH": STANDARD_AXIOMS,
        "SpectralExample.Example36.positive": STANDARD_AXIOMS,
        "SpectralExample.Example36.gram": STANDARD_AXIOMS,
        "SpectralExample.Example36.intertwines": STANDARD_AXIOMS,
        "SpectralExample.Example36.det_C": STANDARD_AXIOMS,
        "SpectralExample.Example36.conjugate": STANDARD_AXIOMS,
        "SpectralExample.Example36.S_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example36.coordinates": STANDARD_AXIOMS,
        "SpectralExample.Example36.distance_squared": STANDARD_AXIOMS,
    },
    "Example02.lean": {
        "SpectralExample.Example02.inverse_pair": STANDARD_AXIOMS,
        "SpectralExample.Example02.stretch_value": STANDARD_AXIOMS,
        "SpectralExample.Example02.level_bijection": STANDARD_AXIOMS,
        "SpectralExample.Example02.tips_on_curve": STANDARD_AXIOMS,
        "SpectralExample.Example02.chord_changes": STANDARD_AXIOMS,
        "SpectralExample.Example02.no_rigid_congruence": STANDARD_AXIOMS,
    },
    "HeadRotation.lean": {
        "SpectralExample.HeadRotation.modifyHead_apply_zero": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.modifyHead_apply_one": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.modifyHead_apply_of_ne": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.backward_forward": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.forward_backward": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.modifyHead_inner": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.forward_inner": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.forward_norm": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.U_apply_zero": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.U_apply_one": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.U_apply_tail": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.U_symm_apply_zero": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.U_symm_apply_one": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.U_symm_apply_tail": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.U_left_inverse": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.U_right_inverse": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.U_preserves_distance": STANDARD_AXIOMS,
        "SpectralExample.HeadRotation.U_preserves_inner": STANDARD_AXIOMS,
    },
    "Example41.lean": {
        "SpectralExample.Example41.T_apply": STANDARD_AXIOMS,
        "SpectralExample.Example41.diagonal_apply": STANDARD_AXIOMS,
        "SpectralExample.Example41.T_adjoint_eq": STANDARD_AXIOMS,
        "SpectralExample.Example41.T_quadratic": STANDARD_AXIOMS,
        "SpectralExample.Example41.diagonal_quadratic": STANDARD_AXIOMS,
        "SpectralExample.Example41.U_adjoint_eq_inverse": STANDARD_AXIOMS,
        "SpectralExample.Example41.inverse_T_U": STANDARD_AXIOMS,
        "SpectralExample.Example41.adjoint_diagonalization": STANDARD_AXIOMS,
        "SpectralExample.Example41.quadratic_transport": STANDARD_AXIOMS,
        "SpectralExample.Example41.levelIsometry": STANDARD_AXIOMS,
        "SpectralExample.Example41.levelIsometry_preserves_distance": STANDARD_AXIOMS,
        "SpectralExample.Example41.levelIsometry_preserves_tail": STANDARD_AXIOMS,
        "SpectralExample.Example41.zero_level_iff": STANDARD_AXIOMS,
        "SpectralExample.Example41.negative_levels_empty": STANDARD_AXIOMS,
        "SpectralExample.Example41.positive_levels_nonempty": STANDARD_AXIOMS,
    },
    "ProjectionGeometry.lean": {
        "SpectralExample.ProjectionGeometry.fixed_iff": STANDARD_AXIOMS,
        "SpectralExample.ProjectionGeometry.killed_iff": STANDARD_AXIOMS,
        "SpectralExample.ProjectionGeometry.idempotent": STANDARD_AXIOMS,
        "SpectralExample.ProjectionGeometry.self_adjoint_inner": STANDARD_AXIOMS,
        "SpectralExample.ProjectionGeometry.projected_of_split": STANDARD_AXIOMS,
        "SpectralExample.ProjectionGeometry.orthogonal_error": STANDARD_AXIOMS,
        "SpectralExample.ProjectionGeometry.pythagoras": STANDARD_AXIOMS,
        "SpectralExample.ProjectionGeometry.unique_nearest": STANDARD_AXIOMS,
    },
    "Example42.lean": {
        "SpectralExample.Example42.integral_cos_residual": STANDARD_AXIOMS,
        "SpectralExample.Example42.integral_sin_residual": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_e0_e0": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_e1_e1": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_e2_e2": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_e0_e1": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_e0_e2": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_e1_e2": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_e0_residual": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_e1_residual": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_e2_residual": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_residual_residual": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_pf_pf": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_f_e0": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_f_e1": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_f_e2": STANDARD_AXIOMS,
        "SpectralExample.Example42.projection_f": STANDARD_AXIOMS,
        "SpectralExample.Example42.inner_f_f": STANDARD_AXIOMS,
        "SpectralExample.Example42.integral_pf_square": STANDARD_AXIOMS,
        "SpectralExample.Example42.integral_residual_square": STANDARD_AXIOMS,
        "SpectralExample.Example42.integral_f_square": STANDARD_AXIOMS,
    },
    "FourierL2.lean": {
        "SpectralExample.FourierL2.inner_of_reps": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.kept_mem": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.residual_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.kept_ae": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.signal_ae": STANDARD_AXIOMS,
    },
    "FourierBridge.lean": {
        "SpectralExample.FourierL2.residual_mem_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.actual_projection": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.residual_of_projection": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.residual_norm_sq": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.kept_norm_sq": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.comparison": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.unique_best": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.signal_norm_sq": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.not_isometry": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.eigenspaces": STANDARD_AXIOMS,
        "SpectralExample.FourierL2.eigen_witnesses": STANDARD_AXIOMS,
    },
    "Example11.lean": {
        "SpectralExample.Example11.circle_bounds": STANDARD_AXIOMS,
        "SpectralExample.Example11.maximum_directions_iff": STANDARD_AXIOMS,
        "SpectralExample.Example11.minimum_directions_iff": STANDARD_AXIOMS,
        "SpectralExample.Example11.extrema_attained": STANDARD_AXIOMS,
        "SpectralExample.Example11.max_directions_distinct": STANDARD_AXIOMS,
        "SpectralExample.Example11.min_directions_distinct": STANDARD_AXIOMS,
        "SpectralExample.Example11.principal_directions_orthogonal": STANDARD_AXIOMS,
        "SpectralExample.Example11.double_angle_formula": STANDARD_AXIOMS,
        "SpectralExample.Example11.phase_cos_sin": STANDARD_AXIOMS,
        "SpectralExample.Example11.phase_formula": STANDARD_AXIOMS,
        "SpectralExample.Example11.maximum_angles_iff": STANDARD_AXIOMS,
        "SpectralExample.Example11.minimum_angles_iff": STANDARD_AXIOMS,
        "SpectralExample.Example11.radial_unit_level_iff": STANDARD_AXIOMS,
        "SpectralExample.Example11.principal_semiaxis_lengths": STANDARD_AXIOMS,
    },
    "Example12.lean": {
        "SpectralExample.Example12.unitSphere_iff": STANDARD_AXIOMS,
        "SpectralExample.Example12.objective_line_hasDerivAt": STANDARD_AXIOMS,
        "SpectralExample.Example12.constraint_line_hasDerivAt": STANDARD_AXIOMS,
        "SpectralExample.Example12.constraint_regular": STANDARD_AXIOMS,
        "SpectralExample.Example12.multiplier_iff": STANDARD_AXIOMS,
        "SpectralExample.Example12.multiplier_iff_eigen_equation": STANDARD_AXIOMS,
        "SpectralExample.Example12.multiplier_candidates": STANDARD_AXIOMS,
        "SpectralExample.Example12.multiplier_value": STANDARD_AXIOMS,
        "SpectralExample.Example12.lower_gap": STANDARD_AXIOMS,
        "SpectralExample.Example12.upper_gap": STANDARD_AXIOMS,
        "SpectralExample.Example12.global_bounds": STANDARD_AXIOMS,
        "SpectralExample.Example12.minimum_eq_iff": STANDARD_AXIOMS,
        "SpectralExample.Example12.maximum_eq_iff": STANDARD_AXIOMS,
        "SpectralExample.Example12.extrema_satisfy_multiplier": STANDARD_AXIOMS,
        "SpectralExample.Example12.directions_on_unitSphere": STANDARD_AXIOMS,
        "SpectralExample.Example12.directions_attain": STANDARD_AXIOMS,
        "SpectralExample.Example12.directions_are_multipliers": STANDARD_AXIOMS,
        "SpectralExample.Example12.actual_global_extrema": STANDARD_AXIOMS,
    },
    "Example13.lean": {
        "SpectralExample.Example13.norm_sq_coordinates": STANDARD_AXIOMS,
        "SpectralExample.Example13.norm_eq_coordinate_radius": STANDARD_AXIOMS,
        "SpectralExample.Example13.quadratic_bounds": STANDARD_AXIOMS,
        "SpectralExample.Example13.quadratic_equality_directions": STANDARD_AXIOMS,
        "SpectralExample.Example13.cubic_abs_bound": STANDARD_AXIOMS,
        "SpectralExample.Example13.exact_remainder_bounds": STANDARD_AXIOMS,
        "SpectralExample.Example13.punctured_unit_ball": STANDARD_AXIOMS,
        "SpectralExample.Example13.punctured_unit_positive": STANDARD_AXIOMS,
        "SpectralExample.Example13.strict_minimum_radius": STANDARD_AXIOMS,
        "SpectralExample.Example13.strict_local_minimum": STANDARD_AXIOMS,
        "SpectralExample.Example13.local_minimum": STANDARD_AXIOMS,
        "SpectralExample.Example13.along_formula": STANDARD_AXIOMS,
        "SpectralExample.Example13.hasDerivAt_along": STANDARD_AXIOMS,
        "SpectralExample.Example13.first_directional_derivative_zero": STANDARD_AXIOMS,
        "SpectralExample.Example13.hasDerivAt_second_along": STANDARD_AXIOMS,
        "SpectralExample.Example13.second_directional_form": STANDARD_AXIOMS,
        "SpectralExample.Example13.second_directional_bounds": STANDARD_AXIOMS,
    },
    "Example14.lean": {
        "SpectralExample.Example14.family_origin": STANDARD_AXIOMS,
        "SpectralExample.Example14.partial_x_hasDerivAt": STANDARD_AXIOMS,
        "SpectralExample.Example14.partial_y_hasDerivAt": STANDARD_AXIOMS,
        "SpectralExample.Example14.partial_x": STANDARD_AXIOMS,
        "SpectralExample.Example14.partial_y": STANDARD_AXIOMS,
        "SpectralExample.Example14.critical_origin": STANDARD_AXIOMS,
        "SpectralExample.Example14.hessian_origin": STANDARD_AXIOMS,
        "SpectralExample.Example14.along_hasDerivAt": STANDARD_AXIOMS,
        "SpectralExample.Example14.along_deriv": STANDARD_AXIOMS,
        "SpectralExample.Example14.along_second_hasDerivAt": STANDARD_AXIOMS,
        "SpectralExample.Example14.directional_derivatives_origin": STANDARD_AXIOMS,
        "SpectralExample.Example14.plus_positive_away": STANDARD_AXIOMS,
        "SpectralExample.Example14.plus_strict_minimum": STANDARD_AXIOMS,
        "SpectralExample.Example14.plus_local_minimum": STANDARD_AXIOMS,
        "SpectralExample.Example14.zero_nonnegative": STANDARD_AXIOMS,
        "SpectralExample.Example14.zero_local_minimum": STANDARD_AXIOMS,
        "SpectralExample.Example14.zero_flat_in_every_ball": STANDARD_AXIOMS,
        "SpectralExample.Example14.zero_not_strict_minimum": STANDARD_AXIOMS,
        "SpectralExample.Example14.minus_signs_in_every_ball": STANDARD_AXIOMS,
    },
    "Example15.lean": {
        "SpectralExample.Example15.rotate_preserves_norm": STANDARD_AXIOMS,
        "SpectralExample.Example15.rotate_preserves_distance": STANDARD_AXIOMS,
        "SpectralExample.Example15.gamma_hasDerivAt": STANDARD_AXIOMS,
        "SpectralExample.Example15.eta_hasDerivAt": STANDARD_AXIOMS,
        "SpectralExample.Example15.gamma_deriv": STANDARD_AXIOMS,
        "SpectralExample.Example15.eta_deriv": STANDARD_AXIOMS,
        "SpectralExample.Example15.speed_formula": STANDARD_AXIOMS,
        "SpectralExample.Example15.speed_preserved": STANDARD_AXIOMS,
        "SpectralExample.Example15.gamma_on_ellipse": STANDARD_AXIOMS,
        "SpectralExample.Example15.eta_on_ellipse": STANDARD_AXIOMS,
        "SpectralExample.Example15.speed_continuous": STANDARD_AXIOMS,
        "SpectralExample.Example15.speed_integrable": STANDARD_AXIOMS,
        "SpectralExample.Example15.rotated_speed_integrable": STANDARD_AXIOMS,
        "SpectralExample.Example15.interval_lengths_equal": STANDARD_AXIOMS,
        "SpectralExample.Example15.interval_length_formula": STANDARD_AXIOMS,
        "SpectralExample.Example15.quarter_lengths_equal": STANDARD_AXIOMS,
        "SpectralExample.Example15.quarter_length_formula": STANDARD_AXIOMS,
        "SpectralExample.Example15.full_lengths_equal": STANDARD_AXIOMS,
        "SpectralExample.Example15.quarter_endpoints": STANDARD_AXIOMS,
        "SpectralExample.Example15.full_curve_closes": STANDARD_AXIOMS,
    },
    "Example16.lean": {
        "SpectralExample.Example16.first": STANDARD_AXIOMS,
        "SpectralExample.Example16.second": STANDARD_AXIOMS,
        "SpectralExample.Example16.first_rot": STANDARD_AXIOMS,
        "SpectralExample.Example16.second_rot": STANDARD_AXIOMS,
        "SpectralExample.Example16.det_rot": STANDARD_AXIOMS,
        "SpectralExample.Example16.norm_rot": STANDARD_AXIOMS,
        "SpectralExample.Example16.det_ellipse": STANDARD_AXIOMS,
        "SpectralExample.Example16.speed": STANDARD_AXIOMS,
        "SpectralExample.Example16.regular": STANDARD_AXIOMS,
        "SpectralExample.Example16.formula": STANDARD_AXIOMS,
        "SpectralExample.Example16.curvature_rot": STANDARD_AXIOMS,
        "SpectralExample.Example16.axis_values": STANDARD_AXIOMS,
        "SpectralExample.Example16.values": STANDARD_AXIOMS,
        "SpectralExample.Example16.corresponding_points": STANDARD_AXIOMS,
        "SpectralExample.Example16.rotated_values": STANDARD_AXIOMS,
        "SpectralExample.Example16.long_tip_more_curved": STANDARD_AXIOMS,
        "SpectralExample.Example16.mirror_law": STANDARD_AXIOMS,
    },
}
AUDIT = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.MULTILINE,
)


def proof_order(roots):
    """Return registered local imports before their users; Mathlib is preinstalled."""
    seen, active, order = set(), set(), []
    def visit(name):
        if name in active:
            raise ValueError(f"Local Lean import cycle at {name}")
        if name in seen:
            return
        active.add(name)
        source = (ROOT / name).read_text(encoding="utf-8")
        for line in source.splitlines():
            if line.startswith("import "):
                for mod in line.partition("--")[0].split()[1:]:
                    path = mod.replace(".", "/") + ".lean"
                    if path in TARGETS:
                        visit(path)
        active.remove(name)
        seen.add(name)
        order.append(name)
    for name in roots:
        visit(name)
    return order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="Use this installed Lean binary with the current LEAN_PATH")
    part = parser.add_mutually_exclusive_group()
    part.add_argument("--coordinates-only", action="store_true",
                      help="Check only the finite-sum proof for a given orthogonal matrix")
    part.add_argument("--certificate-only", action="store_true",
                        help="Check only the integer matrix certificate, without Mathlib")
    modules = {Path(name).stem: name for name in TARGETS}
    part.add_argument("--module", choices=sorted(modules), metavar="NAME",
                      help="Rebuild one registered module and its local imports; omit .lean")
    args = parser.parse_args()
    if not (args.lean or args.certificate_only):
        # Resolve the locked environment once, then give fresh project objects
        # precedence over all caches (including any installed earlier version).
        try:
            return subprocess.run(
                ["lake", "env", sys.executable, str(Path(__file__).resolve()), "--lean", "lean"]
                + (["--coordinates-only"] if args.coordinates_only else [])
                + (["--module", args.module] if args.module else []),
                cwd=ROOT).returncode
        except OSError as err:
            print(err, file=sys.stderr)
            return 1
    compiler = args.lean or "lean"
    if os.path.dirname(compiler):
        compiler = str(Path(compiler).resolve())
    cmd = [compiler]
    targets = (["MatrixCertificate.lean"] if args.certificate_only else
               ["OrthogonalCoordinates.lean"] if args.coordinates_only else
               [modules[args.module]] if args.module else list(TARGETS))
    try:
        targets = proof_order(targets)
        ver = subprocess.run(cmd + ["--version"], cwd=ROOT, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
        print(ver.stdout.strip(), flush=True)
        if not re.search(rf"\bversion {re.escape(VERSION)}(?:[, )])", ver.stdout):
            raise ValueError("Use the Lean version pinned in lean-toolchain.")
        with tempfile.TemporaryDirectory(prefix="spectral-proofs-") as source_cache:
            inherited = os.environ.get("LEAN_PATH")
            env = dict(os.environ, LEAN_PATH=source_cache + (os.pathsep + inherited if inherited else ""))
            for filename in targets:
                target = Path(source_cache) / Path(filename).with_suffix(".olean")
                proc = subprocess.run(cmd + ["-j1", "-o", str(target), filename], cwd=ROOT, env=env, text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                print(proc.stdout, end="", flush=True)
                if proc.returncode or "sorryAx" in proc.stdout or re.search(r": (?:warning|error):", proc.stdout):
                    raise ValueError(f"Lean check failed for {filename} (exit {proc.returncode}).")
                audited = {name: {x.strip() for x in axioms.split(",") if x.strip()}
                           for name, axioms in AUDIT.findall(proc.stdout)}
                for name, allowed in TARGETS[filename].items():
                    if name not in audited or not audited[name] <= allowed:
                        raise ValueError(f"Missing axiom audit or unexpected axioms: {name}")
    except subprocess.CalledProcessError as err:
        print(err.stdout or err, file=sys.stderr)
        return 1
    except (OSError, ValueError) as err:
        print(err, file=sys.stderr)
        return 1
    print(f"Lean proof check and axiom audit passed: {len(targets)} source file(s), "
          f"{sum(len(TARGETS[f]) for f in targets)} audited declaration(s).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
