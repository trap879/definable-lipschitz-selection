import DefinableSelector.MainTheorem
import DefinableSelector.OMinimalLipschitz
import DefinableSelector.Nonvacuity
import DefinableSelector.Obstructions
import DefinableSelector.Phase3Obstructions
import DefinableSelector.PlanarAndDeep
import DefinableSelector.PolynomialCore
import DefinableSelector.FrameAlignedTheorem4
import DefinableSelector.ConeFramePair
import DefinableSelector.SelectorScale
import DefinableSelector.MovingPlane
import DefinableSelector.GapRecursion
import DefinableSelector.SliceRegime
import DefinableSelector.FlagSlices
import DefinableSelector.FlagNonvacuity
import DefinableSelector.FlagChain
import DefinableSelector.FlagChainNonvacuity
import DefinableSelector.SimplexRounding
import DefinableSelector.EllipsoidFrame
import DefinableSelector.MinMaxWidth
import DefinableSelector.FlagSandwich
import DefinableSelector.GapPigeonhole
import DefinableSelector.SliceReframe
import DefinableSelector.GSFrame
import DefinableSelector.BackSub
import DefinableSelector.SliceSandwich
import DefinableSelector.FlagSW
import DefinableSelector.FlagSWExist
import DefinableSelector.FlagLeaf
import DefinableSelector.FlagTree
import DefinableSelector.GlueLipschitz
import DefinableSelector.LevelTail
import DefinableSelector.LevelClass
import DefinableSelector.LevelSelector
import DefinableSelector.FlatFrame
import DefinableSelector.DesignSelector
import DefinableSelector.RealDefinability
import DefinableSelector.FrameAlignedDefinable
import DefinableSelector.QselDefinable
import DefinableSelector.PolytopeDefinable
import DefinableSelector.UltrapowerDefinable
import DefinableSelector.TransferUltrapower
import DefinableSelector.DefinablyComplete
import DefinableSelector.Tarski.RCF
import DefinableSelector.QselTransfer

/-!
# DefinableSelector.VerifyAxioms

Audit module certifying that every headline theorem in Layer 1 (`ℝ^m`) and
Layer 2 (arbitrary `LinearOrderedField R` + o-minimal definability interface)
depends **only** on Lean's standard foundational axioms (`propext`,
`Classical.choice`, `Quot.sound`) and contains zero `sorryAx` or custom axioms.
-/

namespace DefinableSelector

/-- Theorem 2.1 (Eq. 2.4–2.5) over `ℝ^m`: family Lipschitz selection corollary. -/
theorem selector_family_lipschitz {X : Type*} {m : ℕ} (hm : 1 ≤ m)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (F : X → CompactConvex m) (ρ : X → X → ℝ) (L : ℝ)
    (hLip : ∀ x y, Metric.hausdorffDist (F x).carrier (F y).carrier ≤ L * ρ x y) :
    (∀ x, selector θ (F x) ∈ (F x).carrier) ∧
    (∀ x y, dist (selector θ (F x)) (selector θ (F y)) ≤ C_rec θ m * L * ρ x y) := by
  refine ⟨fun x => selector_mem hθ0 hθ1 hm (F x), fun x y => ?_⟩
  have hC0 : 0 ≤ C_rec θ m := le_trans zero_le_one (C_rec_ge_one hθ0 hθ1 hm)
  calc
    dist (selector θ (F x)) (selector θ (F y))
        ≤ C_rec θ m * Metric.hausdorffDist (F x).carrier (F y).carrier :=
          selector_lipschitz hθ0 hθ1 hm (F x) (F y)
    _ ≤ C_rec θ m * (L * ρ x y) := mul_le_mul_of_nonneg_left (hLip x y) hC0
    _ = C_rec θ m * L * ρ x y := by ring

-- Axiom audit: should print only [propext, Classical.choice, Quot.sound] (or fewer).
#print axioms selector_mem
#print axioms selector_lipschitz
#print axioms selector_family_lipschitz
#print axioms C_rec_half_le
#print axioms C_rec_twothirds_le
#print axioms selector_euclidean_lipschitz
#print axioms DefinableSelector.OMinimal.selectorR_mem
#print axioms DefinableSelector.OMinimal.selectorR_defFun
#print axioms DefinableSelector.OMinimal.selectorR_lipschitz
#print axioms DefinableSelector.OMinimal.theorem_2_1_ominimal
#print axioms DefinableSelector.OMinimal.layer2_interfaces_inhabited
#print axioms DefinableSelector.OMinimal.theorem_2_1_ominimal_real
#print axioms DefinableSelector.Obstructions.przeslawski_yost_cor19_counterexample
#print axioms DefinableSelector.Obstructions.przeslawski_yost_cor19_not_lipschitz
#print axioms DefinableSelector.Obstructions.central_section_factor_five_obstruction
#print axioms DefinableSelector.Phase3Obstructions.zChain_selector_exponential_lower_bound
#print axioms DefinableSelector.Phase3Obstructions.balanced_refinement_depth2_fails_R3
#print axioms DefinableSelector.PlanarAndDeep.planar_box_center_mem
#print axioms DefinableSelector.PlanarAndDeep.planar_rotated_selector_mem
#print axioms DefinableSelector.PlanarAndDeep.planar_rotated_selector_lipschitz
#print axioms DefinableSelector.PlanarAndDeep.planar_rotated_const_tendsto
#print axioms DefinableSelector.PlanarAndDeep.r02_planar_minkowski_symmetry
#print axioms DefinableSelector.PlanarAndDeep.r02_planar_depth_ge_quarter
#print axioms DefinableSelector.PlanarAndDeep.simplexBody_hausdorff_le
#print axioms DefinableSelector.PlanarAndDeep.deep_selector_simplex_obstruction
#print axioms DefinableSelector.PolynomialCore.two_scale_fiber_stability_same_base
#print axioms DefinableSelector.PolynomialCore.two_scale_fiber_stability_move_base
#print axioms DefinableSelector.PolynomialCore.two_scale_shallow_base_lipschitz
#print axioms DefinableSelector.PolynomialCore.sylvester_invariant_graph_eq
#print axioms DefinableSelector.PolynomialCore.quadratic_bootstrap
#print axioms DefinableSelector.PolynomialCore.gram_schmidt_zero_downward_leakage
#print axioms DefinableSelector.PolynomialCore.cauchy_schwarz_cone_sqrt_n
#print axioms DefinableSelector.PolynomialCore.multilevel_sqrt_sum_le
#print axioms DefinableSelector.PolynomialCore.symmetric_john_outer_sandwich
#print axioms DefinableSelector.PolynomialCore.octaveChi_variation_le
#print axioms DefinableSelector.PolynomialCore.adaptive_decision_tree_mem
#print axioms DefinableSelector.PolynomialCore.adaptive_decision_tree_lipschitz
#print axioms DefinableSelector.PolynomialCore.theorem_14_7_constant_le_450_m_sq
#print axioms DefinableSelector.GaussianSteiner.steinerPoint_mem
#print axioms DefinableSelector.GaussianSteiner.steinerPoint_lipschitz
#print axioms DefinableSelector.GaussianSteiner.steinerPoint_proj_discrepancy
#print axioms DefinableSelector.GaussianSteiner.steinerPoint_depth
#print axioms DefinableSelector.RationalDesigns.exists_Bk_invariant_rational_design
#print axioms DefinableSelector.RationalDesigns.RationalDesign.eval_mem_and_depth
#print axioms DefinableSelector.FixedFlagComposite.euc_fiber_stability_combined
#print axioms DefinableSelector.FixedFlagComposite.fixedFlagSelector_mem
#print axioms DefinableSelector.FixedFlagComposite.fixedFlagSelector_lipschitz
#print axioms DefinableSelector.FrameAligned.theorem_4_frame_aligned_mem
#print axioms DefinableSelector.FrameAligned.theorem_4_frame_aligned_lipschitz
#print axioms DefinableSelector.FrameAligned.theorem_4_frame_aligned_lipschitz_34
#print axioms DefinableSelector.FrameAligned.theorem_4_non_archimedean_constant_le_34_sqrt_m

#print axioms DefinableSelector.GaussianTools.stdGauss_sublevel_dilate_le
#print axioms DefinableSelector.GaussianTools.integral_exp_mul_eucNorm_le_two
#print axioms DefinableSelector.SpectralGraph.exists_riccati_graph
#print axioms DefinableSelector.SpectralGraph.specSub_eq_graph
#print axioms DefinableSelector.SpectralGraph.sylvester_diff_bound
#print axioms DefinableSelector.SpectralGraph.graphProj_diff_bound
#print axioms DefinableSelector.IntrinsicWidths.exists_rho_eq
#print axioms DefinableSelector.IntrinsicWidths.abs_rho_sub_le
#print axioms DefinableSelector.ConeFrame.FrameHyp.frame_FF
#print axioms DefinableSelector.ConeFrame.FrameHyp.frame_EF
#print axioms DefinableSelector.ConeFrame.FrameHyp.frame_FE
#print axioms DefinableSelector.ConeFrame.FrameHyp.frame_EEw
#print axioms DefinableSelector.ConeFrame.FrameHyp.frame_EE2
#print axioms DefinableSelector.ConeFrame.PairHyp.abs_weight_pair_le
#print axioms DefinableSelector.ConeFrameAccuracy.abstract_accuracy
#print axioms DefinableSelector.ConeFrameAccuracy.coneFrame_accuracy
#print axioms DefinableSelector.ConeFramePair.frame_change
#print axioms DefinableSelector.ConeFrameAccuracy.abstract_accuracy_gen
#print axioms DefinableSelector.GaussDesign.exists_gaussDesign
#print axioms DefinableSelector.ConeFrameDesign.abs_design_sub_le
#print axioms DefinableSelector.ConeFrameDesign.refMass_ge
#print axioms DefinableSelector.DesignFrame.designFrame_accuracy
#print axioms DefinableSelector.DesignChange.design_pair_le
#print axioms DefinableSelector.DesignChange.designFrame_change
#print axioms DefinableSelector.DesignFrame.matFrame_accuracy
#print axioms DefinableSelector.DesignChange.matFrame_change
#print axioms DefinableSelector.RotatedFrame.specSub_conj
#print axioms DefinableSelector.RotatedFrame.designFrame_accuracy_rot
#print axioms DefinableSelector.RotatedFrame.design_pair_le_rot
#print axioms DefinableSelector.RotatedFrame.designFrame_change_rot
#print axioms DefinableSelector.RotatedFrame.exists_design_choice
#print axioms DefinableSelector.SubspaceSteiner.exists_orth_coordProj
#print axioms DefinableSelector.SubspaceSteiner.steinerPoint_rot
#print axioms DefinableSelector.SubspaceSteiner.steinerPoint_rel_depth
#print axioms DefinableSelector.SubspaceSteiner.design_proj_mem
#print axioms DefinableSelector.SubspaceSteiner.design_proj_depth
#print axioms DefinableSelector.SingleGapSelector.gapSel_mem
#print axioms DefinableSelector.GapSelectorFrame.rel_disc_of_approx
#print axioms DefinableSelector.GapSelectorFrame.slice_thin
#print axioms DefinableSelector.GapSelectorFrame.base_approx
#print axioms DefinableSelector.GapSelectorFrame.gapSel_mem_frame
#print axioms DefinableSelector.SelectorScale.abs_tsel_sub_le
#print axioms DefinableSelector.SelectorScale.rho_ge_of_base
#print axioms DefinableSelector.SelectorScale.rho_le_of_thin
#print axioms DefinableSelector.GapSelectorLipschitz.gapSel_translate
#print axioms DefinableSelector.GapSelectorLipschitz.interp
#print axioms DefinableSelector.GapSelectorLipschitz.caseB_core
#print axioms DefinableSelector.GapSelectorLipschitz.caseB_general
#print axioms DefinableSelector.GapSelectorLipschitz.steiner_flat
#print axioms DefinableSelector.GapSelectorLipschitz.steiner_proj_aniso
#print axioms DefinableSelector.GapSelectorLipschitz.gapSel_steiner_prox
#print axioms DefinableSelector.GapSelectorLipschitz.caseA
#print axioms DefinableSelector.GapFrameBounds.diffGauge_spec
#print axioms DefinableSelector.GapFrameBounds.proj_diff_aniso
#print axioms DefinableSelector.GapFrameBounds.proj_diff_op
#print axioms DefinableSelector.GapFrameBounds.proj_acc
#print axioms DefinableSelector.GapFrameBounds.extent_bound
#print axioms DefinableSelector.GapFrameBounds.prox_frame
#print axioms DefinableSelector.DesignFrame.matFrame_accuracy_kappa
#print axioms DefinableSelector.GapFrameLipschitz.designFrame_accuracy_rot_kappa
#print axioms DefinableSelector.GapFrameLipschitz.caseB_scale
#print axioms DefinableSelector.GapFrameLipschitz.caseB_frame
#print axioms DefinableSelector.GapFrameLipschitz.caseB_frame_global
#print axioms DefinableSelector.GapFrameLipschitz.frameHyp_transfer
#print axioms DefinableSelector.GapFrameLipschitz.mulVec_eq_of_conj
#print axioms DefinableSelector.GapFrameLipschitz.caseB_design
#print axioms DefinableSelector.GapFrameLipschitz.caseB_design_small
#print axioms DefinableSelector.GapSelectorDesign.designSel_translate
#print axioms DefinableSelector.GapSelectorDesign.prox_design
#print axioms DefinableSelector.GapSelectorDesign.caseA_design
#print axioms DefinableSelector.GapSelectorDesign.proxB_le
#print axioms DefinableSelector.GapSelectorTheorem.frameHyp_translate
#print axioms DefinableSelector.GapSelectorTheorem.design_conds
#print axioms DefinableSelector.GapSelectorTheorem.mesh_cond
#print axioms DefinableSelector.GapSelectorTheorem.lipB_homog
#print axioms DefinableSelector.GapSelectorTheorem.lipB_mono
#print axioms DefinableSelector.GapSelectorTheorem.rho_window
#print axioms DefinableSelector.GapSelectorTheorem.caseB_regime
#print axioms DefinableSelector.GapSelectorTheorem.prox_regime
#print axioms DefinableSelector.GapSelectorTheorem.designSel_lipschitz
#print axioms DefinableSelector.GapSelectorTheorem.lipB_le_Lstar
#print axioms DefinableSelector.GapSelectorTheorem.proxA_le
#print axioms DefinableSelector.GapSelectorTheorem.CB_le_dim
#print axioms DefinableSelector.GapSelectorTheorem.designSel_lipschitz_dim
#print axioms DefinableSelector.GapSelectorParams.ev_small
#print axioms DefinableSelector.GapSelectorParams.designErr_mono
#print axioms DefinableSelector.GapSelectorParams.massLB_anti
#print axioms DefinableSelector.GapSelectorParams.gap_conditions_exist
#print axioms DefinableSelector.GapSelectorParams.theorem_10_4_ii
#print axioms DefinableSelector.GapSelectorParams.gap_conditions_exist_ev
#print axioms DefinableSelector.GapSelectorRegime.translateCC_neg
#print axioms DefinableSelector.GapSelectorRegime.disc_translate
#print axioms DefinableSelector.GapSelectorRegime.gapRegime_of_geo
#print axioms DefinableSelector.GapSelectorRegime.theorem_10_4_geo
#print axioms DefinableSelector.GapSelectorBox.box_base
#print axioms DefinableSelector.GapSelectorBox.box_thin
#print axioms DefinableSelector.GapSelectorBox.box_geoRegime
#print axioms DefinableSelector.GapSelectorBox.theorem_10_4
#print axioms DefinableSelector.InballWidth.isCompact_convexHull_of_compact
#print axioms DefinableSelector.InballWidth.exists_max_depth
#print axioms DefinableSelector.InballWidth.zero_mem_hull_contact
#print axioms DefinableSelector.InballWidth.exists_ball_of_width
#print axioms DefinableSelector.GapSelectorWidth.disc_of_base
#print axioms DefinableSelector.GapSelectorWidth.geoRegime_of_width
#print axioms DefinableSelector.GapSelectorWidth.box_widthRegime
#print axioms DefinableSelector.GapSelectorWidth.theorem_10_4_width
#print axioms DefinableSelector.MovingPlane.cw_append_flat
#print axioms DefinableSelector.MovingPlane.dot_coneMatrix_flat
#print axioms DefinableSelector.MovingPlane.dot_coneMatrix_plane
#print axioms DefinableSelector.MovingPlane.abs_design_plane_sub_le
#print axioms DefinableSelector.MovingPlane.planeMatrix_near
#print axioms DefinableSelector.MovingPlane.planeFrame_accuracy
#print axioms DefinableSelector.MovingPlane.flat_frameHyp
#print axioms DefinableSelector.MovingPlane.flat_designFrame_accuracy
#print axioms DefinableSelector.GapSelectorLipschitz.gapSelT_translate
#print axioms DefinableSelector.GapSelectorLipschitz.caseB_coreT
#print axioms DefinableSelector.GapSelectorLipschitz.caseB_generalT
#print axioms DefinableSelector.GapSelectorLipschitz.gapSelT_steiner_prox
#print axioms DefinableSelector.GapSelectorLipschitz.caseAT
#print axioms DefinableSelector.GapFrameLipschitz.caseB_scaleT
#print axioms DefinableSelector.GapFrameLipschitz.caseB_frameT
#print axioms DefinableSelector.GapFrameLipschitz.caseB_design_smallT
#print axioms DefinableSelector.GapFrameBounds.prox_frameT
#print axioms DefinableSelector.GapSelectorDesign.designSelT_translate
#print axioms DefinableSelector.GapSelectorDesign.prox_designT
#print axioms DefinableSelector.GapSelectorDesign.proxBT_le
#print axioms DefinableSelector.GapSelectorTheorem.caseB_regimeT
#print axioms DefinableSelector.GapSelectorTheorem.prox_regimeT
#print axioms DefinableSelector.GapSelectorTheorem.designSelT_lipschitz

#print axioms DefinableSelector.GapRecursion.LipTail.steiner
#print axioms DefinableSelector.GapRecursion.gapSelT_mem
#print axioms DefinableSelector.GapRecursion.gapRegime0_translate
#print axioms DefinableSelector.GapRecursion.gapCore_frame
#print axioms DefinableSelector.GapRecursion.GeoRegime.frameRegime
#print axioms DefinableSelector.GapRecursion.gapRegime0_of_frame
#print axioms DefinableSelector.GapRecursion.stepReg_of_frame
#print axioms DefinableSelector.GapRecursion.LipTail.step
#print axioms DefinableSelector.GapRecursion.hausdorff_transport
#print axioms DefinableSelector.GapRecursion.LipTail.transport
#print axioms DefinableSelector.GapRecursion.Recursive.lipTail

#print axioms DefinableSelector.SliceRegime.exists_min_ewid
#print axioms DefinableSelector.SliceRegime.frameHyp_of_widths
#print axioms DefinableSelector.SliceRegime.frameRegime_of_widths
#print axioms DefinableSelector.SliceRegime.designProj_rep
#print axioms DefinableSelector.SliceRegime.FlagLevel.stepReg
#print axioms DefinableSelector.FlagSlices.isOrthMat_frameT
#print axioms DefinableSelector.FlagSlices.frameT_tvec
#print axioms DefinableSelector.FlagSlices.fP_tvec
#print axioms DefinableSelector.FlagSlices.slice_deep_hull
#print axioms DefinableSelector.FlagSlices.exists_tilt_solve
#print axioms DefinableSelector.FlagSlices.slice_tilted_disc
#print axioms DefinableSelector.FlagSlices.slice_outer
#print axioms DefinableSelector.FlagSlices.slice_thin2
#print axioms DefinableSelector.FlagSlices.slice_base_width
#print axioms DefinableSelector.FlagSlices.cyl_base_width
#print axioms DefinableSelector.FlagSlices.flag3_stepReg
#print axioms DefinableSelector.FlagSlices.flag3_selector
#print axioms DefinableSelector.FlagNonvacuity.flagLevel_exists
#print axioms DefinableSelector.FlagNonvacuity.flag3_cube
#print axioms DefinableSelector.FlagNonvacuity.flag3_theorem
#print axioms DefinableSelector.FlagSlices.level_stepReg
#print axioms DefinableSelector.FlagChain.tdisc_base_width
#print axioms DefinableSelector.FlagChain.tdisc_slice
#print axioms DefinableSelector.FlagChain.Chain.recursive
#print axioms DefinableSelector.FlagChain.Chain.lipTail
#print axioms DefinableSelector.FlagChain.Chain.reg_of_inv
#print axioms DefinableSelector.FlagChain.Chain.selector_theorem
#print axioms DefinableSelector.FlagChain.Chain.inv_of_state
#print axioms DefinableSelector.FlagChain.Chain.flag_theorem
#print axioms DefinableSelector.FlagChain.Chain.thin_of_spread
#print axioms DefinableSelector.FlagChain.Chain.outer_of_spread
#print axioms DefinableSelector.FlagChain.Chain.box_of_coord
#print axioms DefinableSelector.FlagChainNonvacuity.level_core
#print axioms DefinableSelector.FlagChainNonvacuity.chain_nil
#print axioms DefinableSelector.FlagChainNonvacuity.chain_cons
#print axioms DefinableSelector.FlagChainNonvacuity.exists_chain
#print axioms DefinableSelector.FlagChainNonvacuity.flag_theorem_nonempty
#print axioms DefinableSelector.SimplexRounding.exists_max_simplex
#print axioms DefinableSelector.SimplexRounding.simplex_rounding
#print axioms DefinableSelector.EllipsoidFrame.simplex_mem
#print axioms DefinableSelector.EllipsoidFrame.ellipsoid_frame
#print axioms DefinableSelector.MinMaxWidth.finrank_frameSub
#print axioms DefinableSelector.MinMaxWidth.rhoW_lip
#print axioms DefinableSelector.MinMaxWidth.le_rhoW
#print axioms DefinableSelector.MinMaxWidth.rhoW_le
#print axioms DefinableSelector.MinMaxWidth.rhoW_frame
#print axioms DefinableSelector.FlagSandwich.flag_sandwich
#print axioms DefinableSelector.FlagSandwich.frame_relabel
#print axioms DefinableSelector.FlagSandwich.flag_ellipsoid
#print axioms DefinableSelector.GapPigeonhole.exists_free_interval
#print axioms DefinableSelector.GapPigeonhole.prod_lt_pow
#print axioms DefinableSelector.SliceReframe.graph_split
#print axioms DefinableSelector.SliceReframe.graph_split_norm
#print axioms DefinableSelector.GSFrame.isOrthMat_sliceFrame
#print axioms DefinableSelector.GSFrame.slice_frame_normal
#print axioms DefinableSelector.GSFrame.slice_frame_flag
#print axioms DefinableSelector.GSFrame.slice_frame_off
#print axioms DefinableSelector.BackSub.backsub
#print axioms DefinableSelector.SliceSandwich.Lmap_diag
#print axioms DefinableSelector.SliceSandwich.Lmap_fwd
#print axioms DefinableSelector.SliceSandwich.sw_slice
#print axioms DefinableSelector.FlagSW.sw_transport
#print axioms DefinableSelector.FlagChain.Chain.cw_anti
#print axioms DefinableSelector.FlagChain.Chain.thin_outer_of_sw
#print axioms DefinableSelector.FlagChain.Chain.inv_of_sw
#print axioms DefinableSelector.FlagSWExist.level_exists
#print axioms DefinableSelector.FlagSWExist.level_ineq
#print axioms DefinableSelector.FlagSWExist.goal_nil
#print axioms DefinableSelector.FlagSWExist.goal_cons
#print axioms DefinableSelector.FlagSWExist.exists_chain_sw
#print axioms DefinableSelector.FlagChain.Chain.cw_layout
#print axioms DefinableSelector.FlagLeaf.leaf_sw
#print axioms DefinableSelector.FlagTree.sorted_frame
#print axioms DefinableSelector.FlagTree.gamStar_le
#print axioms DefinableSelector.FlagTree.good_cut
#print axioms DefinableSelector.FlagTree.good_keep
#print axioms DefinableSelector.FlagTree.chi_facts
#print axioms DefinableSelector.FlagTree.tree_mem
#print axioms DefinableSelector.GlueLipschitz.clamp01_lip
#print axioms DefinableSelector.GlueLipschitz.cutW_lip
#print axioms DefinableSelector.GlueLipschitz.sum_wt_add_rest
#print axioms DefinableSelector.GlueLipschitz.wt_lip
#print axioms DefinableSelector.GlueLipschitz.glue_bound
#print axioms DefinableSelector.GlueLipschitz.wt_width_lip
#print axioms DefinableSelector.GlueLipschitz.level_glue
#print axioms DefinableSelector.GlueLipschitz.level_glue_pair
#print axioms DefinableSelector.PolyBounds.stepConst_le
#print axioms DefinableSelector.LevelPoly.level_exists_poly
#print axioms DefinableSelector.LevelPoly.stepConst_le_poly
#print axioms DefinableSelector.LevelPoly.proxAT_le_poly
#print axioms DefinableSelector.LevelTail.level_reg
#print axioms DefinableSelector.LevelTail.rho_le_rhoW
#print axioms DefinableSelector.LevelTail.step_prox
#print axioms DefinableSelector.LevelClass.rhoW_anti
#print axioms DefinableSelector.LevelClass.rhoW_translate
#print axioms DefinableSelector.LevelClass.sw_rho_lo
#print axioms DefinableSelector.LevelClass.sw_rho_hi
#print axioms DefinableSelector.LevelClass.sand_translate
#print axioms DefinableSelector.LevelClass.sand_full
#print axioms DefinableSelector.LevelClass.slice_sand
#print axioms DefinableSelector.LevelClass.step_class
#print axioms DefinableSelector.LevelSelector.step_lip
#print axioms DefinableSelector.LevelSelector.step_near
#print axioms DefinableSelector.LevelSelector.weight_facts
#print axioms DefinableSelector.LevelSelector.weight_cls
#print axioms DefinableSelector.LevelSelector.comb_mem
#print axioms DefinableSelector.LevelSelector.tsel_lip
#print axioms DefinableSelector.FlatFrame.full_or_flat
#print axioms DefinableSelector.FlatFrame.exists_rot_last
#print axioms DefinableSelector.FlatFrame.isOrthMat_blk
#print axioms DefinableSelector.FlatFrame.sand_lift
#print axioms DefinableSelector.FlatFrame.all_sand
#print axioms DefinableSelector.FlatFrame.lipschitz_selector
#print axioms DefinableSelector.DesignSelector.sw_point
#print axioms DefinableSelector.DesignSelector.sw_ball
#print axioms DefinableSelector.DesignSelector.sw_diam
#print axioms DefinableSelector.DesignSelector.back_zero
#print axioms DefinableSelector.DesignSelector.fwd_bound
#print axioms DefinableSelector.DesignSelector.exists_refDesigns
#print axioms DefinableSelector.DesignSelector.ref_mem
#print axioms DefinableSelector.DesignSelector.ref_near
#print axioms DefinableSelector.DesignSelector.comb_mem'
#print axioms DefinableSelector.DesignSelector.sand_shrink
#print axioms DefinableSelector.DesignSelector.weight_cls_fix
#print axioms DefinableSelector.DesignSelector.cross_le
#print axioms DefinableSelector.DesignSelector.Cpoly_le
#print axioms DefinableSelector.DesignSelector.qsel_lip
#print axioms DefinableSelector.DesignSelector.steinerFree_selector
#print axioms DefinableSelector.DesignSelector.exists_steinerFree_selector
#print axioms DefinableSelector.RealDefinability.DPred.exists
#print axioms DefinableSelector.RealDefinability.DPred.forall
#print axioms DefinableSelector.RealDefinability.DPred.subst
#print axioms DefinableSelector.RealDefinability.DFn.comp
#print axioms DefinableSelector.RealDefinability.dfn_ratCast
#print axioms DefinableSelector.RealDefinability.dfn_coordMin
#print axioms DefinableSelector.RealDefinability.dfn_coordMax
#print axioms DefinableSelector.RealDefinability.dfam_projSection
#print axioms DefinableSelector.RealDefinability.realDefinability
#print axioms DefinableSelector.RealDefinability.theorem_2_1_real_definable
#print axioms DefinableSelector.RealDefinability.selector_graph_definable
#print axioms DefinableSelector.RealDefinability.fieldDef_ring
#print axioms DefinableSelector.RealDefinability.fieldDef_of_expansion
#print axioms DefinableSelector.RealDefinability.theorem_2_1_semialgebraic
#print axioms DefinableSelector.RealDefinability.movingBox_selector
#print axioms DefinableSelector.FrameAlignedDefinable.dfn_sSup_image
#print axioms DefinableSelector.FrameAlignedDefinable.dfn_sInf_image
#print axioms DefinableSelector.FrameAlignedDefinable.dfn_supp_projCC
#print axioms DefinableSelector.FrameAlignedDefinable.dfn_eval_projCC
#print axioms DefinableSelector.FrameAlignedDefinable.dfamC_slice
#print axioms DefinableSelector.FrameAlignedDefinable.dfamC_sliceBlocks
#print axioms DefinableSelector.FrameAlignedDefinable.dpred_sortedOrder_eq
#print axioms DefinableSelector.FrameAlignedDefinable.dfn_sortedHalfWidth
#print axioms DefinableSelector.FrameAlignedDefinable.dfn_octaveChi
#print axioms DefinableSelector.FrameAlignedDefinable.dfn_leafSelector
#print axioms DefinableSelector.FrameAlignedDefinable.frameAlignedSelector_dfn
#print axioms DefinableSelector.FrameAlignedDefinable.theorem_4_definable
#print axioms DefinableSelector.FrameAlignedDefinable.theorem_4_semialgebraic
#print axioms DefinableSelector.WidthDefinable.dfn_sSup_setOf
#print axioms DefinableSelector.WidthDefinable.dfn_sInf_setOf
#print axioms DefinableSelector.WidthDefinable.dfn_supp
#print axioms DefinableSelector.WidthDefinable.mem_widthSet_iff'
#print axioms DefinableSelector.WidthDefinable.mem_rho_image_iff
#print axioms DefinableSelector.WidthDefinable.dfn_rhoW
#print axioms DefinableSelector.WidthDefinable.dfn_rho
#print axioms DefinableSelector.WidthDefinable.dfn_cutW
#print axioms DefinableSelector.SpectralDefinable.mem_specSub_iff
#print axioms DefinableSelector.SpectralDefinable.specProj_apply_eq_iff
#print axioms DefinableSelector.SpectralDefinable.dfn_specProj
#print axioms DefinableSelector.SpectralDefinable.dfn_topRayleigh
#print axioms DefinableSelector.StepFamilies.dfamG_matImage
#print axioms DefinableSelector.StepFamilies.dfamG_sliceOr
#print axioms DefinableSelector.StepFamilies.dfn_basePoint
#print axioms DefinableSelector.StepFamilies.dfn_gapSelT
#print axioms DefinableSelector.StepFamilies.dfn_designProj
#print axioms DefinableSelector.StepFamilies.seldef_designSelT
#print axioms DefinableSelector.RegimeDefinable.dpred_frameHyp
#print axioms DefinableSelector.RegimeDefinable.dpred_gapCore
#print axioms DefinableSelector.RegimeDefinable.dpred_gapRegime0
#print axioms DefinableSelector.RegimeDefinable.dpred_stepReg
#print axioms DefinableSelector.RegimeDefinable.seldef_stepSel
#print axioms DefinableSelector.QselDefinable.sand_iff
#print axioms DefinableSelector.QselDefinable.regdef_sand
#print axioms DefinableSelector.QselDefinable.seldef_stepAt
#print axioms DefinableSelector.QselDefinable.seldef_Qsel
#print axioms DefinableSelector.QselDefinable.dconst_params
#print axioms DefinableSelector.QselDefinable.qsel_definable
#print axioms DefinableSelector.QselDefinable.qsel_semialgebraic
#print axioms DefinableSelector.QselDefinable.steinerFree_selector_definable
#print axioms DefinableSelector.QselDefinable.exists_semialgebraic_steinerFree_selector
#print axioms DefinableSelector.QselTransfer.eucHausdorff_of_hausdorffLeR
#print axioms DefinableSelector.QselTransfer.exists_qsel_formula
#print axioms DefinableSelector.QselTransfer.transfer_qsel
#print axioms DefinableSelector.QselTransfer.definesField_orderedRing
#print axioms DefinableSelector.QselTransfer.qsel_rcf
#print axioms DefinableSelector.RealDefinability.theorem_2_1_field_definable
#print axioms DefinableSelector.OMinimal.Polytope.convexHull_inter_hyperplane
#print axioms DefinableSelector.OMinimal.Polytope.isPolytope_projSection
#print axioms DefinableSelector.OMinimal.Polytope.theorem_2_1_polytopes
#print axioms DefinableSelector.OMinimal.Polytope.hyperreal_segment
#print axioms DefinableSelector.OMinimal.Polytope.fieldDef_orderedRing
#print axioms DefinableSelector.OMinimal.Polytope.theorem_2_1_polytope_families
#print axioms DefinableSelector.OMinimal.Polytope.mem_convexHull_range_iff
#print axioms DefinableSelector.OMinimal.Polytope.dfam_translate
#print axioms DefinableSelector.OMinimal.Polytope.translate_hausdorff
#print axioms DefinableSelector.OMinimal.Polytope.translate_selector
#print axioms DefinableSelector.OMinimal.Polytope.hyperreal_translate_selector
#print axioms DefinableSelector.OMinimal.Ultrapower.exists_coordMin_internal
#print axioms DefinableSelector.OMinimal.Ultrapower.exists_coordMax_internal
#print axioms DefinableSelector.OMinimal.Ultrapower.isInternalCompact_projSection
#print axioms DefinableSelector.OMinimal.Ultrapower.theorem_2_1_ultrapower
#print axioms DefinableSelector.OMinimal.Ultrapower.theorem_2_1_ultrapower_families
#print axioms DefinableSelector.OMinimal.Ultrapower.isInternalCompact_ball
#print axioms DefinableSelector.OMinimal.Ultrapower.hyperreal_infinitesimal_ball
#print axioms DefinableSelector.OMinimal.Ultrapower.realize_lift_iff
#print axioms DefinableSelector.OMinimal.Ultrapower.fieldDef_ultrapower
#print axioms DefinableSelector.OMinimal.Ultrapower.internal_of_definable
#print axioms DefinableSelector.OMinimal.Ultrapower.isInternalCompact_of_internal
#print axioms DefinableSelector.OMinimal.Ultrapower.isInternalCompact_of_definable
#print axioms DefinableSelector.OMinimal.Ultrapower.theorem_2_1_ultrapower_definable
#print axioms DefinableSelector.OMinimal.Ultrapower.movingBoxUP_selector
#print axioms DefinableSelector.Transfer.realize_valF
#print axioms DefinableSelector.Transfer.realize_leF
#print axioms DefinableSelector.Transfer.realize_eqF
#print axioms DefinableSelector.Transfer.eq_infDistR_iff
#print axioms DefinableSelector.Transfer.realize_hypF
#print axioms DefinableSelector.Transfer.realize_conclF
#print axioms DefinableSelector.Transfer.realize_transferSentence
#print axioms DefinableSelector.Transfer.C_recR_cast
#print axioms DefinableSelector.Transfer.exists_selector_formula
#print axioms DefinableSelector.Transfer.transfer_theorem_2_1
#print axioms DefinableSelector.Transfer.ultrapower_definesField
#print axioms DefinableSelector.Transfer.ultrapower_elementarilyEquivalent
#print axioms DefinableSelector.Transfer.transfer_ultrapower
#print axioms DefinableSelector.OMinimal.DefComplete.exists_isGLB
#print axioms DefinableSelector.OMinimal.DefComplete.exists_coordMax_of
#print axioms DefinableSelector.OMinimal.DefComplete.minProp_succ
#print axioms DefinableSelector.OMinimal.DefComplete.nested_succ
#print axioms DefinableSelector.OMinimal.DefComplete.nested_zero
#print axioms DefinableSelector.OMinimal.DefComplete.nested_all
#print axioms DefinableSelector.OMinimal.DefComplete.minProp_all
#print axioms DefinableSelector.OMinimal.DefComplete.Adm.sec
#print axioms DefinableSelector.OMinimal.DefComplete.Adm.neg
#print axioms DefinableSelector.OMinimal.DefComplete.exists_coord_eq_of_convex
#print axioms DefinableSelector.OMinimal.DefComplete.AdmFamily.adm
#print axioms DefinableSelector.OMinimal.DefComplete.AdmFamily.dpred_minVals
#print axioms DefinableSelector.OMinimal.DefComplete.definable_fiber
#print axioms DefinableSelector.OMinimal.DefComplete.theorem_2_1_definablyComplete
#print axioms DefinableSelector.OMinimal.DefComplete.definablyComplete_real
#print axioms DefinableSelector.OMinimal.DefComplete.goodB_interval
#print axioms DefinableSelector.OMinimal.DefComplete.definablyComplete_of_oMinimal
#print axioms DefinableSelector.OMinimal.DefComplete.theorem_2_1_oMinimal

#print axioms DefinableSelector.Tarski.IsRCF.exists_sq_eq
#print axioms DefinableSelector.Tarski.IsRCF.exists_root_of_odd
#print axioms DefinableSelector.Tarski.sign_eval_of_roots_lt
#print axioms DefinableSelector.Tarski.Corr.transfer
#print axioms DefinableSelector.Tarski.Corr.restrict
#print axioms DefinableSelector.Tarski.Corr.extend
#print axioms DefinableSelector.Tarski.Corr.congr
#print axioms DefinableSelector.Tarski.prem_spec
#print axioms DefinableSelector.Tarski.natDegree_prem_lt
#print axioms DefinableSelector.Tarski.dm_replace
#print axioms DefinableSelector.Tarski.corr_const
#print axioms DefinableSelector.Tarski.corr_eraseLead
#print axioms DefinableSelector.Tarski.corr_step
#print axioms DefinableSelector.Tarski.param
#print axioms DefinableSelector.Tarski.realize_eq_evalT
#print axioms DefinableSelector.Tarski.exists_term
#print axioms DefinableSelector.Tarski.semG_congr
#print axioms DefinableSelector.Tarski.realize_semG
#print axioms DefinableSelector.Tarski.realize_signF
#print axioms DefinableSelector.Tarski.ex_transfer
#print axioms DefinableSelector.Tarski.realize_qeFormula
#print axioms DefinableSelector.Tarski.qe_ex
#print axioms DefinableSelector.Tarski.tarski_qe
#print axioms DefinableSelector.Tarski.realize_qf_sentence
#print axioms DefinableSelector.Tarski.rcf_transfer
#print axioms DefinableSelector.Tarski.rcf_elementarilyEquivalent
#print axioms DefinableSelector.Tarski.rcf_elementarilyEquivalent_real
#print axioms DefinableSelector.Tarski.isOMinimal_rcf
#print axioms DefinableSelector.OMinimal.DefComplete.definablyComplete_rcf
#print axioms DefinableSelector.OMinimal.DefComplete.theorem_2_1_rcf


/-! ### Further declarations cited in the papers -/

#print axioms DefinableSelector.OMinimal.DefComplete.dcSectionCompactness
#print axioms DefinableSelector.PolyBounds.proxAT_le
#print axioms DefinableSelector.PolyBounds.lipBT_le
#print axioms DefinableSelector.PolyBounds.c1F_le
#print axioms DefinableSelector.PolyBounds.r1F_le
#print axioms DefinableSelector.PolyBounds.r2F_le
#print axioms DefinableSelector.PolyBounds.thetaF_le_G
#print axioms DefinableSelector.PolyBounds.alphaF_le_G
#print axioms DefinableSelector.PolyBounds.W_le_G
#print axioms DefinableSelector.PolyBounds.W'_le_G
#print axioms DefinableSelector.PolyBounds.cq_le_G
#print axioms DefinableSelector.PolyBounds.eD_eq
#print axioms DefinableSelector.RationalDesigns.RationalDesign.eval_translate
#print axioms DefinableSelector.RationalDesigns.RationalDesign.eval_singleton
#print axioms DefinableSelector.RationalDesigns.RationalDesign.eval_lipschitz
#print axioms DefinableSelector.LevelPoly.frequently_rat
#print axioms DefinableSelector.GaussianSteiner.steinerConst_le_sqrt
#print axioms DefinableSelector.LevelClass.rhoSeq_lip
#print axioms DefinableSelector.LevelClass.rhoSeq_translate
#print axioms DefinableSelector.DesignSelector.LipTail_mono
#print axioms DefinableSelector.ConeFramePair.PairTilt.int_FF
#print axioms DefinableSelector.ConeFramePair.PairTilt.int_EF
#print axioms DefinableSelector.ConeFramePair.PairTilt.int_EE
#print axioms DefinableSelector.ConeFramePair.PairTilt.int_FE
#print axioms DefinableSelector.GapFrameLipschitz.base_transfer
#print axioms DefinableSelector.GapFrameLipschitz.thin_transfer
#print axioms DefinableSelector.GapSelectorTheorem.lipBT_homog
#print axioms DefinableSelector.GapSelectorLipschitz.member_tail_norm
#print axioms DefinableSelector.GapSelectorLipschitz.member_tail_prox
#print axioms DefinableSelector.GlueLipschitz.cutW_pos
#print axioms DefinableSelector.GlueLipschitz.cutW_lt_one
#print axioms DefinableSelector.GlueLipschitz.wt_nonneg
#print axioms DefinableSelector.GlueLipschitz.prod_lip
#print axioms DefinableSelector.DesignSelector.stepCls_mono
#print axioms DefinableSelector.DesignSelector.sand_mono
#print axioms DefinableSelector.FlatFrame.sand_mono
#print axioms DefinableSelector.DesignSelector.lipTail_ref
#print axioms DefinableSelector.DesignSelector.lt_one_of_rest
#print axioms DefinableSelector.LevelSelector.gam_succ_le
#print axioms DefinableSelector.DesignSelector.gam_anti
#print axioms DefinableSelector.DesignSelector.gam_le_of_le
#print axioms DefinableSelector.DesignSelector.gam_le_eighth
#print axioms DefinableSelector.DesignSelector.Aseq_mono
#print axioms DefinableSelector.DesignSelector.Aseq_ge
#print axioms DefinableSelector.DesignSelector.Aseq_half
#print axioms DefinableSelector.DesignSelector.Pseq_pos
#print axioms DefinableSelector.DesignSelector.Pseq_mono
#print axioms DefinableSelector.DesignSelector.Cpoly_nonneg
#print axioms DefinableSelector.DesignSelector.Cpoly_mono
#print axioms DefinableSelector.DesignSelector.Cpoly_step
#print axioms DefinableSelector.DesignSelector.cref_le
#print axioms DefinableSelector.DesignSelector.one_add_inv_pow_le
#print axioms DefinableSelector.WidthDefinable.dconst_rat
#print axioms DefinableSelector.WidthDefinable.DConst.add
#print axioms DefinableSelector.WidthDefinable.DConst.mul
#print axioms DefinableSelector.WidthDefinable.DConst.div
#print axioms DefinableSelector.WidthDefinable.DConst.max
#print axioms DefinableSelector.StepFamilies.DConst.sqrt
#print axioms DefinableSelector.StepFamilies.dfn_eval
#print axioms DefinableSelector.WidthDefinable.dfn_supp_at
#print axioms DefinableSelector.QselDefinable.dfn_wt
#print axioms DefinableSelector.QselTransfer.dfamC_famCC
#print axioms DefinableSelector.DesignSelector.Qsel
#print axioms DefinableSelector.OMinimal.selectorR

end DefinableSelector
