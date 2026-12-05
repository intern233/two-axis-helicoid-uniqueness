import TwoAxisHelicoid.PaperAOneSidedBoundOnlyForTheSouthFacingMaterialInTheOuterPhysicalSphericalShellAlreadyForcesTheCMOtherHalfConclusion
import TwoAxisHelicoid.PaperOneGlobalOrientationOfTheTrueUnitNormalPointsUpAlongTheWholeMainCMGraphAndIsTransverseAtEveryOriginalMaterialPointOfEveryInterleavingGraph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace
theorem a_calibrated_complete_colding_minicozzi_band_in_one_actual_disk_with_multiple_interleaving_sheets_forces_a_deep_southern_material_point_in_the_prescribed_outer_spherical_shell
    {M:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][ChartedSpace ℂ M]
    (Y:M→Fin 3→ℝ)(emb:IsClosedEmbedding Y)(paths:∀p q:M,Joined p q)
    (reg:∀q,RegularImmersionChart Y (chartAt ℂ q))(min:∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {V:Set M}(op:IsOpen V)(K:closedBall (0:ℂ) 1≃ₜclosure V)(boundary:∀z:closedBall (0:ℂ) 1,z.val∈ball (0:ℂ) 1 ↔ (K z).val∈V)
    {lo ρ H μ:ℝ}(lp:0<lo)(rp:0<ρ)(Hp:0<H)(HM:H≤otherHalfLemmaBHMax ρ/2)(μp:0≤μ)(μH:μ≤H/4)
    (inRad:otherHalfCs*lo≤ρ/4)(hR:otherHalfCs*lo≤H/4)
    (fence:∀q∈frontier V,4*ρ<dist (coordinateToEuclidean (Y q)) 0)
    {j:ℕ}(m1:1≤j)(ns:j≠1){u:ℝ×ℝ→ℝ}{g:Fin j→ℝ×ℝ→ℝ}
    (sheets:OtherHalfOrderedSheets lo (2*ρ) 0 (10*Real.pi) u g)(two:OtherHalfTwoValuedGraph lo ((0+10*Real.pi)/2-Real.pi) u)
    (main:∀x∈Icc lo (2*ρ) ×ˢ Icc 0 (10*Real.pi+2*Real.pi),|u x|<μ ∧ ∃q∈V,Y q=otherHalfBandMap (x.1,x.2,u x))
    (mid:∀t:Fin j,∀x∈otherHalfBandStrip lo (2*ρ) 0 (10*Real.pi),∃q∈V,Y q=otherHalfBandMap (x.1,x.2,g t x))
    (whole:∀q∈V,Y q∈otherHalfBandSpace lo (2*ρ) 0 (10*Real.pi) u → ∃t:Fin j,∃x∈otherHalfBandStrip lo (2*ρ) 0 (10*Real.pi),Y q=otherHalfBandMap (x.1,x.2,g t x))
    (lip:∀φ∈Icc (0:ℝ) (10*Real.pi+2*Real.pi),∀r∈Icc lo (2*ρ),∀r'∈Icc lo (2*ρ),|u (r,φ)-u (r',φ)|≤(1/100:ℝ)*|r-r'|)
    (lipg:∀t:Fin j,∀φ∈Ioo (0:ℝ) (10*Real.pi),∀r∈Ioo lo (2*ρ),∀r'∈Ioo lo (2*ρ),|g t (r,φ)-g t (r',φ)|≤(1/100:ℝ)*|r-r'|)
    (n:M→E3)(nc:Continuous n)(units:∀q,TubeUnitNormalAt Y q (n q))
    (tr:∀q:M,∀r∈Icc lo (2*ρ),∀φ h:ℝ,|h|<μ → Y q=otherHalfBandMap (r,φ,h) → n q 2≠0):
    ∃q∈V,‖coordinateToEuclidean (Y q)‖∈Ioo (7*ρ/4) (15*ρ/8) ∧ Y q 2< -H/4:=by
  have pre:lo<77*ρ/64:=by nlinarith only [inRad,mul_lt_mul_of_pos_right otherHalfCs_gt_two lp,rp]
  have ctr(x:E3):inner ℝ verticalUnit x=x 2:=by rw [EuclideanSpace.inner_eq_star_dotProduct];simp [verticalUnit,dotProduct,Fin.sum_univ_three]
  have un:‖(verticalUnit:E3)‖=1:=by
    have hsq:‖(verticalUnit:E3)‖^2=1:=by rw [←real_inner_self_eq_norm_sq,ctr];rfl
    nlinarith only [hsq,norm_nonneg (verticalUnit:E3)]
  let off:=(-H/4) • (verticalUnit:E3)
  have dot:inner ℝ verticalUnit off= -H/4:=by
    change inner ℝ verticalUnit ((-H/4) • (verticalUnit:E3))=_
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,un];ring
  obtain ⟨ν,νc,νunit,up,trans⟩:=a_global_orientation_of_the_original_unit_normal_is_up_along_the_entire_continuous_primary_colding_minicozzi_graph_and_nonzero_on_all_its_intermediate_sheets Y emb.isEmbedding n nc units sheets (fun x hx=>⟨(main x hx).1,by obtain ⟨q,_,eq⟩:=(main x hx).2;exact ⟨q,eq⟩⟩) tr
  by_contra! no
  have half(q:M)(qv:q∈V)(shell:‖coordinateToEuclidean (Y q)‖∈Ioo (7*ρ/4) (15*ρ/8))(_south:Y q 2≤μ):0 ≤ inner ℝ verticalUnit (coordinateToEuclidean (Y q)-off):=by
    rw [inner_sub_right,dot,ctr]
    exact sub_nonneg.mpr (no q qv shell)
  apply ns
  exact (an_outer_spherical_shell_halfspace_bound_only_on_the_south_facing_material_of_one_actual_disk_forces_the_colding_minicozzi_other_half_conclusion (Y:=Y) emb paths reg min op K boundary m1 sheets rp inRad le_rfl (by simp) two fence
    (fun x hx=>(main x hx).2) mid whole νc.continuousOn (fun q _=>νunit q) (fun x hx q _ h=>up x hx q h) (fun t x hx q _ h=>trans t x hx q h)
    Hp HM un (by rw [sub_self,norm_zero];unfold otherHalfLemmaBTiltMax;norm_num) half μp μH (by rw [dot,abs_of_nonpos (by linarith only [Hp]:-H/4≤0)];linarith only [Hp])
    (by rw [sub_self,norm_zero,mul_zero];linarith only [Hp]) hR (fun x hx=>(main x hx).1.le) lip
    (fun t v hv w hw=>lipg t _ (by constructor <;> linarith only [Real.pi_pos]) v ⟨pre.trans_le hv.1,by linarith only [hv.2,rp]⟩ w ⟨pre.trans_le hw.1,by linarith only [hw.2,rp]⟩)).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_calibrated_complete_colding_minicozzi_band_in_one_actual_disk_with_multiple_interleaving_sheets_forces_a_deep_southern_material_point_in_the_prescribed_outer_spherical_shell
