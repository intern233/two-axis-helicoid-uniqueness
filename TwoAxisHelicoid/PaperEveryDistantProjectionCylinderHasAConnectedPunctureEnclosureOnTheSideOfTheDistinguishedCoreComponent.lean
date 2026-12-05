import TwoAxisHelicoid.PaperASingleContinuousSeparatingLevelHasAConnectedEssentialContinuumOnItsActualLevel
import TwoAxisHelicoid.PaperTheProperProjectedCylinderExhaustionInEveryGenuinePunctureCoordinateHasConnectedEnclosuresOnAllHighLevels
import TwoAxisHelicoid.PaperOpenBallComponentFrontierRadius
import TwoAxisHelicoid.PaperExhaustionByDistinguishedBallComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The cylinder can be cut off to a single core-containing material component of the
observation ball. Its exact radius-one locus in that component still separates the puncture. -/
theorem high_projection_cylinders_have_a_connected_enclosure_in_the_core_containing_component
    (s:PaperSurface)(core:s.carrier){M:Type*}[TopologicalSpace M](j:s.carrier≃ₜM)(E:PuncturedComplexEnd M)
    {n:E3}(un:‖n‖=1){δ:ℝ}(dp:0<δ):
    let X:=coordinateToEuclidean ∘ s.position
    ∃b>0,∀a:ℝ,0<a→a<b→let Y:=fun q:s.carrier=>a • X q
      let V:=connectedComponentIn (Y ⁻¹' ball 0 4) core
      ∃D B:Set ℂ,IsOpen D ∧ 0∈D ∧ closure D⊆ball 0 δ ∧ IsCompact B ∧ IsConnected B ∧
        frontier D⊆B ∧ ∀z∈B,z∈E.coord.target ∧ ‖z‖<δ ∧
          j.symm (E.coord.symm z)∈V ∧ originalProjectionCylinderRadius un (Y (j.symm (E.coord.symm z)))=1:=by
  classical
  intro X
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have proper:IsProperMap (X ∘ j.symm):=emb.isProperMap.comp j.symm.isProperMap
  let m:=j.symm ∘ E.coord.symm
  let r:=min δ E.radius/2
  have rp:0<r:=half_pos (lt_min dp E.radius_pos)
  have rR:r<E.radius:=(half_lt_self (lt_min dp E.radius_pos)).trans_le (min_le_right _ _)
  have src:sphere (0:ℂ) r⊆E.coord.target:=by
    intro z hz
    have eq:=mem_sphere_zero_iff_norm.mp hz
    exact E.mem_target_of_ball_ne (mem_ball_zero_iff.mpr (eq ▸ rR)) (norm_pos_iff.mp (eq.symm ▸ rp))
  have cm:ContinuousOn m E.coord.target:=j.symm.continuous.comp_continuousOn E.coord.symm.continuousOn
  let C:=m '' sphere (0:ℂ) r
  have cc:IsCompact C:=(isCompact_sphere (0:ℂ) r).image_of_continuousOn (cm.mono src)
  obtain ⟨B,bp,sub⟩:=compact_set_eventually_in_distinguished_ball_component X emb.continuous core cc
  obtain ⟨t,bound⟩:=(cc.image emb.continuous).isBounded.exists_norm_le
  let H:=max (max B (2*t)) 1+1
  have hp:0<H:=by dsimp [H];linarith only [le_max_right (max B (2*t)) (1:ℝ)]
  refine ⟨H⁻¹,inv_pos.mpr hp,?_⟩
  intro a ap small Y V
  have h:H<a⁻¹:=(lt_inv_comm₀ hp ap).mpr small
  have large:B≤a⁻¹:=by dsimp [H] at h;linarith only [h,le_max_left B (2*t),le_max_left (max B (2*t)) (1:ℝ)]
  have little:2*t<a⁻¹:=by dsimp [H] at h;linarith only [h,le_max_right B (2*t),le_max_left (max B (2*t)) (1:ℝ)]
  have cy:Continuous Y:=emb.continuous.const_smul a
  have cv:IsOpen V:=(isOpen_ball.preimage cy).connectedComponentIn
  have smallC(q)(hq:q∈C):‖Y q‖<1/2:=by
    have u:=bound _ (mem_image_of_mem X hq)
    have mlt:=mul_lt_mul_of_pos_left little ap
    rw [mul_inv_cancel₀ ap.ne'] at mlt
    change ‖a • X q‖<1/2
    rw [norm_smul,Real.norm_of_nonneg ap.le]
    nlinarith only [mul_le_mul_of_nonneg_left u ap.le,mlt]
  have inside:C⊆V:=(sub _ large).trans (connectedComponentIn_mono core (by
    intro q hq
    have hq':‖X q‖<a⁻¹:=mem_ball_zero_iff.mp hq
    apply mem_ball_zero_iff.mpr
    change ‖a • X q‖<4
    rw [norm_smul,Real.norm_of_nonneg ap.le]
    have w:a*‖X q‖<a*a⁻¹:=mul_lt_mul_of_pos_left hq' ap
    rw [mul_inv_cancel₀ ap.ne'] at w;linarith))
  let F:=originalProjectionCylinderRadius un
  obtain ⟨fc,bounds,_⟩:=original_projection_cylinder_radius_bounds un
  let g:=V.piecewise (fun q=>min (2:ℝ) (F (Y q))) (fun _=>2)
  have cg:Continuous g:=Continuous.piecewise (by
    intro q frontier
    have rr:=open_physical_ball_component_frontier_radius Y cy core 4 frontier
    have lo:‖Y q‖≤2*F (Y q):=(bounds _).1
    exact min_eq_left (by linarith)) (continuous_const.min (fc.comp cy)) continuous_const
  have plane:{z:ℂ|z≠0 ∧ ‖z‖<E.radius}=E.coord.target:=by
    rw [E.target_eq];ext z;change (z≠0 ∧ ‖z‖<E.radius)↔z∈ball 0 E.radius ∧ z∉{0}
    simp only [mem_ball_zero_iff,mem_singleton_iff];exact and_comm
  have cont:ContinuousOn (g ∘ m) {z:ℂ|z≠0 ∧ ‖z‖<E.radius}:=plane ▸ cg.comp_continuousOn cm
  have far:Tendsto (fun z:ℂ=>‖X (m z)‖) (𝓝[≠] 0) atTop:=
    tendsto_norm_cocompact_atTop.comp (((isProperMap_iff_tendsto_cocompact.mp proper).2).comp E.from_zero)
  have near:∀ᶠ z in 𝓝[≠] (0:ℂ),(1:ℝ)<(g ∘ m) z:=by
    filter_upwards [far.eventually (eventually_gt_atTop (4/a))] with z big
    have huge:4<‖Y (m z)‖:=by
      change 4<‖a • X (m z)‖
      rw [norm_smul,Real.norm_of_nonneg ap.le,mul_comm]
      exact (div_lt_iff₀ ap).mp big
    have out:m z∉V:=fun v=>huge.not_ge (mem_ball_zero_iff.mp (connectedComponentIn_subset (Y ⁻¹' ball 0 4) core v)).le
    simp [Function.comp_apply,g,out]
  have outer(z:ℂ)(hz:z∈sphere 0 r):(g ∘ m) z<1:=by
    have inC:=mem_image_of_mem m hz
    have lo:=smallC _ inC
    have le:F (Y (m z))≤2*‖Y (m z)‖:=(bounds _).2
    change g (m z)<1
    rw [show g (m z)=min 2 (F (Y (m z))) from Set.piecewise_eq_of_mem _ _ _ (inside inC)]
    exact (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨D,B,op,owns,bd,kb,conn,edge,actual⟩:=one_continuous_level_between_a_whole_outer_circle_and_the_puncture_has_a_connected_enclosing_continuum
    E.radius_pos (g ∘ m) cont dp 1 near outer
  refine ⟨D,B,op,owns,bd,kb,conn,edge,?_⟩
  intro z zb
  obtain ⟨zn,zs,value⟩:=actual z zb
  change g (m z)=1 at value
  have inz:m z∈V:=by by_contra out;simp [g,out] at value
  change V.piecewise _ _ (m z)=1 at value
  rw [Set.piecewise_eq_of_mem _ _ _ inz] at value
  have eq:F (Y (m z))=1:=by
    rcases le_total (2:ℝ) (F (Y (m z))) with hi|lo
    · rw [min_eq_left hi] at value;norm_num at value
    · rwa [min_eq_right lo] at value
  exact ⟨E.mem_target_of_ball_ne (mem_ball_zero_iff.mpr (zs.trans_le (min_le_right _ _))) zn,zs.trans_le (min_le_left _ _),inz,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.high_projection_cylinders_have_a_connected_enclosure_in_the_core_containing_component
