import TwoAxisHelicoid.PaperTheInfiniteFixedFrameOriginalMaterialSpiralHasOneCanonicalPhysicalLogHeightAllOfWhoseInteriorGermsAndCartesianSlopesCoincideWithEveryContainingFiniteRadialTruncation
import TwoAxisHelicoid.PaperEveryOriginalUnmarkedEmbeddedMinimalPuncturedTorusHasOneExactFixedPlaneOnWhichItsEntireProperlyEmbeddedOrderedMultiturnSpiralsExtendToInfinityWithAllNormalsAndRadiusWeightedCurvaturesUniformlyFlattening

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- There is no outer cutoff or outer-collar hypothesis for the canonical
height of one genuine infinite physical spiral. Its material row and
its measured inner height remain fixed as the radius tends to infinity. -/
theorem for_one_genuine_infinite_original_fixed_frame_material_spiral_its_canonical_logarithmic_one_turn_height_and_cartesian_slope_jump_obey_the_same_fourth_root_and_three_quarters_estimates_to_infinity :
    ∃W>0,∃C>0,∀(s:PaperSurface){N:E3→E3},IsGeometricUnitNormalField s.image N →
    ∀{a B ε ζ S:ℝ},0<a→0≤B→0≤ε→ε≤1/16→∀{m:E3}(mu:‖m‖=1)
      (F:C(Ici (1:ℝ) × Icc (0:ℝ) B,s.carrier)),
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun p:s.carrier=>a • X p
    let H:=fun (r:Ici (1:ℝ))(y:Icc (0:ℝ) B)=>inner ℝ (Y (F (r,y))) m
    let k:=2*Real.pi
    let b:=k • I
    let h:=originalInfiniteSpiralLogHeight s F a m
    let p:=materialCartesianSlopeOfLogHeight h 1
    (∀r y,concentrationPlaneProjection mu (Y (F (r,y)))=r.val • orientationRay (y.val:OrientationCircle) ∧
      (r.val≤S→|H r y|<ζ) ∧ (‖N (X (F (r,y)))-m‖≤2*ε ∨ ‖N (X (F (r,y)))+m‖≤2*ε)) →
    ((∀r y y',y'.val=y.val+1→H r y<H r y') ∨ (∀r y y',y'.val=y.val+1→H r y'<H r y)) →
    ∀x₀ x θ:ℝ,W<x₀→x₀≤x→W<θ→θ+W<k*B-k→Real.exp x₀≤S →
      let z:ℂ:=⟨x,θ⟩
      |h (z+b)-h z| ≤ minimalGraphSeparationHarnackConstant^2*Real.exp ((x-x₀)/4)*(2*ζ) ∧
        ‖p (z+b)-p z‖≤C*((2*ζ)/Real.exp x₀)*Real.exp (-(3/4)*(x-x₀)):=by
  obtain ⟨W,wp,C,cp,estimate⟩:=on_the_actual_fixed_frame_original_material_rectangle_the_canonical_one_turn_gap_and_cartesian_slope_jump_obey_fourth_root_growth_and_three_quarters_decay_from_its_arbitrarily_thin_inner_window
  refine ⟨W,wp,C,cp,?_⟩
  intro s N normal a B ε ζ S ap bp ep es m mu F X Y H k b h p marks order x₀ x θ inner inc bot top thin z
  let R:=Real.exp (x+W+1)
  have rp:0<R:=Real.exp_pos _
  have r1:1≤R:=Real.one_le_exp_iff.mpr (by linarith only [wp,inner,inc])
  have lr:Real.log R=x+W+1:=Real.log_exp _
  have roomy:x+W<Real.log R:=by rw [lr];linarith
  let f:=originalInfiniteSpiralTruncation F R
  let toRad(r:Icc (1:ℝ) R):Ici (1:ℝ):=⟨r.val,r.property.1⟩
  have data:=estimate s normal ap r1 bp ep es mu f (fun r y=>marks (toRad r) y) (order.imp (fun up r=>up (toRad r)) (fun down r=>down (toRad r))) x₀ x θ inner inc roomy bot top thin
  have br:b.re=0:=by simp [b]
  have bi:b.im=k:=by simp [b]
  have kp:0<k:=by dsimp [k];positivity
  have zs:z∈originalFixedFrameLogDomain R B:=⟨⟨(wp.trans inner).trans_le inc,by change x<Real.log R;linarith only [roomy,wp]⟩,wp.trans bot,by change θ<k*B;linarith only [top,kp,wp]⟩
  have ts:z+b∈originalFixedFrameLogDomain R B:=by
    change (z+b).re∈Ioo 0 (Real.log R) ∧ (z+b).im∈Ioo 0 (k*B)
    rw [add_re,br,add_zero,add_im,bi]
    exact ⟨zs.1,by change 0<θ+k;linarith,by change θ+k<k*B;linarith only [top,wp]⟩
  obtain ⟨raw,slope⟩:=originalInfiniteSpiralLogHeight_and_cartesian_slope_agree_on_every_finite_open_truncation s F a m rp zs
  obtain ⟨raw',slope'⟩:=originalInfiniteSpiralLogHeight_and_cartesian_slope_agree_on_every_finite_open_truncation s F a m rp ts
  rw [show h z=_ from raw.self_of_nhds,show h (z+b)=_ from raw'.self_of_nhds,show p z=_ from slope,show p (z+b)=_ from slope']
  exact data

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_one_genuine_infinite_original_fixed_frame_material_spiral_its_canonical_logarithmic_one_turn_height_and_cartesian_slope_jump_obey_the_same_fourth_root_and_three_quarters_estimates_to_infinity
