import TwoAxisHelicoid.PaperTheInfiniteFixedFrameOriginalMaterialSpiralHasOneCanonicalPhysicalLogHeightAllOfWhoseInteriorGermsAndCartesianSlopesCoincideWithEveryContainingFiniteRadialTruncation
import TwoAxisHelicoid.PaperTheCanonicalLogarithmicCartesianGradientsAroundEveryAngularCircleInEveryTrueOriginalFixedFrameRectangleHaveArbitrarilySmallDiameterSimultaneouslyOverItsEntireRadialHorizon

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace ContDiff

def originalInfiniteSpiralLogDomain (B:ℝ):Set ℂ:={z|0<z.re ∧ z.im∈Ioo 0 (2*Real.pi*B)}

theorem every_actual_infinite_original_fixed_frame_spiral_has_one_true_analytic_minimal_log_height_and_its_cartesian_slope_is_read_from_the_physical_normal_throughout_its_whole_open_halfstrip
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a B ε:ℝ}(ap:0<a)(bp:0≤B)(ep:0≤ε)(small:ε≤1/16)
    {m:E3}(unit:‖m‖=1)(F:C(Ici (1:ℝ) × Icc (0:ℝ) B,s.carrier)):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun v:s.carrier=>a • X v
    let h:=originalInfiniteSpiralLogHeight s F a m
    let p:=materialCartesianSlopeOfLogHeight h 1
    (∀(r:Ici (1:ℝ))(t:Icc (0:ℝ) B),concentrationPlaneProjection unit (Y (F (r,t)))=r.val • orientationRay (t.val:OrientationCircle) ∧
      (‖N (X (F (r,t)))-m‖≤2*ε ∨ ‖N (X (F (r,t)))+m‖≤2*ε)) →
      ∀z∈originalInfiniteSpiralLogDomain B,AnalyticAt ℝ h z ∧ SublinearSepLogMinimal h z ∧
        coordinateMeanCurvature (logarithmicGraph h) z=0 ∧ ‖p z‖≤4*ε ∧
        ∃(r:Ici (1:ℝ))(t:Icc (0:ℝ) B),r.val=Real.exp z.re ∧ t.val=z.im/(2*Real.pi) ∧
          h z=inner ℝ (Y (F (r,t))) m ∧ p z=cartesianSlopeFromPhysicalNormal unit (N (X (F (r,t)))):=by
  intro X Y h p marks z inside
  let R:=Real.exp (z.re+1)
  have rp:0<R:=Real.exp_pos _
  have zpos:0<z.re:=inside.1
  have r1:1≤R:=Real.one_le_exp_iff.mpr (by linarith)
  have win:z∈originalFixedFrameLogDomain R B:=by
    exact ⟨⟨zpos,by change z.re<Real.log (Real.exp (z.re+1));rw [Real.log_exp];linarith⟩,inside.2⟩
  let f:=originalInfiniteSpiralTruncation F R
  let Y':=originalFixedFrameLogHeight s f a m
  let rad(r:Icc (1:ℝ) R):Ici (1:ℝ):=⟨r.val,r.property.1⟩
  have base:=every_true_fixed_frame_original_material_rectangle_has_one_normalized_dominant_horizontal_coordinate_with_the_true_log_minimal_height_and_holomorphic_gauss_field s normal ap r1 bp ep small unit f (fun r t=>(marks (rad r) t).1) (fun r t=>(marks (rad r) t).2) 0 0
  obtain ⟨_,_,field⟩:=base
  obtain ⟨an,pde,_,size,proj,_⟩:=field z win
  have mean:=the_canonical_logarithmic_height_of_a_true_fixed_frame_original_material_rectangle_has_zero_actual_spatial_mean_curvature_at_each_interior_parameter s normal ap r1 bp ep (by linarith) unit f (fun r t=>(marks (rad r) t).1) (fun r t=>(marks (rad r) t).2) z win
  obtain ⟨eq,slopes⟩:=originalInfiniteSpiralLogHeight_and_cartesian_slope_agree_on_every_finite_open_truncation s F a m rp win
  change h=ᶠ[𝓝 z] Y' at eq
  change p z=materialCartesianSlopeOfLogHeight Y' 1 z at slopes
  have localMinimal:SublinearSepLogMinimal h z:=by
    have W:sublinearSepLogWeight h=ᶠ[𝓝 z] sublinearSepLogWeight Y':=by
      filter_upwards [eq.eventually_nhds] with w ev
      have ev' : h=ᶠ[𝓝 w] Y':=ev
      unfold sublinearSepLogWeight;rw [ev'.fderiv_eq]
    have XX:sublinearSepLogFluxX h=ᶠ[𝓝 z] sublinearSepLogFluxX Y':=by
      filter_upwards [eq.eventually_nhds,W] with w e b
      have e' : h=ᶠ[𝓝 w] Y':=e
      unfold sublinearSepLogFluxX;rw [e'.fderiv_eq,b]
    have YY:sublinearSepLogFluxY h=ᶠ[𝓝 z] sublinearSepLogFluxY Y':=by
      filter_upwards [eq.eventually_nhds,W] with w e b
      have e' : h=ᶠ[𝓝 w] Y':=e
      unfold sublinearSepLogFluxY;rw [e'.fderiv_eq,b]
    unfold SublinearSepLogMinimal;rw [XX.fderiv_eq,YY.fderiv_eq];exact pde
  have graphs:logarithmicGraph h=ᶠ[𝓝 z] logarithmicGraph Y':=by filter_upwards [eq] with w ew;simp only [logarithmicGraph,ew]
  refine ⟨an.congr eq.symm,localMinimal,(coordinateMeanCurvature_congr graphs).trans mean,slopes ▸ size,?_⟩
  let close:=originalFixedFrameLogDomain_subset_closed rp win
  let r:Icc (1:ℝ) R:=⟨Real.exp z.re,close.1⟩
  let t:Icc (0:ℝ) B:=⟨z.im/(2*Real.pi),close.2⟩
  have tr:=(near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small unit (marks (rad r) t).2).1
  have nz:inner ℝ (N (X (F (rad r,t)))) m≠0:=by intro no;rw [no,abs_zero] at tr;linarith only [tr,small]
  exact ⟨rad r,t,rfl,rfl,eq.self_of_nhds.trans (originalFixedFrameLogHeight_at_closed_parameter s f a m close),slopes.trans (the_fixed_frame_normal_slope_identity_recovers_the_cartesian_gradient_from_either_orientation unit nz (proj close)).symm⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_infinite_original_fixed_frame_spiral_has_one_true_analytic_minimal_log_height_and_its_cartesian_slope_is_read_from_the_physical_normal_throughout_its_whole_open_halfstrip
