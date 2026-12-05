import TwoAxisHelicoid.PaperSingleFlatDiskCurvature
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff
/-- The one-sided estimate for a single shallow barrier in a freely chosen
normal-plane parameter. It controls all material sheets in the interior ball. -/
theorem one_shallow_material_graph_in_normal_projection_coordinates_bounds_curvature_on_every_nearby_sheet
    (s:PaperSurface):
    ∃ε B:ℝ,0<ε ∧ ε≤1 ∧ 0<B ∧ ∀{m:E3}(unit:‖m‖=1){a r R:ℝ},0<a→0<r→
      ∀y:E3,a*B+12*r≤‖y‖→‖y‖+12*r≤R→
      ∀(φ:ℂ→s.carrier)(g:ℂ→ℝ),ContinuousOn φ (ball 0 R)→
      (∀z∈ball (0:ℂ) R,ContDiffAt ℝ ∞ g z)→
      (∀z∈ball (0:ℂ) R,|g z-inner ℝ y m|≤ε*r/8)→
      (∀z∈ball (0:ℂ) R,a • coordinateToEuclidean (s.position (φ z))=concentrationPlaneInclusion unit z+g z • m)→
      ∀p:s.carrier,dist (a • coordinateToEuclidean (s.position p)) y<ε*r/4 →
        surfaceCurvatureScale (fun q=>a • s.position q) p≤1/r:=by
  obtain ⟨ε,B,ep,el,bp,estimate⟩:=dilated_surface_curvature_of_single_shallow_graph s
  refine ⟨ε,B,ep,el,bp,?_⟩
  intro m unit a r R ap rp y far room φ g cf smooth shallow graph
  let P:=concentrationPlaneProjection unit
  let J:=concentrationPlaneInclusion unit
  let c:=inner ℝ y m
  obtain ⟨T,orth,axis,height⟩:=exists_orthogonal_frame_sending_normal_to_e3 unit
  let w:ℂ:=spatialGraphProjection 0 1 (T y.ofLp)
  let E:=fun z:ℂ=>coordinateToEuclidean (T.symm ![z.re,z.im,c])
  let F:=fun z:ℂ=>P (E z)
  have base:E w=y:=by
    have eq:(![w.re,w.im,c]:Fin 3→ℝ)=T y.ofLp:=by
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact (height y).symm
    change coordinateToEuclidean (T.symm _)=y
    rw [eq,T.symm_apply_apply];rfl
  have ct:ContDiff ℝ ∞ (fun z:ℂ=>(![z.re,z.im,c]:Fin 3→ℝ)):=by
    apply contDiff_pi.mpr;intro j;fin_cases j
    · exact Complex.reCLM.contDiff
    · exact Complex.imCLM.contDiff
    · exact contDiff_const
  have fsm:ContDiff ℝ ∞ F:=P.contDiff.comp (coordinateToEuclidean.contDiff.comp (T.symm.contDiff.comp ct))
  have inside:MapsTo F (ball w (12*r)) (ball 0 R):=by
    intro z hz
    have dis:dist (E z) y=dist z w:=by rw [←base];exact rotated_flat_slice_distance T orth c z w
    have tri:=dist_triangle (E z) y 0
    rw [dis,dist_zero_right,dist_zero_right] at tri
    apply mem_ball_zero_iff.mpr
    exact ((concentrationPlaneProjection_properties unit).2.2.1 _).trans_lt (by linarith only [tri,mem_ball.mp hz,room])
  refine estimate a r ap rp y far T orth (φ ∘ F) (g ∘ F) (cf.comp fsm.continuous.continuousOn inside)
    (fun z hz=>(smooth _ (inside hz)).comp z fsm.contDiffAt) (fun z hz=>by simpa only [Function.comp_apply,height] using shallow _ (inside hz)) ?_
  intro z hz
  have proj:J (F z)=E z-c • m:=by
    have he:inner ℝ (E z) m=c:=by rw [←height];change (T (T.symm _)) 2=c;simp
    rw [←he]
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto (E z))):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have axis':T m.ofLp=(![0,0,1]:Fin 3→ℝ):=by rw [←axis,T.apply_symm_apply]
  have conv:E z=coordinateToEuclidean (T.symm ![z.re,z.im,c]):=rfl
  have fromGraph:=graph (F z) (inside hz)
  change a • coordinateToEuclidean (s.position (φ (F z)))=J (F z)+g (F z) • m at fromGraph
  rw [proj,conv] at fromGraph
  have data:=congrArg (fun v:E3=>T v.ofLp) fromGraph
  change T (a • s.position (φ (F z)))=T (T.symm ![z.re,z.im,c]-c • m.ofLp+g (F z) • m.ofLp) at data
  simp only [map_add,map_sub,map_smul,T.apply_symm_apply,axis'] at data
  change T (a • s.position (φ (F z)))=![z.re,z.im,g (F z)]
  rw [map_smul,data]
  ext i
  fin_cases i <;> simp [Matrix.cons_val_zero,Matrix.cons_val_one]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_shallow_material_graph_in_normal_projection_coordinates_bounds_curvature_on_every_nearby_sheet
