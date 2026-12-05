import TwoAxisHelicoid.PaperAllMaterialSheetsWithinAnyFixedCurvatureRadiusEnterOneTrueDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

theorem a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball :
    ∃P>0,∀s:PaperSurface,∃B>0,∀a>0,∀ρ>0,∀p:s.carrier,
      let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
      let Y:=fun w:s.carrier=>a • s.position w
      a*B+P*ρ≤‖X p‖ → 1≤ρ*surfaceCurvatureScale Y p →
      ∀q:s.carrier,dist (X q) (X p)<ρ → q∈connectedComponentIn (X ⁻¹' ball (X p) (P*ρ)) p:=by
  obtain ⟨P,pp,all⟩:=all_original_sheets_within_a_fixed_curvature_radius_enter_one_actual_component 1 zero_lt_one
  refine ⟨P,pp,?_⟩
  intro s
  obtain ⟨B,bp,control⟩:=all s
  refine ⟨B,bp,?_⟩
  intro a ap ρ rp p X Y far large q close
  let b:=a/ρ
  let Z:=fun w:s.carrier=>b • coordinateToEuclidean (s.position w)
  let F:=fun w:s.carrier=>b • s.position w
  have bpos:0<b:=div_pos ap rp
  have space(u:s.carrier):Z u=ρ⁻¹ • X u:=by dsimp [Z,X,b];rw [smul_smul,div_eq_inv_mul]
  have scale(u v:s.carrier):dist (Z u) (Z v)=dist (X u) (X v)/ρ:=by rw [space,space,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr rp).le,div_eq_inv_mul]
  have cur:surfaceCurvatureScale F p=ρ*surfaceCurvatureScale Y p:=by
    have h:=positive_surface_dilation_curvature s.regular_charts s.minimal bpos 0 p
    have h':=positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 p
    simp only [sub_zero] at h h'
    rw [show surfaceCurvatureScale F p=surfaceCurvatureScale s.position p/b from h,
      show surfaceCurvatureScale Y p=surfaceCurvatureScale s.position p/a from h']
    dsimp [b];field_simp
  have far':b*B+P≤‖Z p‖:=by
    rw [space,norm_smul,Real.norm_of_nonneg (inv_pos.mpr rp).le,←div_eq_inv_mul,le_div_iff₀ rp]
    simpa only [b,add_mul,show a/ρ*B*ρ=a*B by field_simp] using far
  have near:dist (Z q) (Z p)<1:=by rw [scale,div_lt_one rp];exact close
  have merged:=control b bpos p far' (cur.symm ▸ large) q near
  have sets:Z ⁻¹' ball (Z p) P=X ⁻¹' ball (X p) (P*ρ):=by
    ext u;change dist _ _<P ↔ dist _ _<P*ρ;rw [scale,div_lt_iff₀ rp]
  change q∈connectedComponentIn (Z ⁻¹' ball (Z p) P) p at merged
  rwa [sets] at merged

theorem connected_material_component_meeting_a_graph_patch_is_trapped
    {M:Type*}[TopologicalSpace M][T2Space M](X:M→E3)(F:ℂ→M){p:M}{e:ℂ}{R b:ℝ}
    (bp:0<b)(cont:ContinuousOn F (closedBall e R))(op:IsOpen (F '' ball e R))
    (meeting:∃z∈ball e R,F z∈connectedComponentIn (X ⁻¹' ball (X p) b) p)
    (away:∀z∈sphere e R,b≤dist (X (F z)) (X p)):
    p∈F '' ball e R:=by
  let O:=F '' ball e R
  let K:=F '' closedBall e R
  let C:=connectedComponentIn (X ⁻¹' ball (X p) b) p
  have compact:IsCompact K:=(isCompact_closedBall _ _).image_of_continuousOn cont
  have inc:O⊆K:=image_mono ball_subset_closedBall
  have dis:C∩(K∩Oᶜ)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨near,⟨z,hz,rfl⟩,out⟩
    have edge:z∈sphere e R:=mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz) (le_of_not_gt (fun h=>out ⟨z,mem_ball.mpr h,rfl⟩)))
    exact (away z edge).not_gt (show dist (X (F z)) (X p)<b from connectedComponentIn_subset (X ⁻¹' ball (X p) b) p near)
  have cov:C⊆K∪Oᶜ:=fun y _=>by by_cases h:y∈O;exact Or.inl (inc h);exact Or.inr h
  obtain ⟨z,hz,inC⟩:=meeting
  have trap:C⊆K:=(isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn K Oᶜ compact.isClosed op.isClosed_compl cov dis).resolve_right
    (fun outside=>outside inC ⟨z,hz,rfl⟩)
  have pp:p∈C:=mem_connectedComponentIn (mem_ball_self bp)
  by_contra no
  have bad:p∈C∩(K∩Oᶜ):=⟨pp,trap pp,no⟩
  rw [dis] at bad
  exact bad
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball
#print axioms TwoAxisHelicoid.Paper.connected_material_component_meeting_a_graph_patch_is_trapped

