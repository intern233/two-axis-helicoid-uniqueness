import TwoAxisHelicoid.PaperAllActualMaterialInOneUniformNeighborhoodOfAnyCompactConnectedPartOfTheOriginalCurvatureColumnCanBeJoinedInsideEveryPrescribedOpenCorridorAroundThatPart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The original path has hot endpoints and visits every intermediate
actual height without ever leaving the prescribed physical corridor. -/
theorem RawEndLimit.one_actual_material_path_with_genuinely_hot_endpoints_realizes_all_intermediate_physical_heights_in_any_corridor_around_a_preconnected_piece_of_its_singular_column
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){K O:Set E3}(connected:IsPreconnected K)
    (ks:K⊆D.P)(op:IsOpen O)(ko:K⊆O){x y:E3}(xk:x∈K)(yk:y∈K){h:E3→ℝ}(hc:Continuous h)
    {A B:ℝ}(lo:h x<A)(hi:B<h y)(threshold:ℝ):
    let Y:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀ᶠ i in (D.l:Filter ℕ),∃p q:s.carrier,
      threshold*a i<surfaceCurvatureScale s.position p ∧ threshold*a i<surfaceCurvatureScale s.position q ∧
      ∃γ:Path p q,(∀t:unitInterval,Y i (γ t)∈O) ∧ ∀v∈Icc A B,∃t:unitInterval,h (Y i (γ t))=v := by
  intro Y
  obtain ⟨r,rp,t,tp,join⟩:=D.all_original_samples_near_any_two_points_of_a_preconnected_part_of_the_curvature_singular_set_can_be_joined_inside_every_open_spatial_corridor_containing_it connected ks op ko xk yk
  let V:=ball x r ∩ {z:E3|h z<A}
  let W:=ball y t ∩ {z:E3|B<h z}
  have vx:V∈𝓝 x:=inter_mem (ball_mem_nhds _ rp) ((isOpen_lt hc continuous_const).mem_nhds lo)
  have wy:W∈𝓝 y:=inter_mem (ball_mem_nhds _ tp) ((isOpen_lt continuous_const hc).mem_nhds hi)
  have heat (i:ℕ)(q:s.carrier) :
      surfaceCurvatureScale (fun q=>a i • s.position q) q=surfaceCurvatureScale s.position q/a i := by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (D.atlas.positive i) 0 q
  filter_upwards [join,D.finer (D.singular x (ks xk) V vx threshold),D.finer (D.singular y (ks yk) W wy threshold)] with i law ⟨p,px,hotP⟩ ⟨q,qy,hotQ⟩
  obtain ⟨γ,stay⟩:=law p q px.1 qy.1
  rw [heat] at hotP hotQ
  refine ⟨p,q,(lt_div_iff₀ (D.atlas.positive i)).mp hotP,(lt_div_iff₀ (D.atlas.positive i)).mp hotQ,γ,stay,?_⟩
  intro v vr
  have cont:Continuous (fun t=>h (Y i (γ t))):=hc.comp (((continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)).comp γ.continuous)
  have low:h (Y i (γ 0))≤v:=by rw [γ.source];exact px.2.le.trans vr.1
  have high:v≤h (Y i (γ 1)):=by rw [γ.target];exact vr.2.trans qy.2.le
  exact intermediate_value_univ (f:=fun t=>h (Y i (γ t))) 0 1 cont ⟨low,high⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.one_actual_material_path_with_genuinely_hot_endpoints_realizes_all_intermediate_physical_heights_in_any_corridor_around_a_preconnected_piece_of_its_singular_column
