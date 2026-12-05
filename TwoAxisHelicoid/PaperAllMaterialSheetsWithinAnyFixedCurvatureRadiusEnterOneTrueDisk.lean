import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At a scaled original point with principal curvature at least one,
every original sample within a prescribed spatial radius belongs to its
single actual sphere-cut component in a uniformly larger ball. -/
theorem all_original_sheets_within_a_fixed_curvature_radius_enter_one_actual_component
    (T:ℝ)(tp:0<T):
    ∃P>0,∀s:PaperSurface,∃B>0,∀b>0,∀p:s.carrier,
      let X:=fun w:s.carrier=>b • coordinateToEuclidean (s.position w)
      let Y:=fun w:s.carrier=>b • s.position w
      b*B+P≤‖X p‖ → 1≤ surfaceCurvatureScale Y p →
      ∀w:s.carrier,dist (X w) (X p)<T → w∈connectedComponentIn (X ⁻¹' ball (X p) P) p:=by
  obtain ⟨k,A,kp,_,A1,est⟩:=paper_unconditional_two_near_sheets_estimate
  let r:=2+T/k
  have r1:1<r:=by dsimp [r];linarith [div_pos tp kp]
  have rp:0<r:=zero_lt_one.trans r1
  have Ap:=zero_lt_one.trans A1
  let P:=8*(A*r)
  have Ar:r<A*r:=by simpa only [one_mul] using mul_lt_mul_of_pos_right A1 rp
  have inside:T<k*r:=by dsimp [r];field_simp;linarith
  refine ⟨P,by dsimp [P];positivity,?_⟩
  intro s
  obtain ⟨B,Bp,cut⟩:=paper_dilated_transverse_ball_disks s
  refine ⟨B,Bp,?_⟩
  intro b bp p X Y far cur w hit
  have distanced:b*B+8*(A*r)≤‖X p‖:=far
  have xeq:coordinateToEuclidean ∘ Y=X:=funext fun w=>map_smul _ _ _
  have transverse (d:E3)(v:ℝ)(vp:0<v)(margin:b*B+5*v≤‖d‖):
      ∃t∈Ioo (4*v) (5*v),TransverseDiskCutAt Y d t:=by
    obtain ⟨t,range,all⟩:=cut b bp v vp d margin
    refine ⟨t,range,?_⟩
    unfold TransverseDiskCutAt
    change (_ ∧ _);rw [xeq];exact all
  obtain ⟨t,ts,cutT⟩:=transverse (X p) (A*r) (mul_pos Ap rp) (by linarith)
  have joined(w:s.carrier)(qq:s.carrier):Joined w qq:=by
    let _:=punctured_torus_is_path_connected s.modelTorus
    let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
    exact PathConnectedSpace.joined _ _
  have together:w∈connectedComponentIn (X ⁻¹' ball (X p) t) p:=by
    by_contra no
    let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
    have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero b bp.ne').isClosedEmbedding.comp s.closedEmbedding
    have reg(u:s.carrier):RegularImmersionChart Y (chartAt ℂ u):=by simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts u) bp 0
    have mini(u:s.carrier):coordinateMeanCurvature (Y ∘ (chartAt ℂ u).symm) ((chartAt ℂ u) u)=0:=by
      simpa only [Y,comp_def,sub_zero] using coordinate_minimal_dilation_translation bp.ne' 0 (s.minimal u)
    have bound:=est emb reg mini (c:=X p) rp (show A*r<t by linarith [ts.1]) cutT (p:=p) (q:=w)
    rw [xeq] at bound
    have low:=bound (mem_ball_self (mul_pos kp rp)) (mem_ball.mpr (hit.trans inside)) no (fun u _=>joined w u) (by
      intro d hd
      have tri:‖X p‖≤‖d‖+dist d (X p):=by simpa only [dist_zero_right,dist_comm (X p) d,add_comm] using dist_triangle (X p) d 0
      obtain ⟨v,vs,cutv⟩:=transverse d (r/2) (by positivity) (by linarith [mem_ball.mp hd])
      exact ⟨v,⟨by linarith [vs.1],by linarith [vs.2]⟩,cutv⟩)
    exact (inv_lt_one_of_one_lt₀ r1).not_ge (cur.trans low)
  exact connectedComponentIn_mono p (preimage_mono (ball_subset_ball (show t≤P by dsimp [P];linarith [ts.2]))) together
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_sheets_within_a_fixed_curvature_radius_enter_one_actual_component

