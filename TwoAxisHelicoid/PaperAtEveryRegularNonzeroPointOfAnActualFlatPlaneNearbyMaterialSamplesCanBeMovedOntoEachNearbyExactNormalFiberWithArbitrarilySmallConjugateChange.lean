import TwoAxisHelicoid.PaperRawImageUnitNormal
import TwoAxisHelicoid.PaperOriginalNormalsFlattenUniformlyOnEachCompactPortionOfARegularFlatLevel
import TwoAxisHelicoid.PaperPhysicalComponentMeetsNormalLine
import TwoAxisHelicoid.PaperUniformConcentrationTangentDisks
import TwoAxisHelicoid.PaperSingleLeafPhysicalConjugateLipschitz
import TwoAxisHelicoid.PaperAwayFromTheOriginEveryScaledOriginalShortPathControlsConjugate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

private theorem companion_change_on_the_same_tangent_disk_after_matching_a_fixed_normal_fiber
    (s:PaperSurface){a:ℝ}(ap:0<a){N:s.carrier→E3}{p:s.carrier}{B D ρ:ℝ}
    (G:UniformTangentGraph (fun q=>a • s.position q) N p B D)(uN:‖N p‖=1)(Bp:0≤B)(small:4*B*D≤1/4)
    {n:E3}(un:‖n‖=1)(tilt:∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ‖n-σ • N p‖≤1/4)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (rp:0<ρ)(room:8*ρ<D){x:E3}(near:dist (a • coordinateToEuclidean (s.position p)) x<ρ)
    (K:Set s.carrier)(Y R:s.carrier→Fin 3→ℝ)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (escape:∀q:s.carrier,dist (a • coordinateToEuclidean (s.position q)) x<15*ρ → q∉K):
    ∃(q:s.carrier)(t:ℝ),a • coordinateToEuclidean (s.position q)=x+t • n ∧ |t|<3*ρ ∧
      dist (a • coordinateToEuclidean (Y q)) (a • coordinateToEuclidean (Y p))<8*ρ:=by
  let Z:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
  let V:=fun q:s.carrier=>a • coordinateToEuclidean (Y q)
  obtain ⟨q,within,t,ht,exactHit⟩:=tangent_graph_component_meets_fixed_normal_line ap G uN Bp small un tilt orth rp (by linarith) near
  have trapped:=raw_tangent_disk_traps_connected_component ap G uN (show 0<2*ρ by positivity) (by linarith) (show dist (Z p) x<2*ρ by linarith only [near,rp])
  obtain ⟨u,smallu,eq⟩:=trapped (show q∈connectedComponentIn (Z ⁻¹' ball x (2*(2*ρ))) p from by rw [show 2*(2*ρ)=4*ρ by ring];exact within)
  have uD:u∈ball (0:ℂ) D:=closedBall_subset_ball (by linarith) smallu
  have zeroD:(0:ℂ)∈ball 0 D:=mem_ball_self (by linarith)
  let π:=G.complexParameter uN
  have point(z:ℂ):G.complexPosition uN z=Z (π z):=by simp only [UniformTangentGraph.complexPosition,π,Z,Function.comp_apply,map_smul]
  have close:dist (Z q) x<3*ρ:=by rw [show Z q=x+t • n from exactHit,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,un,mul_one];exact ht
  let F:=fun z=>coordinateToEuclidean (a • Y (π z))
  have evalF(z:ℂ):F z=V (π z):=map_smul _ a _
  have b:=actual_tangent_companion_chord G uN (F:=F) (x:=x) (r:=3*ρ) uD zeroD
    (by rw [point,show π u=q from eq];exact close)
    (by rw [point,show π 0=p from G.complexParameter_zero uN];linarith only [near,rp]) (fun z zd h=>by
      have dx: DifferentiableAt ℝ (G.complexPosition uN) z:=(G.complexPosition_smooth uN zd).differentiableAt (by simp)
      obtain ⟨diff,df⟩:=raw_rescaled_euclidean_companion_speed s.position Y R K companion ap.ne' π (escape _ (by change dist (Z (π z)) x<15*ρ;rw [←point];linarith only [h])) dx
      exact ⟨diff,fun w=>(df w).trans_le (G.complexPosition_speed uN zd w)⟩)
  rw [evalF,evalF,point,point,show π u=q from eq,show π 0=p from G.complexParameter_zero uN] at b
  refine ⟨q,t,exactHit,ht,?_⟩
  linarith only [b,dist_triangle_right (Z q) (Z p) x,close,show dist (Z p) x<ρ from near]

/-- Nearby normal lines may move with the original material index. The
change in the full vector companion can be made uniformly as small as
prescribed, without selecting a particular sheet or a subsequence. -/
theorem near_every_nonzero_regular_point_of_a_true_flat_plane_prescribed_nearby_normal_fibers_capture_each_original_sample_with_arbitrarily_small_change_in_its_rescaled_end_companion
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c){x:E3}(xs:x∉S)(nz:x≠0)(level:inner ℝ x m=c)
    (K:Set s.carrier) (Y R:s.carrier→Fin 3→ℝ) (ck:IsCompact K)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let V:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
    ∀ε>0,∃η>0,∀ᶠ i in (l:Filter ℕ),∀(y:E3)(p:s.carrier),dist y x<η → dist (X i p) y<η →
      ∃(q:s.carrier)(t:ℝ),X i q=y+t • m ∧ |t|<ε ∧ dist (V i q) (V i p)<ε:=by
  intro X V ε ep
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨U,nb,B₀,rb⟩:=regular x xs
  obtain ⟨B,D,bp,dp,bd,disks⟩:=local_curvature_gives_uniform_tangent_disks s A.positive ⟨U,nb,B₀,finer rb⟩ _ nc unit orth
  obtain ⟨W,wo,within,angle⟩:=compact_regular_flat_level_controls_every_original_normal s normal finer A regular hits outside flat (isCompact_singleton (x:=x)) (by rintro _ rfl;exact ⟨level,xs⟩) (by norm_num:(0:ℝ)<1/4)
  obtain ⟨v,vp,sub⟩:=Metric.mem_nhds_iff.mp (wo.mem_nhds (within (mem_singleton x)))
  let η:=min (D/64) (min (v/4) (min (ε/10) (‖x‖/40)))
  have xp:=norm_pos_iff.mpr nz
  have pos:0<η:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have d1:η≤D/64:=min_le_left _ _
  have d2:η≤v/4:=(min_le_right _ _).trans (min_le_left _ _)
  have d3:η≤ε/10:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4:η≤‖x‖/40:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have far:(0:E3)∉closedBall x (16*η):=by intro h;have b:=mem_closedBall.mp h;rw [dist_zero_left] at b;linarith only [b,d4,xp]
  have clean:=raw_compact_region_away_origin_avoids_original_core (sh.mono_left finer) (isCompact_closedBall x (16*η)) far ck
  refine ⟨η,pos,?_⟩
  filter_upwards [disks,angle,clean] with i graphs tilt clear
  intro y p hy hp
  have hpx:=dist_triangle (X i p) y x
  obtain ⟨G⟩:=graphs p (by change dist (X i p) x<D/8;linarith)
  have sgn:∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ‖m-σ • N (coordinateToEuclidean (s.position p))‖≤1/4:=by
    rcases tilt p (sub (mem_ball.mpr (show dist (X i p) x<v by linarith))) with plus|minus
    · exact ⟨1,Or.inl rfl,by simpa only [one_smul,norm_sub_rev m] using plus.le⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_smul,sub_neg_eq_add,add_comm m] using minus.le⟩
  obtain ⟨q,t,eq,ht,short⟩:=companion_change_on_the_same_tangent_disk_after_matching_a_fixed_normal_fiber s (A.positive i) G (unit p) bp bd flat.1 sgn orth pos (by linarith) hp K Y R companion (by
    intro u hu
    exact clear u (mem_closedBall.mpr (show dist (X i u) x≤16*η by linarith only [dist_triangle (X i u) y x,hu,hy])))
  exact ⟨q,t,eq,by linarith only [ht,d3,ep],by linarith only [short,d3,ep]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.near_every_nonzero_regular_point_of_a_true_flat_plane_prescribed_nearby_normal_fibers_capture_each_original_sample_with_arbitrarily_small_change_in_its_rescaled_end_companion
