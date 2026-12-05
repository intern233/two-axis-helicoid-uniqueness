import TwoAxisHelicoid.PaperEveryRegularPhysicalTangentGraphNearAnEquatorialUnitPointMeetsTheExactUnitSphereOnItsPrescribedMeridian
import TwoAxisHelicoid.PaperAtEveryRegularNonzeroPointOfAnActualFlatPlaneNearbyMaterialSamplesCanBeMovedOntoEachNearbyExactNormalFiberWithArbitrarilySmallConjugateChange
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- The normalized physical radius and meridian are both fixed exactly.
All estimates hold simultaneously for every seed near the target. -/
theorem near_every_regular_point_of_the_central_equator_each_original_sample_can_be_moved_onto_the_exact_sphere_at_each_prescribed_nearby_longitude_with_arbitrarily_small_companion_change
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0){x:E3}(xs:x∉S)(xu:‖x‖=1)(level:inner ℝ x m=0)
    (K:Set s.carrier) (Y R:s.carrier→Fin 3→ℝ) (ck:IsCompact K)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let V:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
    ∀ε>0,∃η>0,∀ᶠ i in (l:Filter ℕ),∀(y:E3),‖y‖=1 → inner ℝ y m=0 → ∀p:s.carrier,dist y x<η → dist (X i p) y<η →
      ∃(q:s.carrier)(w b:ℝ),0<w ∧ |w-1|<ε ∧ |b|<ε ∧ X i q=w • y+b • m ∧ ‖X i q‖=1 ∧ dist (V i q) (V i p)<ε:=by
  intro X V ε ep
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨U,nb,B₀,rb⟩:=regular x xs
  obtain ⟨B,D,bp,dp,bd,disks⟩:=local_curvature_gives_uniform_tangent_disks s A.positive ⟨U,nb,B₀,finer rb⟩ _ nc unit orth
  obtain ⟨W,wo,within,angle⟩:=compact_regular_flat_level_controls_every_original_normal s normal finer A regular hits outside flat (isCompact_singleton (x:=x)) (by rintro _ rfl;exact ⟨level,xs⟩) (by norm_num:(0:ℝ)<1/4)
  obtain ⟨v,vp,sub⟩:=Metric.mem_nhds_iff.mp (wo.mem_nhds (within (mem_singleton x)))
  let η:=min (D/64) (min (v/4) (min (ε/32) (1/200)))
  have pos:0<η:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have d1:η≤D/64:=min_le_left _ _
  have d2:η≤v/4:=(min_le_right _ _).trans (min_le_left _ _)
  have d3:η≤ε/32:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4:η≤1/200:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have far:(0:E3)∉closedBall x (26*η):=by intro h;have b:=mem_closedBall.mp h;rw [dist_zero_left] at b;linarith only [b,d4,xu]
  have clean:=raw_compact_region_away_origin_avoids_original_core (sh.mono_left finer) (isCompact_closedBall x (26*η)) far ck
  refine ⟨η,pos,?_⟩
  filter_upwards [disks,angle,clean] with i graphs tilt clear
  intro y yu ym p hy hp
  have hpx:=dist_triangle (X i p) y x
  obtain ⟨G⟩:=graphs p (by change dist (X i p) x<D/8;linarith)
  have sgn:∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ‖m-σ • N (coordinateToEuclidean (s.position p))‖≤1/4:=by
    rcases tilt p (sub (mem_ball.mpr (show dist (X i p) x<v by linarith))) with plus|minus
    · exact ⟨1,Or.inl rfl,by simpa only [one_smul,norm_sub_rev m] using plus.le⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_smul,sub_neg_eq_add,add_comm m] using minus.le⟩
  let F:=fun q:s.carrier=>a i • s.position q
  let N':=fun q:s.carrier=>N (coordinateToEuclidean (s.position q))
  have emb:IsEmbedding F:=(Homeomorph.smulOfNeZero (a i) (A.positive i).ne').isEmbedding.comp s.closedEmbedding.isEmbedding
  have re:∀q,RegularImmersionChart F (chartAt ℂ q):=fun q=>by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (A.positive i) 0
  have perp:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (F ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N' q)=0:=by
    intro q v
    have deq:fderiv ℝ (F ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=a i • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q):=
      (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt (by simp)).hasFDerivAt.const_smul (a i)).fderiv
    rw [deq,_root_.smul_apply,map_smul,real_inner_smul_left,show inner ℝ (coordinateToEuclidean ((fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)) v)) (N' q)=0 from orth q v,mul_zero]
  have ynear:dist (coordinateToEuclidean (F p)) y<η:=by simpa only [F,map_smul] using hp
  obtain ⟨z,zd,t,ht,b,hb,eq,norm,close⟩:=every_sufficiently_transverse_physical_tangent_graph_near_an_equatorial_unit_point_meets_the_exact_meridian_of_that_point_on_the_exact_unit_sphere G (unit p) emb re perp bp flat.1 yu ym sgn bd pos (by linarith) (by linarith) ynear
  let π:=G.complexParameter (unit p)
  have point(w:ℂ):G.complexPosition (unit p) w=X i (π w):=by simp only [UniformTangentGraph.complexPosition,π,X,Function.comp_apply,map_smul]
  let J:=fun w=>coordinateToEuclidean (a i • Y (π w))
  have ej(w:ℂ):J w=V i (π w):=map_smul _ _ _
  have zeroD:(0:ℂ)∈ball 0 D:=mem_ball_self dp
  have bound:=actual_tangent_companion_chord G (unit p) (F:=J) (x:=y) (r:=5*η) zd zeroD close
    (by rw [point,show π 0=p from G.complexParameter_zero (unit p)];linarith only [hp,pos]) (fun w dom near=>by
      have dx:DifferentiableAt ℝ (G.complexPosition (unit p)) w:=(G.complexPosition_smooth (unit p) dom).differentiableAt (by simp)
      have safe:π w∉K:=clear _ (mem_closedBall.mpr (show dist (X i (π w)) x≤26*η by rw [←point];linarith only [dist_triangle (G.complexPosition (unit p) w) y x,near,hy]))
      obtain ⟨diff,df⟩:=raw_rescaled_euclidean_companion_speed s.position Y R K companion (A.positive i).ne' π safe dx
      exact ⟨diff,fun v=>(df v).trans_le (G.complexPosition_speed (unit p) dom v)⟩)
  rw [ej,ej,point,point,show π 0=p from G.complexParameter_zero (unit p)] at bound
  rw [point] at eq norm close
  refine ⟨π z,1+t,b,by linarith only [ht.1,d4],?_,by linarith only [hb,d3,ep],eq,norm,?_⟩
  · rw [add_sub_cancel_left]
    exact (abs_le.mpr ht).trans_lt (by linarith only [d3,ep])
  · linarith only [bound,dist_triangle_right (X i (π z)) (X i p) y,close,hp,d3,ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.near_every_regular_point_of_the_central_equator_each_original_sample_can_be_moved_onto_the_exact_sphere_at_each_prescribed_nearby_longitude_with_arbitrarily_small_companion_change
