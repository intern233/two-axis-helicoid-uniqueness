import TwoAxisHelicoid.PaperEveryParameterGermOfALocallyUniformPointedGeodesicPlaneLimitHasAnActualCommonIndexConformalMinimalChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- An open cover of the original geodesic parameter plane by its actual common-index
conformal immersion disks. -/
structure CenteredOriginalPlaneCharts (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)
    (l:Ultrafilter ℕ)(F:ℂ→E3) where
  disk:ℂ→CenteredOriginalLimitDisk s q b l
  radius:ℂ→ℝ
  positive:∀u,0<radius u
  small:∀u,radius u<(disk u).radius
  parameter:(u:ℂ)→C(ball (0:ℂ) (radius u),ℂ)
  open_embedding:∀u,IsOpenEmbedding (parameter u)
  center:∀u,parameter u ⟨0,mem_ball_self (positive u)⟩=u
  factor:∀u,∀x:ball (0:ℂ) (radius u),F (parameter u x)=coordinateToEuclidean ((disk u).position x)
  injective:∀u,InjOn (disk u).position (ball 0 (radius u))

theorem true_pointed_minimal_charts_cover_the_geodesic_plane_limit_of_any_spatially_curvature_controlled_sequence_with_exhausting_normal_balls
    (s:PaperSurface)(l:Ultrafilter ℕ)(q:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i)(F:ℂ→E3)(cf:Continuous F)
    (lim:TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (q i) (b i)) F (l:Filter ℕ))
    (normal:∀R>0,∀ᶠ i in (l:Filter ℕ),IsNormalIntrinsicBall s.physicalInducedMetric (q i) (R/b i))
    (curv:∀R>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖b i • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position (q i)))‖<R→
      surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (q i))) w≤2):
    Nonempty (CenteredOriginalPlaneCharts s q b l F):=by
  choose Q r rp small G op center factor inj using every_parameter_of_a_locally_uniform_original_geodesic_plane_limit_has_a_true_common_index_analytic_minimal_disk_as_an_open_parameter_chart s l q b bp F cf lim normal curv
  exact ⟨⟨Q,r,rp,small,G,op,center,factor,inj⟩⟩

theorem CenteredOriginalLimitDisk.equal_spatial_germs {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}
    {l:Ultrafilter ℕ}(bp:∀i,0<b i)(P Q:CenteredOriginalLimitDisk s q b l)
    {x y:ℂ}(ix:x∈ball (0:ℂ) P.radius)(iy:y∈ball (0:ℂ) Q.radius)(same:P.position x=Q.position y):
    map P.position (𝓝 x)=map Q.position (𝓝 y):=by
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  have emb(i:ℕ):IsEmbedding (Y i):=(centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).isEmbedding
  have reg(i:ℕ)(w:s.carrier):RegularImmersionChart (Y i) (chartAt ℂ w):=regular_chart_positive_dilation (s.regular_charts w) (bp i) _
  suffices side:∀(P Q:CenteredOriginalLimitDisk s q b l){x y:ℂ},x∈ball (0:ℂ) P.radius→y∈ball (0:ℂ) Q.radius→P.position x=Q.position y→map P.position (𝓝 x) ≤ map Q.position (𝓝 y) from
    le_antisymm (side P Q ix iy same) (side Q P iy ix same.symm)
  intro A B x y xi yi eq U hU
  have v:B.position ⁻¹' U∈𝓝 y:=hU
  obtain ⟨P',Q',op,_,xp,_,_,small,_,_,images⟩:=embedded_minimal_c1_limits_compatible Y emb reg A.parameter B.parameter isOpen_ball isOpen_ball A.analytic B.analytic A.harmonic B.harmonic A.conformal B.conformal A.regular B.regular A.differentiable B.differentiable A.derivatives B.derivatives A.values B.values xi yi eq (univ_mem (f:=𝓝 x)) v
  apply Filter.mem_of_superset (op.mem_nhds xp)
  intro a ha
  obtain ⟨c,ic,eq'⟩:=images ▸ (show A.position a∈A.position '' P' from ⟨a,ha,rfl⟩)
  change A.position a∈U
  rw [←eq']
  exact small ic

/-- Equal spatial values of two geodesic parameters have the same image neighborhood filter.
This identifies actual open germs and uses full C¹ compatibility at intersections. -/
theorem CenteredOriginalPlaneCharts.equal_spatial_germs {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}
    {l:Ultrafilter ℕ}{F:ℂ→E3}(A:CenteredOriginalPlaneCharts s q b l F)(bp:∀i,0<b i)
    {u v:ℂ}(same:F u=F v):map F (𝓝 u)=map F (𝓝 v):=by
  have chart(u:ℂ):map F (𝓝 u)=map (coordinateToEuclidean ∘ (A.disk u).position) (𝓝 0):=by
    let z:ball (0:ℂ) (A.radius u):=⟨0,mem_ball_self (A.positive u)⟩
    have val:(map (Subtype.val:ball (0:ℂ) (A.radius u)→ℂ) (𝓝 z))=𝓝 0:=isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq z
    have ga:map (A.parameter u) (𝓝 z)=𝓝 u:=by rw [(A.open_embedding u).map_nhds_eq,A.center]
    rw [←ga,←val,map_map,map_map]
    exact congrArg (fun f=>Filter.map f (𝓝 z)) (funext (A.factor u))
  have h(u:ℂ):F u=coordinateToEuclidean ((A.disk u).position 0):=by
    have e:=A.factor u ⟨0,mem_ball_self (A.positive u)⟩
    rwa [A.center] at e
  have eq:(A.disk u).position 0=(A.disk v).position 0:=by
    apply surfaceCartesianEquiv.symm.injective
    exact (h u).symm.trans (same.trans (h v))
  have localEq:=(A.disk u).equal_spatial_germs bp (A.disk v) (mem_ball_self (A.disk u).positive) (mem_ball_self (A.disk v).positive) eq
  rw [chart,chart,←map_map,←map_map,localEq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_pointed_minimal_charts_cover_the_geodesic_plane_limit_of_any_spatially_curvature_controlled_sequence_with_exhausting_normal_balls
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.equal_spatial_germs
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.equal_spatial_germs
