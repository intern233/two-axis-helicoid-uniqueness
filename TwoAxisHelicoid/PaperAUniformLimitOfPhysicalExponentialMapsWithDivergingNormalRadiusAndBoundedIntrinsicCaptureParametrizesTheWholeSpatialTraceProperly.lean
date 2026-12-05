import TwoAxisHelicoid.PaperPointedPhysicalExponentialMapsOfSpatiallyCurvatureControlledOriginalBlowupsConvergeLocallyUniformlyOnTheEntireTangentPlane
import TwoAxisHelicoid.PaperCompactUltrafilterLimitsOfConnectedMaterialSets
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- If every bounded physical window has bounded intrinsic radius and normal coordinates
exhaust the tangent planes, the limiting parametrization is proper and covers the entire
spatial trace of the original surfaces in those same pointed units. -/
theorem global_physical_exponential_limits_are_proper_and_cover_every_point_of_the_entire_captured_spatial_trace
    {I:Type*}(s:PaperSurface)(l:Ultrafilter I)(b:I→ℝ)(bp:∀i,0<b i)(p:I→s.carrier)
    (f:ℂ→E3)(cont:Continuous f)
    (lim:TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (p i) (b i)) f (l:Filter I))
    (normal:∀R>0,∀ᶠ i in (l:Filter I),IsNormalIntrinsicBall s.physicalInducedMetric (p i) (R/b i))
    (capture:∀T>0,∃C>0,∀ᶠ i in (l:Filter I),∀w:s.carrier,
      ‖b i • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position (p i)))‖<T →
      riemannianEDistOf s.physicalInducedMetric (p i) w≤ENNReal.ofReal (C/b i)):
    IsProperMap f ∧ range f=materialSetTrace l (fun i=>range (fun w:s.carrier=>
      b i • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position (p i))))) :=by
  let F:=fun i=>s.pointedPhysicalExponential (p i) (b i)
  let g:=s.physicalInducedMetric
  let X:=coordinateToEuclidean ∘ s.position
  let Z:=fun i (w:s.carrier)=>b i • (X w-X (p i))
  let E:=fun i (v:ℂ)=>framedExpMap g (p i) ((b i)⁻¹ • v)
  have eq(i:I)(z:ℂ):F i z=Z i (E i z):=rfl
  have cv(z:ℂ):Tendsto (fun i=>F i z) (l:Filter I) (𝓝 (f z)):=(lim.tendstoLocallyUniformlyOn (s:=(univ:Set ℂ))).tendsto_at (mem_univ z)
  have radial(i:I)(z:ℂ):‖(b i)⁻¹ • z‖=‖z‖/b i:=by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (bp i).le),div_eq_inv_mul]
  have proper:IsProperMap f:=by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨cont,?_⟩
    intro K ck
    obtain ⟨T,tp,sub⟩:=ck.isBounded.subset_ball_lt 0 (0:E3)
    obtain ⟨C,_,get⟩:=capture T tp
    apply (isCompact_closedBall (0:ℂ) C).of_isClosed_subset (ck.isClosed.preimage cont)
    intro z hz
    have member:=sub hz
    have zk:‖f z‖<T:=mem_ball_zero_iff.mp member
    obtain ⟨i,access,chart,inside⟩:=(get.and ((normal (‖z‖+1) (by positivity)).and ((cv z).norm.eventually_lt_const zk))).exists
    have parameter:(b i)⁻¹ • z∈ball (0:ℂ) ((‖z‖+1)/b i):=by
      rw [mem_ball_zero_iff,radial];exact (div_lt_div_iff_of_pos_right (bp i)).mpr (by linarith)
    have distance:=chart.distance _ parameter
    rw [radial] at distance
    have small:=access (E i z) inside
    change riemannianEDistOf g (p i) (E i z)≤ENNReal.ofReal (C/b i) at small
    change riemannianEDistOf g (p i) (E i z)=ENNReal.ofReal (‖z‖/b i) at distance
    rw [distance] at small
    exact mem_closedBall_zero_iff.mpr ((div_le_div_iff_of_pos_right (bp i)).mp ((ENNReal.ofReal_le_ofReal_iff (div_nonneg (by positivity) (bp i).le)).mp small))
  refine ⟨proper,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,rfl⟩
    exact materialSetTrace_contains_marked_limit (show ∀ᶠ i in (l:Filter I),F i z∈range (Z i) from .of_forall (fun i=>⟨E i z,(eq i z).symm⟩)) (cv z)
  · intro x member
    apply proper.isClosed_range.closure_eq ▸ (show x∈closure (range f) from ?_)
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    let T:=‖x‖+1
    have tp:0<T:=by dsimp only [T];positivity
    obtain ⟨C,cp,access⟩:=capture T tp
    let K:=closedBall (0:ℂ) (C+1)
    have uni:=Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformly_iff_forall_isCompact.mp lim) K (isCompact_closedBall _ _)) (ε/2) (half_pos ep)
    have hits:=member (ball x (min 1 (ε/2))) (ball_mem_nhds x (lt_min zero_lt_one (half_pos ep)))
    obtain ⟨i,can,chart,app,sample⟩:=(access.and ((normal (C+1) (by positivity)).and (uni.and hits))).exists
    obtain ⟨_,⟨w,rfl⟩,vw⟩:=sample
    have d:dist (Z i w) x < min 1 (ε/2):=mem_ball.mp vw
    have inside:‖Z i w‖<T:=by
      have tri:=dist_triangle (Z i w) x 0
      simp only [dist_zero_right] at tri
      dsimp only [T]
      linarith only [tri,d.trans_le (min_le_left _ _)]
    have rad:riemannianEDistOf g (p i) w<ENNReal.ofReal ((C+1)/b i):=(can w inside).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) (bp i))).mpr ((div_lt_div_iff_of_pos_right (bp i)).mpr (by linarith)))
    obtain ⟨u,iu,uw⟩:=chart.surjective w rad
    let v:=b i • u
    have size:‖v‖<C+1:=by
      rw [show ‖v‖=b i*‖u‖ by rw [show v=b i • u from rfl,norm_smul,Real.norm_of_nonneg (bp i).le],mul_comm]
      exact (lt_div_iff₀ (bp i)).mp (mem_ball_zero_iff.mp iu)
    have align:E i v=w:=by dsimp only [E,v];rw [smul_smul,inv_mul_cancel₀ (bp i).ne',one_smul];exact uw
    have near:=app v (mem_closedBall_zero_iff.mpr size.le)
    change dist (f v) (F i v)<ε/2 at near
    rw [eq,align] at near
    refine ⟨f v,mem_range_self v,?_⟩
    calc
      _ ≤ dist x (Z i w)+dist (Z i w) (f v):=dist_triangle _ _ _
      _ < ε:=by rw [dist_comm x (Z i w),dist_comm (Z i w) (f v)];linarith only [near,d.trans_le (min_le_right _ _)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.global_physical_exponential_limits_are_proper_and_cover_every_point_of_the_entire_captured_spatial_trace
