import TwoAxisHelicoid.PaperRawUniformNearbyUnorientedNormals
import TwoAxisHelicoid.PaperBlowdownLaminationLeaves

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The bound for an ambient covector on all tangent vectors equals
a bound on its residual after orthogonal projection onto the chart
normal line. -/
theorem BlowdownRegularAtlas.normal_residual_of_all_tangents
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {y:E3}(reg:y∈L\S)(w:E3){ε:ℝ}(ep:0≤ε)
    (bound:∀u∈A.tangentPlane y,|inner ℝ (coordinateToEuclidean u) w|≤ε*‖coordinateToEuclidean u‖):
    ‖w-A.normalProjection y w‖≤ε:=by
  let n:=euclideanUnitChartNormal (A.patches y reg).position 0
  have norm:‖n‖=1:=euclideanUnitChartNormal_unit ((A.patches y reg).regular 0 (mem_ball_self (by norm_num)))
  have proj:A.normalProjection y=unorientedNormalProj n:=by simp only [BlowdownRegularAtlas.normalProjection,reg,↓reduceDIte,n]
  let u:=w-unorientedNormalProj n w
  have perp:inner ℝ n u=0:=by
    change inner ℝ n (w-inner ℝ n w • n)=0
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm];ring
  have mem:surfaceCartesianEquiv u∈A.tangentPlane y:=(A.mem_tangentPlane_iff_normalProjection_zero reg _).mpr (by
    rw [surfaceEuclidean_toCartesian,proj,unorientedNormalProj_apply,perp,zero_smul])
  have bd:=bound _ mem
  rw [surfaceEuclidean_toCartesian] at bd
  have pu:inner ℝ u n=0:=(real_inner_comm _ _).trans perp
  have ww:w=u+inner ℝ n w • n:=by dsimp [u,unorientedNormalProj_apply];abel
  have identity:inner ℝ u w=‖u‖^2:=by
    conv_lhs => rhs;rw [ww]
    rw [inner_add_right,real_inner_self_eq_norm_sq,real_inner_smul_right,pu,mul_zero,add_zero]
  rw [identity,abs_of_nonneg (sq_nonneg _)] at bd
  rw [proj]
  change ‖u‖≤ε
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (ep.trans_lt h)]

/-- The residual bound survives selection of nearby physical samples
with the original continuous normal. Either choice of sign gives the
same projection. -/
theorem BlowdownRegularAtlas.physical_marks_of_normal_residual
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L){y:E3}(reg:y∈L\S)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun t=>a j • s.position t) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀q:s.carrier,a j • coordinateToEuclidean (s.position q)∉V)
    (N:s.carrier→E3)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (w:E3){ε:ℝ}(bd:‖w-A.normalProjection y w‖<ε){ρ:ℝ}(rp:0<ρ):
    ∀ᶠ j in (l:Filter ℕ),∃q:s.carrier,dist (a j • coordinateToEuclidean (s.position q)) y<ρ ∧
      ‖w-unorientedNormalProj (N q) w‖<ε:=by
  let n:=euclideanUnitChartNormal (A.patches y reg).position 0
  let f(v:E3):=‖w-unorientedNormalProj v w‖
  have ct:Continuous f:=by
    change Continuous (fun v:E3=>‖w-inner ℝ v w • v‖)
    fun_prop
  have best:f n<ε:=by simpa only [BlowdownRegularAtlas.normalProjection,reg,↓reduceDIte,f,n] using bd
  have nb:{v:E3|f v<ε}∈𝓝 n:=ct.continuousAt.preimage_mem_nhds (gt_mem_nhds best)
  obtain ⟨δ,dp,sub⟩:=Metric.mem_nhds_iff.mp nb
  obtain ⟨r,pp,near⟩:=raw_uniform_nearby_unoriented_normals finer A reg regular hits outside N unit orth dp
  have pos:0 < min r ρ:=lt_min pp rp
  filter_upwards [near,finer (hits y reg.1 _ (ball_mem_nhds y pos))] with j ctl found
  obtain ⟨q,loc⟩:=found
  have d:=mem_ball.mp loc
  refine ⟨q,d.trans_le (min_le_right _ _),?_⟩
  rcases ctl q (d.trans_le (min_le_left _ _)) with a|b
  · exact sub (mem_ball.mpr (by simpa only [dist_eq_norm,n] using a))
  · have nmem:-N q∈ball n δ:=by
      rw [mem_ball,dist_eq_norm,show -N q-n= -(N q+n) by abel,norm_neg]
      exact b
    have val:=sub nmem
    change ‖w-unorientedNormalProj (-N q) w‖<ε at val
    rwa [unorientedNormalProj_neg] at val
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.physical_marks_of_normal_residual
