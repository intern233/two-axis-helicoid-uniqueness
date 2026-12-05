import TwoAxisHelicoid.TwoAxisBlowdownThirdAxisMiss
import TwoAxisHelicoid.TwoAxisGlobalNormalAndThirdAxis
import TwoAxisHelicoid.PaperSameSpatialLimitNormalKernels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- When material samples approach any nonzero point on the perpendicular
axis in a raw blowdown, their physical normals have vanishing component
along the axis. The regularity and limiting tangent are forced by the
two given physical lines. -/
theorem every_limiting_material_normal_above_a_nonzero_point_of_the_third_axis_is_perpendicular_to_that_axis
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}(sh:Tendsto a atTop (𝓝 0)){l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun w=>a n • s.position w) q)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V)
    (p:ℕ→s.carrier){t:ℝ}(tn:t≠0)
    (cent:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 (coordinateToEuclidean ![0,t,0])))
    {b:E3}(unit:‖b‖=1)
    (nb:Tendsto (fun i=>N (coordinateToEuclidean (s.position (p i)))) (l:Filter ℕ) (𝓝 b)):b 1=0:=by
  let x:=coordinateToEuclidean ![0,t,0]
  have inL:x∈L:=by
    by_contra miss
    obtain ⟨V,vn,out⟩:=outside x miss
    obtain ⟨n,arr,all⟩:=((cent.eventually vn).and out).exists
    exact all (p n) arr
  have good:x∉S:=paper_blowdown_third_axis_regular s horizontal vertical A.positive sh blow t tn
  obtain ⟨V,vn,B,bd⟩:=reg x good
  obtain ⟨φ,F,at0,f0,an,hh,jets,dif,vl,dl⟩:=paper_regular_centered_limit_patch_along s l finer a A.positive p cent vn B bd outside
  let P:ActualRegularLimitPatch s a l L x:=⟨φ,F,f0,an,hh,fun z hz=>(jets z hz).1,fun z hz=>(jets z hz).2.1,fun z hz=>(jets z hz).2.2,dif,vl,dl⟩
  have patch:=actual_patch_center_normal_limit A.positive P normal unit (nb.congr' (by
    filter_upwards [finer at0] with i eq
    change N (coordinateToEuclidean (s.position (p i)))=N (coordinateToEuclidean (s.position (φ i 0)))
    rw [eq]))
  have inside:x∈L \ S:=⟨inL,good⟩
  have eq:=A.tangentPlane_eq_of_patch inside P (mem_ball_self (by norm_num)) P.center
  have tan:=two_axis_blowdown_regular_transverse_misses_x2Axis s horizontal vertical sh finer A tn inside
  rw [←eq] at tan
  have y:inner ℝ (coordinateToEuclidean ![0,1,0]) b=0:=(patch _).mp tan
  simpa [PiLp.inner_apply,Fin.sum_univ_three] using y
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_limiting_material_normal_above_a_nonzero_point_of_the_third_axis_is_perpendicular_to_that_axis
