import TwoAxisHelicoid.PaperOriginalDeepComponentsYieldWholeOffsetLeaf
import TwoAxisHelicoid.TwoAxisBlowdownThirdAxisMiss
import TwoAxisHelicoid.PaperTwoAxisFoliationRigidity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped RealInnerProductSpace

/-- An entire nonsingular offset plane of a blowdown cannot coexist with
the two physical straight lines. Each of the three coordinate directions
is tangent at any regular intersection of its axis with that plane. -/
theorem two_axes_exclude_actual_regular_offset_plane
    (s:PaperSurface)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}(shrinks:Tendsto a atTop (𝓝 0))
    {n:E3}(B:ActualRegularOffsetPlane s a n):False:=by
  have reg(x:E3)(h:inner ℝ x n=1):x∈B.L \ B.P:=⟨B.flat.2.1 h,B.regularPlane x h⟩
  have flat(x:E3)(h:inner ℝ x n=1)(v:Fin 3→ℝ)(hv:v∈B.atlas.tangentPlane x):
      inner ℝ (coordinateToEuclidean v) n=0:=
    B.flat.2.2.2 x (reg x h) h x (B.atlas.mem_leaf_self x) v hv
  have ih(t:ℝ):inner ℝ (coordinateToEuclidean ![t,0,0]) n=n 0*t:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct];simp [dotProduct,Fin.sum_univ_three,coordinateToEuclidean]
  have iv(t:ℝ):inner ℝ (coordinateToEuclidean ![0,0,t]) n=n 2*t:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct];simp [dotProduct,Fin.sum_univ_three,coordinateToEuclidean]
  have it(t:ℝ):inner ℝ (coordinateToEuclidean ![0,t,0]) n=n 1*t:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct];simp [dotProduct,Fin.sum_univ_three,coordinateToEuclidean]
  have h0:n 0=0:=by
    by_contra ne
    have plane:inner ℝ (coordinateToEuclidean ![(n 0)⁻¹,0,0]) n=1:=(ih _).trans (mul_inv_cancel₀ ne)
    have tan:=two_axis_blowdown_horizontal_axis_tangent_in_regular s horizontal B.atlas B.finer B.regular B.outside (reg _ plane)
    exact ne (by simpa only [ih,mul_one] using flat _ plane _ tan)
  have h2:n 2=0:=by
    by_contra ne
    have plane:inner ℝ (coordinateToEuclidean ![0,0,(n 2)⁻¹]) n=1:=(iv _).trans (mul_inv_cancel₀ ne)
    have tan:=two_axis_blowdown_vertical_axis_tangent_in_regular s vertical B.atlas B.finer B.regular B.outside (reg _ plane)
    exact ne (by simpa only [iv,mul_one] using flat _ plane _ tan)
  have h1:n 1=0:=by
    by_contra ne
    have plane:inner ℝ (coordinateToEuclidean ![0,(n 1)⁻¹,0]) n=1:=(it _).trans (mul_inv_cancel₀ ne)
    have tan:=two_axis_blowdown_regular_transverse_misses_x2Axis s horizontal vertical shrinks B.finer B.atlas (inv_ne_zero ne) (reg _ plane)
    exact ne (by simpa only [it,mul_one] using flat _ plane _ tan)
  have zero:n=0:=by ext j;fin_cases j <;> assumption
  have unit:=B.flat.1
  simp [zero] at unit

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_axes_exclude_actual_regular_offset_plane
