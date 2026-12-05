import TwoAxisHelicoid.PaperUniformSingularHorizontalCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Matrix
open scoped Topology RealInnerProductSpace
variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
variable {A:BlowdownRegularAtlas s a l S L} {o n:E3} {r:ℝ}

theorem RawSingularCenteredGraph.flat_leaf_means_constant_physical_height
    (Q:RawSingularCenteredGraph A o r)
    (flat : ∀ y ∈ A.leaf Q.leafPoint, inner ℝ n y = inner ℝ n o) :
    ∀ z ∈ ball (0:ℂ) r, inner ℝ n (coordinateToEuclidean (Q.position z)) = inner ℝ n o := by
  intro z hz
  by_cases zz:z=0
  · subst z
    rw [Q.position_zero];rfl
  · apply flat
    have eq : coordinateToEuclidean (Q.position z)=coordinateToEuclidean (Q.frame (euclideanGraph Q.height z))+o :=
      map_add _ _ _
    rw [eq,add_comm]
    exact Q.intoLeaf z ⟨hz,zz⟩

/-- Projection along the actual vertical direction of an arbitrary graph
frame is injective on the fixed plane of an immersed flat plaque. -/
theorem RawSingularCenteredGraph.flat_plaque_contains_projected_point
    (Q:RawSingularCenteredGraph A o r) (rp:0<r) (un:‖n‖=1)
    (flat : ∀ z ∈ ball (0:ℂ) r, inner ℝ n (coordinateToEuclidean (Q.position z)) = inner ℝ n o)
    (w:E3) (hw:inner ℝ n w=inner ℝ n o) (inside:Q.basePoint w∈ball (0:ℂ) r) :
    coordinateToEuclidean (Q.position (Q.basePoint w))=w := by
  let V := coordinateToEuclidean (Q.frame ![0,0,1])
  let h := innerSL ℝ n
  have calcH (y:E3) (hy:Q.basePoint y∈ball (0:ℂ) r) :
      h y = h o + Q.heightGap y * h V := by
    calc
      _ = h (coordinateToEuclidean (Q.position (Q.basePoint y))+Q.heightGap y • V) :=
        congrArg h (Q.spatial_point_decomposition y)
      _ = _ := by rw [map_add,map_smul,show h (coordinateToEuclidean (Q.position (Q.basePoint y)))=h o from flat _ hy];rfl
  have trans : h V ≠ 0 := by
    intro bad
    have near : Q.basePoint ⁻¹' ball (0:ℂ) r ∈ 𝓝 o := Q.basePoint_continuous.continuousAt.preimage_mem_nhds
      (by rw [Q.basePoint_center];exact ball_mem_nhds _ rp)
    obtain ⟨e,ep,sub⟩ := Metric.mem_nhds_iff.mp near
    let y := o+(e/2) • n
    have ind : y∈ball o e := by
      rw [mem_ball,dist_eq_norm,show y-o=(e/2) • n from add_sub_cancel_left _ _,
        norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos ep),un,mul_one]
      exact half_lt_self ep
    have almost := calcH y (sub ind)
    rw [bad,mul_zero,add_zero] at almost
    have nn : h n = 1 := by change inner ℝ n n=1;rw [real_inner_self_eq_norm_sq,un,one_pow]
    change h (o+(e/2) • n)=h o at almost
    rw [map_add,map_smul] at almost
    change h o + (e/2)*h n=h o at almost
    rw [nn,mul_one] at almost
    linarith
  have both := calcH w inside
  change h w=h o at hw
  have gap : Q.heightGap w*h V=0 := by linarith
  exact Q.position_of_zero_gap ((mul_eq_zero.mp gap).resolve_right trans)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.flat_plaque_contains_projected_point
