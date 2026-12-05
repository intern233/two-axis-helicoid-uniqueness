import TwoAxisHelicoid.PaperRawLocallyVanishingCurvatureLeafIsAffine
import TwoAxisHelicoid.PaperAffineLeafCoversRegularConvexCap
import TwoAxisHelicoid.PaperDistinctFlatLeavesParallel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
theorem ActualRegularOffsetPlane.every_leaf_above_is_a_full_parallel_plane
    {s:PaperSurface}{a:ℕ→ℝ}{n:E3}(B:ActualRegularOffsetPlane s a n)
    (un:‖n‖=1){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (below:∀o∈B.P,inner ℝ o n<1)
    (cap:∀x:E3,1< inner ℝ x n→∃r>0,∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,
      dist (a i • coordinateToEuclidean (s.position q)) x<r→surfaceCurvatureScale (fun w=>a i • s.position w) q<η):
    ∀x∈B.L,1< inner ℝ x n→B.atlas.leaf x={y:E3|inner ℝ y n=inner ℝ x n}:=by
  intro x xl above
  have no{z:E3}(a:1≤ inner ℝ z n):z∉B.P:=fun hz=>a.not_gt (below z hz)
  have xr:x∈B.L \ B.P:=⟨xl,no above.le⟩
  obtain ⟨r,pos,curv⟩:=cap x above
  obtain ⟨m,mu,tan⟩:=B.atlas.affine_leaf_of_local_original_curvature_decay B.finer normal xr pos curv
  let K:={z:E3|inner ℝ z m=inner ℝ x m}∩{z:E3|1≤ inner ℝ z n}
  have symH : Convex ℝ {z:E3|inner ℝ z m=inner ℝ x m}:=by
    intro y hy z hz a b _ _ hab
    change inner ℝ (a • y+b • z) m=inner ℝ x m
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,show inner ℝ y m=inner ℝ x m from hy,show inner ℝ z m=inner ℝ x m from hz,←add_mul,hab,one_mul]
  have symK : Convex ℝ {z:E3|1≤ inner ℝ z n}:=by
    intro y hy z hz a b ap bp hab
    change 1≤ inner ℝ (a • y+b • z) n
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    have h:=add_le_add (mul_le_mul_of_nonneg_left (show 1≤ inner ℝ y n from hy) ap) (mul_le_mul_of_nonneg_left (show 1≤ inner ℝ z n from hz) bp)
    simpa only [mul_one,hab] using h
  have kin:K⊆B.atlas.leaf x:= B.affine_leaf_covers_connected_regular_set xr mu tan (symH.inter symK).isPreconnected
    ⟨rfl,above.le⟩ (fun _ z=>⟨z.1,no z.2⟩)
  have nn:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,un,one_pow]
  have sep(z:E3)(h:inner ℝ z n=inner ℝ n n)(hm:inner ℝ z m=inner ℝ x m):z=0:=by
    have z1:=h.trans nn
    have z0:z∈B.atlas.leaf n:=(Set.ext_iff.mp (B.planeLeaf n nn) z).mpr z1
    have zx:=kin ⟨hm,z1.ge⟩
    rcases B.atlas.leaf_eq_or_disjoint x n with eq|apart
    · have xx:inner ℝ x n=1:=(Set.ext_iff.mp (B.planeLeaf n nn) x).mp ((Set.ext_iff.mp eq x).mp (B.atlas.mem_leaf_self x))
      exact False.elim (above.ne' xx)
    · exact False.elim (Set.disjoint_left.mp apart zx z0)
  ext z
  constructor
  · intro hz
    have lm:=B.atlas.leaf_contained_in_plane_of_constant_normal x m tan z hz
    have hv:=affine_plane_directions_parallel_of_no_regular_intersection m n x n mu (fun w t u=>sep w u t) (z-x) (by rw [inner_sub_left,sub_eq_zero];exact lm)
    rw [inner_sub_left] at hv
    exact sub_eq_zero.mp hv
  · intro hz
    change inner ℝ z n=inner ℝ x n at hz
    have hv:=affine_plane_directions_parallel_of_no_regular_intersection n m n x un sep (z-x) (by rw [inner_sub_left,sub_eq_zero];exact hz)
    rw [inner_sub_left] at hv
    exact kin ⟨sub_eq_zero.mp hv,by change 1≤ inner ℝ z n;rw [hz];exact above.le⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularOffsetPlane.every_leaf_above_is_a_full_parallel_plane
