import TwoAxisHelicoid.PaperEveryRegularLeafOfAnyOriginalRawBlowdownHasUniformLocalDiskBarriersOutsideItsOwnSingularBoundaryAndACompletePositiveWeightMetricWhenBoundedByEachBoundaryDistance
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
/-- The true minimal leaf in a regular open slab is complete after
division by the squared product of the two distances to the faces,
normalized by the width. Accumulation on both faces is allowed. -/
theorem BlowdownRegularAtlas.every_leaf_in_a_regular_open_height_gap_has_its_own_complete_normalized_two_face_height_metric
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L){x:E3}(reg:x∈L\S)
    (bounded:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀z∉L,∃V∈𝓝 z,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (n:E3)(un:‖n‖=1)(lo hi:ℝ)(inside:∀y∈A.leaf x,inner ℝ n y∈Ioo lo hi)
    (gap:∀y:E3,inner ℝ n y∈Ioo lo hi → y∉S):
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    let H:=fun p:IntrinsicBlowdownLeaf A x=>inner ℝ n p.position
    let ρ:=fun p:IntrinsicBlowdownLeaf A x=>(H p-lo)*(hi-H p)/(hi-lo)
    ∃k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),RiemannianMetricComplete k ∧
      ∀q v w,k.inner q v w=((ρ q)^2)⁻¹*(A.intrinsicLeafInducedMetric reg).inner q v w := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  intro H ρ
  let T:=innerSL ℝ n
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let B:Set E3:={y|T y=lo ∨ T y=hi}
  have ord:lo<hi:=(inside x (A.mem_leaf_self x)).1.trans (inside x (A.mem_leaf_self x)).2
  have wp:0<hi-lo:=sub_pos.mpr ord
  have hx(q:IntrinsicBlowdownLeaf A x):H q∈Ioo lo hi:=inside _ q.mem_leaf
  have sh:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ H:=T.contDiff.contMDiff.comp (A.intrinsicLeaf_position_immersion reg).1
  have sr:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ ρ:=((sh.sub contMDiff_const).mul (contMDiff_const.sub sh)).div_const _
  have base:B.Nonempty:=⟨lo • n,Or.inl (by change inner ℝ n (lo • n)=lo;rw [real_inner_smul_right,real_inner_self_eq_norm_sq,un,one_pow,mul_one])⟩
  have cl:closure (A.leaf x)⊆T ⁻¹' Icc lo hi:=closure_minimal (fun y hy=>Ioo_subset_Icc_self (inside y hy)) (isClosed_Icc.preimage T.continuous)
  have boundary:closure (A.leaf x)∩S⊆B:=by
    intro y hy
    have m:=cl hy.1
    by_contra h
    change ¬(T y=lo ∨ T y=hi) at h
    obtain ⟨m1,m2⟩:=not_or.mp h
    exact gap y ⟨lt_of_le_of_ne m.1 (Ne.symm m1),lt_of_le_of_ne m.2 m2⟩ hy.2
  apply A.a_positive_smooth_weight_dominated_by_every_missing_boundary_radius_has_a_complete_inverse_squared_physical_metric finer reg bounded hits outside base boundary ρ sr
  · intro q
    exact div_pos (mul_pos (sub_pos.mpr (hx q).1) (sub_pos.mpr (hx q).2)) wp
  · intro o ob q
    have upper:‖T (X q-o)‖≤‖X q-o‖:=by simpa only [show ‖T‖=1 by simpa [T] using un,one_mul] using T.le_opNorm (X q-o)
    change T o=lo ∨ T o=hi at ob
    change (H q-lo)*(hi-H q)/(hi-lo)≤‖X q-o‖
    rcases ob with low|high
    · have dist:H q-lo≤‖X q-o‖:=by rwa [map_sub,low,Real.norm_of_nonneg (show 0≤T (X q)-lo from sub_nonneg.mpr (hx q).1.le)] at upper
      apply le_trans ((div_le_iff₀ wp).mpr (mul_le_mul_of_nonneg_left (by linarith only [(hx q).1.le]:hi-H q≤hi-lo) (sub_nonneg.mpr (hx q).1.le))) dist
    · have dist:hi-H q≤‖X q-o‖:=by rw [map_sub,high,Real.norm_eq_abs,abs_of_nonpos (show T (X q)-hi≤0 from sub_nonpos.mpr (hx q).2.le),neg_sub] at upper;exact upper
      apply le_trans _ dist
      rw [div_le_iff₀ wp,mul_comm (hi-H q)]
      exact mul_le_mul_of_nonneg_right (by linarith only [(hx q).2.le]) (sub_nonneg.mpr (hx q).2.le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.every_leaf_in_a_regular_open_height_gap_has_its_own_complete_normalized_two_face_height_metric
