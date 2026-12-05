import TwoAxisHelicoid.PaperThereIsOneUnorientedPlaneDirectionChoiceOnEveryOriginalScaleWhosePhysicalPlaneDisksAreSimultaneouslySampledOnAllBoundedWindowsWithVanishingNormalAndPositionErrors
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

theorem a_limit_of_increasingly_accurately_sampled_moving_spatial_planes_is_witnessed_in_every_position_and_normal_window_of_the_fixed_limiting_plane
    {ι P:Type*} {l:Filter ι} (X N:P→E3) {a:ι→ℝ} {u:ι→E3} (unit:∀i,‖u i‖=1) {n:E3}
    (conv:Tendsto u l (𝓝 n)) (tests:∀R ε:ℝ,0<ε→∀ᶠ i in l,OriginalCentralPlaneMaterialTest X N (a i) (u i) R ε)
    (x:E3) (level:inner ℝ x n=0) {ρ ε:ℝ} (rp:0<ρ) (ep:0<ε):
    ∀ᶠ i in l,∃p:P,dist (a i • X p) x<ρ ∧ (‖N p-n‖<ε ∨ ‖N p+n‖<ε) := by
  let v(i:ι):E3 := x-inner ℝ x (u i) • u i
  have dots : Tendsto (fun i=>inner ℝ x (u i)) l (𝓝 (inner ℝ x n)) := tendsto_const_nhds.inner conv
  have cv:Tendsto v l (𝓝 x) := by
    simpa only [v,level,zero_smul,sub_zero] using (tendsto_const_nhds (x:=x)).sub (dots.smul conv)
  have onPlane(i:ι):inner ℝ (v i) (u i)=0 := by
    dsimp [v]
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,sub_self]
  let δ := min (ρ/2) (ε/2)
  have dp:0<δ := lt_min (half_pos rp) (half_pos ep)
  filter_upwards [tests (‖x‖+1) δ dp,cv.norm.eventually_lt_const (lt_add_one _),Metric.tendsto_nhds.mp cv (ρ/2) (half_pos rp),Metric.tendsto_nhds.mp conv (ε/2) (half_pos ep)] with i all bound clos normal
  obtain ⟨p,near,good⟩ := all (v i) bound.le (onPlane i)
  refine ⟨p,(dist_triangle _ (v i) _).trans_lt (by linarith only [near,clos,show δ≤ρ/2 from min_le_left _ _]),?_⟩
  have budget:δ≤ε/2 := min_le_right _ _
  rcases good with pos|neg
  · left
    rw [←dist_eq_norm] at pos ⊢
    exact (dist_triangle _ (u i) _).trans_lt (by linarith only [pos,normal,budget])
  · right
    rw [←sub_neg_eq_add,←dist_eq_norm] at neg ⊢
    have a := dist_triangle (N p) (-(u i)) (-n)
    rw [dist_neg_neg] at a
    exact a.trans_lt (by linarith only [neg,normal,budget])

/-- A central normal obtained as any cluster value of a full material sampling
choice at the actual scales gives the genuine flat plane of the same atlas. -/
theorem RawEndLimit.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane
    {s:PaperSurface} {a:ℕ→ℝ} (D:RawEndLimit s a) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3} (choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u)
    {n:E3} (conv:Tendsto (fun i=>u (a i)) (D.l:Filter ℕ) (𝓝 n)):
    IsFlatBlowdownPlane D.atlas n 0 := by
  let X:=coordinateToEuclidean ∘ s.position
  have unit:‖n‖=1 := tendsto_nhds_unique conv.norm (by simpa only [choice.1] using (tendsto_const_nhds (f:=(D.l:Filter ℕ)) (x:=(1:ℝ))))
  obtain ⟨x,hx,free⟩ := physical_affine_plane_has_point_off_one_dimensional_set D.dimension unit 0
  obtain ⟨_,un,orth⟩ := original_geometric_normal_in_physical_chart s rfl normal
  apply D.atlas.flat_plane_of_original_normal_approximations D.finer D.regular D.hits D.outside (N ∘ X) un orth unit ⟨x,free,(real_inner_comm _ _).trans hx⟩
  have zero:Tendsto a (D.l:Filter ℕ) (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨D.shrinks.mono_left D.finer,.of_forall D.atlas.positive⟩
  intro y onPlane ρ ε rp ep
  exact a_limit_of_increasingly_accurately_sampled_moving_spatial_planes_is_witnessed_in_every_position_and_normal_window_of_the_fixed_limiting_plane X (N ∘ X) (fun i=>choice.1 (a i)) conv (fun R e hp=>zero.eventually (choice.2 R e hp)) y onPlane rp ep

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_limit_of_increasingly_accurately_sampled_moving_spatial_planes_is_witnessed_in_every_position_and_normal_window_of_the_fixed_limiting_plane
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_cluster_of_the_moving_sampled_unit_normals_of_an_unmarked_original_surface_gives_its_actual_central_plane
