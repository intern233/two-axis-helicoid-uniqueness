import TwoAxisHelicoid.PaperPrescribedOriginalMarksAreTheCentersOfUniformAnalyticDisksWhosePhysicalLowerChordBoundsAreProportionalToAnyGivenTrueCurvatureWindowRadius
import TwoAxisHelicoid.PaperRawUniformNearbyUnorientedNormals
import TwoAxisHelicoid.PaperTheActualAnalyticDisksOnAPointedGeodesicPlaneHaveIdenticalSpatialGermsAtEveryRepeatedValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold

/-- A true regular common-filter disk specifies the limiting unoriented tangent plane
of every nearby original material seed, also for translated nonflat limits. -/
theorem CenteredOriginalLimitDisk.all_nearby_material_normals_approach_its_actual_unoriented_normal_under_a_physical_curvature_bound
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {u:ℂ}(iu:u∈ball (0:ℂ) Q.radius):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let x:=coordinateToEuclidean (Q.position u)
    let N:=ν ∘ coordinateToEuclidean ∘ s.position
    let n:=euclideanUnitChartNormal Q.position u
    (∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<R → surfaceCurvatureScale (Y i) v≤B) →
    ∀ε>0,∃ρ>0,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<ρ → ‖N v-n‖<ε ∨ ‖N v+n‖<ε := by
  intro Y Z x N n ⟨R,rp,B,bounds⟩ ε ep
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  apply uniform_physical_neighborhood_of_all_selected_points finer
  intro p conv
  let K:=max B 1
  have kp:0<K:=zero_lt_one.trans_le (le_max_right _ _)
  let r:=min (R/8) (1/K)
  have pos:0<r:=lt_min (by positivity) (one_div_pos.mpr kp)
  have rR:r≤R/8:=min_le_left _ _
  have small:r*K≤1:=(le_div_iff₀ kp).mp (min_le_right _ _)
  obtain ⟨_,_,_,build⟩:=prescribed_moving_material_marks_are_the_original_centers_of_one_true_analytic_disk_with_chord_bounds_proportional_to_the_window_length
  obtain ⟨G,_,at0,seed,_⟩:=build s l q p b pos conv (by
    filter_upwards [bounds,Metric.tendsto_nhds.mp conv (R/2) (half_pos rp)] with i cap pc
    refine ⟨bp i,?_⟩
    intro v close
    have near:=dist_triangle (Z i v) (Z i (p i)) x
    exact (cap v (by linarith)).trans ((le_max_left _ _).trans ((le_div_iff₀ pos).mpr (by linarith only [small,mul_comm K r]))))
  have iz:(0:ℂ)∈ball (0:ℂ) G.radius:=mem_ball_self G.positive
  have emb(i:ℕ):IsEmbedding (Y i):=(centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).isEmbedding
  have reg(i:ℕ)(v:s.carrier):RegularImmersionChart (Y i) (chartAt ℂ v):=regular_chart_positive_dilation (s.regular_charts v) (bp i) _
  have same: (fderiv ℝ G.position 0).range=(fderiv ℝ Q.position u).range:=
    embedded_c1_limits_same_tangent_plane Y emb reg G.parameter Q.parameter isOpen_ball isOpen_ball
      (fun z hz=>(G.analytic z hz).contDiffAt) (fun z hz=>(Q.analytic z hz).contDiffAt)
      G.differentiable Q.differentiable G.derivatives Q.derivatives iz iu (G.values.tendsto_at iz)
      (Q.values.tendsto_at iu) (surfaceCartesianEquiv.symm.injective at0) (G.regular _ iz) (Q.regular _ iu)
  let T:=coordinateToEuclidean.comp (fderiv ℝ G.position 0)
  have perp(v:ℂ):inner ℝ (T v) n=0:=by
    obtain ⟨w,eq⟩:=(show fderiv ℝ G.position 0 v∈(fderiv ℝ Q.position u).range from same ▸ ⟨v,rfl⟩)
    change inner ℝ (coordinateToEuclidean (fderiv ℝ G.position 0 v)) n=0
    rw [←eq]
    exact (chartEuclideanTangent_iff_unitNormal (F:=Q.position) (e:=OpenPartialHomeomorph.refl ℂ) (z:=u) (Q.regular u iu) _).mp ⟨w,rfl⟩
  let J:=fun i=>fderiv ℝ (Y i ∘ G.parameter i) 0
  let post: (ℂ→L[ℝ](Fin 3→ℝ))→L[ℝ](ℂ→L[ℝ]E3):=ContinuousLinearMap.compL ℝ ℂ (Fin 3→ℝ) E3 coordinateToEuclidean
  have lim:Tendsto (fun i=>coordinateToEuclidean.comp (J i)) (l:Filter ℕ) (𝓝 T):=
    post.continuous.continuousAt.tendsto.comp (G.derivatives.tendsto_at iz)
  have close:=lim.eventually (nearby_regular_chart_normals (surfaceCartesianEquiv.symm.injective.comp (G.regular 0 iz)) (euclideanUnitChartNormal_unit (Q.regular u iu)) perp ep)
  filter_upwards [close,seed] with i cap orig
  have estimate:=cap (N (p i)) (unit (p i)) (by
    intro v
    let m:=G.parameter i 0
    obtain ⟨A,_,jet⟩:=embedded_surface_parameter_chart_derivative (emb i) (reg i m) (mem_chart_source ℂ m) (G.differentiable i 0 iz).hasFDerivAt
    let f:=s.position ∘ (chartAt ℂ m).symm
    have sf:=((s.regular_charts m) _ ((chartAt ℂ m).map_source (mem_chart_source ℂ m))).1
    have der:fderiv ℝ (Y i ∘ (chartAt ℂ m).symm) ((chartAt ℂ m) m)=b i • fderiv ℝ f ((chartAt ℂ m) m):=
      (((sf.differentiableAt (by simp)).hasFDerivAt.sub_const (s.position (q i)))).const_smul (b i) |>.fderiv
    change inner ℝ (coordinateToEuclidean (fderiv ℝ (Y i ∘ G.parameter i) 0 v)) (N (p i))=0
    rw [←jet,ContinuousLinearMap.comp_apply]
    change inner ℝ (coordinateToEuclidean (fderiv ℝ (Y i ∘ (chartAt ℂ m).symm) ((chartAt ℂ m) m) (A v))) (N (p i))=0
    rw [der,smul_apply,map_smul,real_inner_smul_left,←orig]
    exact mul_eq_zero_of_right _ (orth m (A v)))
  exact min_lt_iff.mp estimate
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.all_nearby_material_normals_approach_its_actual_unoriented_normal_under_a_physical_curvature_bound
