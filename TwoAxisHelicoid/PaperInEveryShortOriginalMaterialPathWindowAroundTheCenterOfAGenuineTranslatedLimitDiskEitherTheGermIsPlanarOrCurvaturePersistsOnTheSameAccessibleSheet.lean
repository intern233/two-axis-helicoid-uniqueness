import TwoAxisHelicoid.PaperVanishingCurvatureInOnePointedMaterialWindowForcesAConstantTangentPlaneOnAnActualOpenMinimalDisk
import TwoAxisHelicoid.PaperAPlanarGermOrLocalHeightExtremumOfOneTranslatedOriginalLimitDiskPropagatesOverEveryActualMinimalDiskMeetingItAtTheSamePoint
import TwoAxisHelicoid.PaperOriginalLipschitzMaterialDisksLiftIntoTheTrueRescaledNormalCoordinatesWithTheSameLipschitzConstantAndPrescribedCenter
import TwoAxisHelicoid.PaperDyadicPhysicalPathConcatenation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff NNReal

theorem CenteredOriginalLimitDisk.every_short_path_budget_contains_one_fixed_parameter_subdisk_on_the_actual_marked_sheet
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (bp:∀i,0<b i){R:ℝ}(rp:0<R):
    let Z:=fun i=>coordinateToEuclidean ∘ centeredCurvatureDilation s.position (q i) (b i)
    ∃d>0,d<Q.radius ∧ ∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) d,
      HasShortPhysicalPath (Z i) (Q.parameter i 0) (Q.parameter i z) R := by
  intro Z
  let r:=Q.radius/2
  have pos:0<r:=half_pos Q.positive
  have lt:r<Q.radius:=half_lt_self Q.positive
  obtain ⟨K,lip⟩:=Q.recentered_original_uniform_physical_lipschitz lt
  let d:=min r (R/((K:ℝ)+1))
  have denom:0<(K:ℝ)+1:=by positivity
  have dp:0<d:=lt_min pos (div_pos rp denom)
  refine ⟨d,dp,(min_le_left _ _).trans_lt lt,?_⟩
  filter_upwards [lip] with i lip
  have cont:ContinuousOn (Q.parameter i) (closedBall 0 r):=by
    apply (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).isEmbedding.continuousOn_iff.mpr
    exact fun z hz=>(Q.differentiable i z (closedBall_subset_ball lt hz)).continuousAt.continuousWithinAt
  intro z hz
  have zr:z∈closedBall (0:ℂ) r:=ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hz)
  have path:=a_convex_physical_material_chart_bounds_short_material_paths_between_all_parameter_points (Z i) (Q.parameter i) (convex_closedBall 0 r) cont K.coe_nonneg (fun u hu v hv=>lip.dist_le_mul u hu v hv) 0 (mem_closedBall_self pos.le) z zr
  apply path.mono
  rw [dist_zero_left]
  have cap:d*((K:ℝ)+1)≤R:=(le_div_iff₀ denom).mp (min_le_right _ _)
  have small:=mem_ball_zero_iff.mp hz
  nlinarith only [cap,mul_le_mul_of_nonneg_right small.le K.coe_nonneg,dp.le]

/-- Small curvature on intrinsically accessible material alone forces a flat
limit germ. This uses radial curves on the same sheet as the exact mark. -/
theorem CenteredOriginalLimitDisk.curvature_persists_in_every_short_material_window_unless_the_germ_at_its_center_is_planar
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (bp:∀i,0<b i){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){R:ℝ}(rp:0<R):
    let Z:=fun i=>coordinateToEuclidean ∘ centeredCurvatureDilation s.position (q i) (b i)
    let x:=coordinateToEuclidean (Q.position 0)
    (∃m:E3,‖m‖=1 ∧ HasCenteredOriginalFlatGerm s q b l m (inner ℝ m x) x) ∨
    ∃c>0,∀ᶠ i in (l:Filter ℕ),∃p:s.carrier,
      HasShortPhysicalPath (Z i) (Q.parameter i 0) p R ∧ c ≤ surfaceCurvatureScale (fun z=>b i • s.position z) p := by
  classical
  intro Z x
  by_contra! bad
  obtain ⟨nonflat,decay⟩:=bad
  obtain ⟨d₁,d₁p,_,arcs⟩:=Q.every_short_path_budget_contains_one_fixed_parameter_subdisk_on_the_actual_marked_sheet bp rp
  obtain ⟨d₂,K,d₂p,d₂r,kp,curves⟩:=Q.recentered_original_radial_subpaths_in_ball zero_lt_one
  let d:=min d₁ d₂
  have dp:0<d:=lt_min d₁p d₂p
  have dr:d<Q.radius:=(min_le_right _ _).trans_lt d₂r
  let X:=coordinateToEuclidean ∘ s.position
  let v:=fun i=>N (X (Q.parameter i 0))
  obtain ⟨m,mu,cv⟩:=norm_one_field_ultrafilter_limit l v (fun i=>normal.unit _ (mem_range_self _))
  apply nonflat m mu
  let T:=(innerSL ℝ m).comp coordinateToEuclidean
  let f:=T ∘ Q.position
  have df(z:ℂ)(hz:z∈ball 0 d):HasFDerivAt f (0:ℂ→L[ℝ]ℝ) z:=by
    have inside:=ball_subset_ball dr.le hz
    have cvz:Tendsto (fun i=>N (X (Q.parameter i z))) (l:Filter ℕ) (𝓝 m):=by
      apply Metric.tendsto_nhds.mpr
      intro ε ep
      let B:=ε/(2*K)
      have bp':0<B:=div_pos ep (by positivity)
      filter_upwards [arcs,curves,decay B bp',Metric.tendsto_nhds.mp cv _ (half_pos ep)] with i short curve small near
      let γ:=fun t:ℝ=>Q.parameter i (t • z)
      have hz₂:z∈ball (0:ℂ) d₂:=ball_subset_ball (min_le_right _ _) hz
      have der(t:ℝ)(ht:t∈Icc (0:ℝ) 1):=((curve z hz₂ t ht).2.1.add_const (b i • X (q i)))
      have h:=original_scaled_curve_normal_variation s normal (bp i) (γ:=γ) bp'.le (fun t ht=>by
        simpa only [X,γ,centeredCurvatureDilation,Function.comp_apply,map_smul,map_sub,smul_sub,sub_add_cancel] using der t ht)
        (fun t ht=>by
          have nn:‖t • z‖≤‖z‖:=by rw [norm_smul,Real.norm_of_nonneg ht.1];exact mul_le_of_le_one_left (norm_nonneg _) ht.2
          have hh:t • z∈ball (0:ℂ) d₁:=mem_ball_zero_iff.mpr (nn.trans_lt ((mem_ball_zero_iff.mp hz).trans_le (min_le_left _ _)))
          exact (small _ (short _ hh)).le) (fun t ht=>(curve z hz₂ t ht).2.2)
      change ‖N (X (Q.parameter i ((1:ℝ) • z)))-N (X (Q.parameter i ((0:ℝ) • z)))‖≤B*K at h
      rw [one_smul,zero_smul,←dist_eq_norm] at h
      have eq:B*K=ε/2:=by dsimp [B];field_simp [kp.ne']
      rw [eq] at h
      exact (dist_triangle _ (v i) _).trans_lt (by linarith only [h,near,show v i=N (X (Q.parameter i 0)) from rfl])
    have orth:=Q.centered_derivative_perpendicular bp normal inside cvz
    have eq:T.comp (fderiv ℝ Q.position z)=0:=by
      ext v
      exact (real_inner_comm _ _).trans (orth v)
    exact eq ▸ (T.hasFDerivAt.comp z (Q.analytic z inside).differentiableAt.hasFDerivAt)
  refine ⟨Q,0,mem_ball_self Q.positive,rfl,?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self dp)] with z hz
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0:ℂ) d).isPreconnected
    (fun z hz=>(df z hz).differentiableAt.differentiableWithinAt) (fun z hz=>(df z hz).fderiv) hz (mem_ball_self dp)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.curvature_persists_in_every_short_material_window_unless_the_germ_at_its_center_is_planar
