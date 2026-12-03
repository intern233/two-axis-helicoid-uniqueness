import TwoAxisHelicoid.PaperActualPatchApproximantImmersion
import TwoAxisHelicoid.PaperSingleSheetNearestPointCoverage
import TwoAxisHelicoid.MinimalNormalParameterDerivative
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- With multiplicity one, shrinking a given actual limit patch about
its center gives approximating parametrizations covering EVERY original
point in a fixed ambient ball, on the prescribed blowdown filter. -/
theorem actual_single_sheet_patch_eventually_covers_all_nearby_points
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} {x:E3}
    (finer:(l:Filter ℕ)≤atTop) (positive:∀ j,0<a j) (hx:x∈L \ S) (Q:ActualRegularLimitPatch s a l L x)
    (N:s.carrier→E3) (continuous:Continuous N) (unit:∀ p,‖N p‖=1)
    (orth:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    (single:¬HasDoubleNormalSheets s N a l S L x)
    {d₀ c:ℝ} (d₀p:0<d₀) (cp:0<c)
    (lower:∀ z∈closedBall (0:ℂ) d₀,c*‖z‖≤dist (coordinateToEuclidean (Q.position z)) x) :
    ∃ d ρ:ℝ,0<d ∧ d≤d₀ ∧ d<1/4096 ∧ 0<ρ ∧
      ∀ᶠ j in (l:Filter ℕ),∀ q:s.carrier,dist (a j • coordinateToEuclidean (s.position q)) x<ρ →
        ∃ z∈ball (0:ℂ) d,Q.parameter j z=q := by
  obtain ⟨r,rp,apart⟩:=(no_double_normal_sheets_iff_uniform_physical_normal_separation s N a l finer hx).mp single
  obtain ⟨m,mp,domain,ranks⟩:=actual_regular_patch_eventually_uniform_immersions Q
  let d:=min d₀ m
  have dp:0<d:=lt_min d₀p mp
  have dd:d≤d₀:=min_le_left _ _
  have dm : d ≤ m :=min_le_right _ _
  have dur:=dm.trans_lt domain
  let ρ:=min (r/8) (c*d/8)
  have ep:0<ρ:=lt_min (div_pos rp (by norm_num)) (div_pos (mul_pos cp dp) (by norm_num))
  have er:4*ρ≤r:=by linarith only [show ρ≤r/8 from min_le_left _ _,rp]
  have ec:5*ρ≤c*d:=by linarith only [show ρ≤c*d/8 from min_le_right _ _,ep]
  let P:=coordinateToEuclidean ∘ Q.position
  let Y (j:ℕ)(q:s.carrier):=a j • s.position q
  let X (j:ℕ):=coordinateToEuclidean ∘ Y j
  have uniform:TendstoUniformlyOn (fun j=>X j ∘ Q.parameter j) P (l:Filter ℕ) (closedBall 0 d):=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) d)).mp
      ((coordinateToEuclidean.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values).mono (closedBall_subset_ball dur))
  refine ⟨d,ρ,dp,dd,dur,ep,?_⟩
  filter_upwards [apart,ranks,Metric.tendstoUniformlyOn_iff.mp uniform ρ ep] with j sep invert close
  have emb:IsClosedEmbedding (Y j):=(Homeomorph.smulOfNeZero (a j) (positive j).ne').isClosedEmbedding.comp s.closedEmbedding
  have reg:∀ q,RegularImmersionChart (Y j) (chartAt ℂ q):=fun q=>by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (positive j) 0
  have minimal:∀ q,coordinateMeanCurvature (Y j ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0:=fun q=>by
    simpa only [Y,Function.comp_def,sub_zero] using coordinate_minimal_dilation_translation (positive j).ne' 0 (s.minimal q)
  have tangent:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (Y j ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0:=by
    intro q v
    have deq:fderiv ℝ (Y j ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=a j • fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q):=
      (((s.regular_charts q ((chartAt ℂ q) q) ((chartAt ℂ q).map_source (mem_chart_source ℂ q))).1.differentiableAt (by simp)).hasFDerivAt.const_smul (a j)).fderiv
    rw [deq,smul_apply,map_smul,real_inner_smul_left,orth q v,mul_zero]
  let F:=X j ∘ Q.parameter j
  have diff (z:ℂ) (hz:z∈closedBall 0 d):HasFDerivAt F
      (coordinateToEuclidean.comp (fderiv ℝ (fun z=>a j • s.position (Q.parameter j z)) z)) z:=
    coordinateToEuclidean.hasFDerivAt.comp z (Q.differentiable j z (closedBall_subset_ball dur hz)).hasFDerivAt
  have boundary (z:ℂ) (hz:z∈sphere 0 d):4*ρ≤dist (F z) x:=by
    have h:‖z‖=d:=by simpa only [dist_zero_right] using mem_sphere.mp hz
    have zd:z∈closedBall 0 d:=mem_closedBall.mpr (mem_sphere.mp hz).le
    have l:=lower z (closedBall_subset_closedBall dd zd)
    rw [h] at l
    have near:dist (P z) (F z)<ρ:=close z zd
    have tri:=dist_triangle (P z) (F z) x
    change c*d≤dist (P z) x at l
    linarith
  have pc:dist (F 0) x<ρ:=by
    have w:=close 0 (mem_closedBall_self dp.le)
    change dist (coordinateToEuclidean (Q.position 0)) (F 0)<ρ at w
    simpa only [Q.center,dist_comm x] using w
  have covers:=physical_nearby_points_covered_by_single_normal_separated_disk
    (X j) N (Q.parameter j) x d ρ r dp ep er (by simpa only [X,Y,Function.comp_apply,map_smul] using sep)
    (fun z hz=>(diff z hz).continuousAt.continuousWithinAt) (fun z hz=>(diff z (ball_subset_closedBall hz)).differentiableAt)
    (fun z hz=>by
      rw [(diff z (ball_subset_closedBall hz)).fderiv]
      exact surfaceCartesianEquiv.symm.injective.comp (invert z (closedBall_subset_closedBall dm (ball_subset_closedBall hz))))
    (fun z _=>unit _) (fun z hz v=>by
      obtain ⟨_,_,h⟩:=minimal_normal_parameter_derivative emb.isEmbedding reg minimal continuous unit tangent (diff z (ball_subset_closedBall hz))
      rw [(diff z (ball_subset_closedBall hz)).fderiv,real_inner_comm]
      exact (h v).2) pc boundary
  intro q near
  obtain ⟨z,hz,eq⟩:=covers q (by simpa only [X,Y,Function.comp_apply,map_smul] using near)
  exact ⟨z,hz,emb.injective (surfaceCartesianEquiv.symm.injective eq)⟩
end
end TwoAxisHelicoid.Paper
