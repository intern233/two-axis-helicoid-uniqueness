import TwoAxisHelicoid.PaperTrueOriginalAreaConcentrationAtOnePointOfAMovingRegularSecondaryLeafProvidesTwoDistinctStrictlyOrderedArbitrarilySmallActualOriginalNormalGraphsOnEveryCompactlyContainedCoveringDisk
import TwoAxisHelicoid.PaperPhysicalHeightSlope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
/-- Two distinct original sheets over a repeated or embedded immersed
parameter disk have arbitrarily small height and first derivatives together. -/
theorem RegularCenteredMaterialTrack.area_concentration_at_its_center_produces_two_actual_smooth_original_normal_graphs_with_arbitrarily_small_first_jets_on_each_compact_disk
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(op:IsOpen Ω)
    (track:RegularCenteredMaterialTrack q b l (coordinateToEuclidean ∘ F) Ω)
    (geom:∀z∈Ω,ContDiffAt ℝ ∞ F z ∧ Injective (fderiv ℝ F z)):
    let T:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) v)
    let X:=coordinateToEuclidean ∘ F
    let V:=euclideanUnitChartNormal F
    X 0∈areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((T i) ⁻¹' U)) (l:Filter ℕ) →
    ∀ r>0,∀ R>r,closedBall (0:ℂ) R⊆Ω → ∀ ε>0,∀ᶠ i in (l:Filter ℕ),
      ∃ u v:ℂ→ℝ,∃ f g:ℂ→s.carrier,ContDiffOn ℝ ∞ u (ball 0 r) ∧ ContDiffOn ℝ ∞ v (ball 0 r) ∧
        ContinuousOn f (ball 0 r) ∧ ContinuousOn g (ball 0 r) ∧ ∀ w∈ball (0:ℂ) r,
          u w<v w ∧ |u w|+‖fderiv ℝ u w‖<ε ∧ |v w|+‖fderiv ℝ v w‖<ε ∧ T i (f w)=X w+u w • V w ∧ T i (g w)=X w+v w • V w := by
  intro T X V conc r rp R big sub ε ep
  obtain ⟨_,hN_unit,hN_perp⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let K:=closedBall (0:ℂ) r
  have kc:IsCompact K:=isCompact_closedBall _ _
  have within:K⊆Ω:=(closedBall_subset_closedBall big.le).trans sub
  have withinR:ball (0:ℂ) r⊆ball 0 R:=ball_subset_ball big.le
  have ysm (w:ℂ) (hw:w∈Ω):ContDiffAt ℝ ∞ F w:=(geom w hw).1
  have rx (w:ℂ) (hw:w∈Ω):Injective (fderiv ℝ F w):=(geom w hw).2
  have sx (w:ℂ) (hw:w∈Ω):ContDiffAt ℝ ∞ X w:=coordinateToEuclidean.contDiff.contDiffAt.comp w (ysm w hw)
  have sv (w:ℂ) (hw:w∈Ω):ContDiffAt ℝ ∞ V w:=smooth_actual_chart_unit_normal (ysm w hw) (rx w hw)
  have perpendicular (w:ℂ) (hw:w∈Ω) : ∀ j:ℂ,⟪fderiv ℝ X w j,V w⟫=0:=by
    intro j
    rw [show fderiv ℝ X w=coordinateToEuclidean.comp (fderiv ℝ F w) from
      (coordinateToEuclidean.hasFDerivAt.comp w ((ysm w hw).differentiableAt (by simp)).hasFDerivAt).fderiv]
    let e:=OpenPartialHomeomorph.refl ℂ
    exact (chartEuclideanTangent_iff_unitNormal (F:=F) (e:=e) (z:=w) (rx w hw) _).mp ⟨j,rfl⟩
  have cx:ContinuousOn (fun w=>‖fderiv ℝ X w‖) K:=fun w hw=>((sx w (within hw)).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  have cv:ContinuousOn (fun w=>‖fderiv ℝ V w‖) K:=fun w hw=>((sv w (within hw)).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  obtain ⟨B,Bd⟩:=kc.bddAbove_image (cx.add cv)
  let C:=max B 1
  have cp:0<C:=(zero_lt_one.trans_le (le_max_right _ _))
  have control (w:ℂ) (hw:w∈K):‖fderiv ℝ X w‖+‖fderiv ℝ V w‖≤C:=(Bd ⟨w,hw,rfl⟩).trans (le_max_left _ _)
  let κ:=min (1/4) (ε/(4*C+2))
  have kp:0<κ:=lt_min (by norm_num) (div_pos ep (by positivity))
  have kh:κ<1/2:=(min_le_left _ _).trans_lt (by norm_num)
  have numeric:κ+2*(κ*C)<ε:=by
    have a:κ*(4*C+2)≤ε:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_pos kp cp]
  obtain ⟨δ,dp,angles⟩:=track.original_tangent_planes_approach_the_parameter_tangent_planes_uniformly_on_every_compact_parameter_set finer bp normal kc within geom κ kp
  let η:=min κ δ
  have ηp:0<η:=lt_min kp dp
  filter_upwards [track.area_concentration_at_its_center_produces_two_ordered_actual_original_normal_graphs_on_every_compactly_contained_disk finer bp normal op geom conc R (rp.trans big) sub η ηp,angles] with i graphs all
  obtain ⟨u,v,f,g,cu,cv',cf,cg,good⟩:=graphs
  have improve (u:ℂ→ℝ) (f:ℂ→s.carrier) (cu:ContinuousOn u (ball 0 R)) (cf:ContinuousOn f (ball 0 R))
      (message:∀ w∈ball (0:ℂ) R,|u w|<η ∧ T i (f w)=X w+u w • V w) (w:ℂ) (hw:w∈ball 0 r):
      ContDiffAt ℝ ∞ u w ∧ |u w|+‖fderiv ℝ u w‖<ε:=by
    have wc:w∈K:=ball_subset_closedBall hw
    have rw':w∈ball (0:ℂ) R:=withinR hw
    have wu:w∈Ω:=within wc
    obtain ⟨us,hit⟩:=message w rw'
    have uv:‖V w‖=1:=euclideanUnitChartNormal_unit (rx w wu)
    have gap:dist (T i (f w)) (X w)=|u w|:=by rw [hit,dist_eq_norm,show X w+u w • V w-X w=u w • V w by abel,norm_smul,Real.norm_eq_abs,uv,mul_one]
    have near:=all w wc (f w) (show dist (T i (f w)) (X w)<δ by rw [gap];exact us.trans_le (min_le_right _ _))
    obtain ⟨sy,iy,ort⟩:=centered_original_dilation_has_a_genuine_smooth_immersed_chart_with_the_original_material_normal hN_perp (q i) (f w) (bp i)
    obtain ⟨su,_,slope⟩:=smooth_height_and_slope_from_physical_normal (chartAt ℂ (f w)) (mem_chart_source ℂ (f w))
      (sx w wu) (sv w wu) sy iy ort (hN_unit _) uv (perpendicular w wu) (near.trans kh)
      (cf.continuousAt (isOpen_ball.mem_nhds rw')) (cu.continuousAt (isOpen_ball.mem_nhds rw'))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds rw') (fun y hy=>(message y hy).2))
    have uh:|u w|≤κ:=us.le.trans (min_le_left _ _)
    have upper:=add_le_add (mul_le_mul_of_nonneg_right near.le (norm_nonneg (fderiv ℝ X w)))
      (mul_le_mul_of_nonneg_right uh (norm_nonneg (fderiv ℝ V w)))
    rw [←mul_add] at upper
    have c:=mul_le_mul_of_nonneg_left (control w wc) kp.le
    exact ⟨su,lt_of_le_of_lt (add_le_add uh (slope.trans (mul_le_mul_of_nonneg_left (upper.trans c) (by norm_num)))) numeric⟩
  have first:=improve u f cu cf (fun w hw=>⟨(good w hw).2.1,(good w hw).2.2.2.1⟩)
  have second:=improve v g cv' cg (fun w hw=>⟨(good w hw).2.2.1,(good w hw).2.2.2.2⟩)
  exact ⟨u,v,f,g,fun w hw=>(first w hw).1.contDiffWithinAt,fun w hw=>(second w hw).1.contDiffWithinAt,
    cf.mono withinR,cg.mono withinR,fun w hw=>⟨(good w (withinR hw)).1,(first w hw).2,(second w hw).2,(good w (withinR hw)).2.2.2⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RegularCenteredMaterialTrack.area_concentration_at_its_center_produces_two_actual_smooth_original_normal_graphs_with_arbitrarily_small_first_jets_on_each_compact_disk
