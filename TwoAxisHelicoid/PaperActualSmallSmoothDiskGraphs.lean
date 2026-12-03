import TwoAxisHelicoid.PaperActualGlobalDoubleDiskGraphs
import TwoAxisHelicoid.PaperCompactOriginalTangentPlanes
import TwoAxisHelicoid.PaperPhysicalHeightSlope

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Arbitrarily small ordered C¹ normal graphs of two actual original sheets over a compactly contained disk of the limiting parametrization. The only multiplicity input is one genuine moving double seed at the center. -/
theorem BlowdownRegularAtlas.double_sheet_produces_small_smooth_disk_graphs
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z)) →
      let X:=coordinateToEuclidean ∘ Y
      let V:=euclideanUnitChartNormal Y
      HasDoubleNormalSheets s N a l S L (F 0).position →
      ∀ r>0,∀ R>r,closedBall (0:ℂ) R⊆Ω → ∀ ε>0,∀ᶠ i in (l:Filter ℕ),
      ∃ u v:ℂ→ℝ,∃ f g:ℂ→s.carrier,ContDiffOn ℝ ∞ u (ball 0 r) ∧ ContDiffOn ℝ ∞ v (ball 0 r) ∧
        ContinuousOn f (ball 0 r) ∧ ContinuousOn g (ball 0 r) ∧ ∀ w∈ball (0:ℂ) r,
          u w<v w ∧ |u w|+‖fderiv ℝ u w‖<ε ∧ |v w|+‖fderiv ℝ v w‖<ε ∧
          a i • coordinateToEuclidean (s.position (f w))=X w+u w • V w ∧
          a i • coordinateToEuclidean (s.position (g w))=X w+v w • V w := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom double r rp R big sub ε ep
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  let K:=closedBall (0:ℂ) r
  let T:=fun (i:ℕ) (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  have kc:IsCompact K:=isCompact_closedBall _ _
  have within:K⊆Ω:=(closedBall_subset_closedBall big.le).trans sub
  have withinR:ball (0:ℂ) r⊆ball 0 R:=ball_subset_ball big.le
  have ysm (w:ℂ) (hw:w∈Ω):ContDiffAt ℝ ∞ Y w:=(geom w hw).1
  have rx (w:ℂ) (hw:w∈Ω):Injective (fderiv ℝ Y w):=(geom w hw).2
  have sx (w:ℂ) (hw:w∈Ω):ContDiffAt ℝ ∞ X w:=coordinateToEuclidean.contDiff.contDiffAt.comp w (ysm w hw)
  have sv (w:ℂ) (hw:w∈Ω):ContDiffAt ℝ ∞ V w:=smooth_actual_chart_unit_normal (ysm w hw) (rx w hw)
  have normal (w:ℂ) (hw:w∈Ω) : ∀ j:ℂ,⟪fderiv ℝ X w j,V w⟫=0:=by
    intro j
    rw [show fderiv ℝ X w=coordinateToEuclidean.comp (fderiv ℝ Y w) from
      (coordinateToEuclidean.hasFDerivAt.comp w ((ysm w hw).differentiableAt (by simp)).hasFDerivAt).fderiv]
    let e:=OpenPartialHomeomorph.refl ℂ
    exact (chartEuclideanTangent_iff_unitNormal (F:=Y) (e:=e) (z:=w) (rx w hw) _).mp ⟨j,rfl⟩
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
  have phys (w:ℂ):X w=(F w).position:=surfaceEuclidean_toCartesian _
  have fresh (w:ℂ) (_:w∈K):X w∈L \ S:=by rw [phys];exact A.leaf_subset_regular reg (F w).mem_leaf
  obtain ⟨δ,dp,angles⟩:=A.uniform_tangent_planes_near_compact_parameter hN_unit hN_perp hfiner regular hits outside kc X V
    (fun w hw=>(sx w (within hw)).continuousAt.continuousWithinAt) (fun w hw=>(sv w (within hw)).continuousAt) fresh
    (fun w hw=>by
      let patchNormal:=fun z:{v:E3 // v∈L \ S}=>euclideanUnitChartNormal (A.patches z.val z.property).position 0
      have same:(⟨X w,fresh w hw⟩ : {v:E3 // v∈L \ S})=⟨(F w).position,A.leaf_subset_regular reg (F w).mem_leaf⟩:=Subtype.ext (phys w)
      change V w=patchNormal ⟨X w,fresh w hw⟩ ∨ V w= -patchNormal ⟨X w,fresh w hw⟩
      rw [same]
      exact A.cover_chart_normal_at_center reg F w (sf w (within hw)) (rx w (within hw))) kp
  let η:=min κ δ
  have ηp:0<η:=lt_min kp dp
  filter_upwards [A.double_sheet_produces_actual_global_disk_graphs hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op sf geom double R (rp.trans big) sub η ηp,angles] with i graphs all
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
    obtain ⟨sy,iy,ort⟩:=scaled_original_surface_smooth_normal_chart s hN_perp (A.positive i) (f w)
    obtain ⟨su,_,slope⟩:=smooth_height_and_slope_from_physical_normal (chartAt ℂ (f w)) (mem_chart_source ℂ (f w))
      (sx w wu) (sv w wu) sy iy ort (hN_unit _) uv (normal w wu) (near.trans kh)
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
