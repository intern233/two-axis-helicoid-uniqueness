import TwoAxisHelicoid.PaperJoinedCircleTangentHomology

/-! A single transverse crossing: actual smooth joined loop, actual homology, and intrinsic spin. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2300000

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- For any genus, the global oriented smoothing of a specified transverse intersection
exists and its true tangent H₁ class is the sum of those of the original regular loops.
All local smallness and winding control are derived from the smooth input maps. -/
theorem actual_transverse_loops_have_joined_tangent_sum (u v : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v.map))
    (cross : circleRealParameter u.map 0=circleRealParameter v.map 0)
    (W : TopologicalSpace.Opens Y) (cw : circleRealParameter u.map 0∈W) :
    let c := chartAt ℂ (circleRealParameter u.map 0)
    crossingDeterminant (deriv (c ∘ circleRealParameter u.map) 0) (deriv (c ∘ circleRealParameter v.map) 0)≠0 →
    ∃ (U : TopologicalSpace.Opens Y)
      (R : SurfaceCrossingResolution (circleRealParameter u.map) (circleRealParameter v.map) U) (w : RegularSpinCurve Y),
      circleRealParameter u.map 0∈U ∧ U≤W ∧ R.scale<1/8 ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
      (∀ t∈Icc (0:ℝ) 1,w.map (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t)) ∧
      w.tangentClass=u.tangentClass+v.tangentClass := by
  intro c transverse
  let f := circleRealParameter u.map
  let g := circleRealParameter v.map
  let y := f 0
  let A := deriv (c ∘ f) 0
  let B := deriv (c ∘ g) 0
  let C := crossingTangentCone A B
  let N : TopologicalSpace.Opens Y := ⟨(W : Set Y)∩c.source,W.isOpen.inter c.open_source⟩
  have n0 : y∈N := ⟨cw,mem_chart_source ℂ y⟩
  obtain ⟨U,zu,inc,⟨e⟩⟩ := surface_disk_neighborhood N y n0
  let _ : ContractibleSpace U := e.contractibleSpace
  have incU : (U : Set Y)⊆c.source := fun z hz=>(inc hz).2
  have uf : f ⁻¹' (U : Set Y) ∈ 𝓝 (0:ℝ) := f.continuous.continuousAt (U.isOpen.mem_nhds zu)
  have vg : g ⁻¹' (U : Set Y) ∈ 𝓝 (0:ℝ) := g.continuous.continuousAt (U.isOpen.mem_nhds (cross ▸ zu))
  have sf : ContDiffAt ℝ ∞ (c ∘ f) 0 := (contMDiffAt_iff_target.mp (hu 0)).2.contDiffAt
  have sg : ContDiffAt ℝ ∞ (c ∘ g) 0 := by
    change ContDiffAt ℝ ∞ (chartAt ℂ (f 0) ∘ g) 0
    rw [show f 0=g 0 from cross]
    exact (contMDiffAt_iff_target.mp (hv 0)).2.contDiffAt
  have df : ContinuousAt (deriv (c ∘ f)) 0 := (sf.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply (continuousAt_const (y:=(1:ℝ)))
  have dg : ContinuousAt (deriv (c ∘ g)) 0 := (sg.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply (continuousAt_const (y:=(1:ℝ)))
  have op : IsOpen C := crossingTangentCone_open _ _
  obtain ⟨ua,va⟩ := crossingTangentCone_directions transverse
  have du : deriv (c ∘ f) ⁻¹' C∈𝓝 (0:ℝ) := df (op.mem_nhds ua)
  have dv : deriv (c ∘ g) ⁻¹' C∈𝓝 (0:ℝ) := dg (op.mem_nhds va)
  obtain ⟨ε,ep,near⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem uf du) (inter_mem vg dv))
  obtain ⟨R,sz⟩ := surface_transverse_curves_have_local_resolution hu hv cross U.isOpen zu transverse
    (min (1/8) (ε/3)) (lt_min (by norm_num) (by positivity))
  have small := sz.trans_le (min_le_left _ _)
  have leps := sz.trans_le (min_le_right _ _)
  have old (s : ℝ) (h : s∈Icc (-2*R.scale) (2*R.scale)) :
      (f s∈U ∧ deriv (c ∘ f) s∈C) ∧ (g s∈U ∧ deriv (c ∘ g) s∈C) := by
    apply near
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [h.1,h.2]
  obtain ⟨w,hw,eq,_⟩ := surface_crossing_resolution_closes_to_regular_circle R small
    (circleRealParameter_periodic u.map) (circleRealParameter_periodic v.map) (fun t=>⟨hu t,u.regular t⟩)
    (fun t=>⟨hv t,v.regular t⟩)
  exact ⟨U,R,w,zu,fun z hz=>(inc hz).1,small,hw,eq,joined_regular_circle_tangent_homology u v w hu hv hw R small
    incU eq transverse (fun t h=>(old t h).1) (fun t h=>(old t h).2)⟩

/-- The actual +1 correction at a transverse intersection. It holds for the same globally
constructed smooth joined circle which represents the sum of the two original base homology
classes, for every original smooth spin square on every Riemann surface. -/
theorem paper_spin_winding_at_actual_transverse_join
    (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
    [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)
    (u v : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v.map))
    (cross : circleRealParameter u.map 0=circleRealParameter v.map 0)
    (W : TopologicalSpace.Opens Y) (cw : circleRealParameter u.map 0∈W) :
    let c := chartAt ℂ (circleRealParameter u.map 0)
    crossingDeterminant (deriv (c ∘ circleRealParameter u.map) 0) (deriv (c ∘ circleRealParameter v.map) 0)≠0 →
    ∃ (U : TopologicalSpace.Opens Y)
      (R : SurfaceCrossingResolution (circleRealParameter u.map) (circleRealParameter v.map) U) (w : RegularSpinCurve Y),
      circleRealParameter u.map 0∈U ∧ U≤W ∧ R.scale<1/8 ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
      (∀ t∈Icc (0:ℝ) 1,w.map (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t)) ∧
      geometricCircleHomologyClass w.map=geometricCircleHomologyClass u.map+geometricCircleHomologyClass v.map ∧
      w.spinValue E μ hμ=u.spinValue E μ hμ+v.spinValue E μ hμ+1 := by
  intro c transverse
  obtain ⟨U,R,w,zu,inc,sm,hw,eq,h⟩ := actual_transverse_loops_have_joined_tangent_sum u v hu hv cross W cw transverse
  have base := congrArg (geometricSingularH1Map (nonzeroTangentProjection (Y:=Y))) h
  refine ⟨U,R,w,zu,inc,sm,hw,eq,?_,?_⟩
  · simpa only [RegularSpinCurve.tangentClass,map_add,regularCurveTangentH1_projection] using base
  · rw [w.spin_eq_character E μ hμ,u.spin_eq_character E μ hμ,v.spin_eq_character E μ hμ,h,map_add]
    have two : (1:ZMod 2)+1=0 := by decide
    generalize surfaceTangentSpinCharacter E μ hμ u.tangentClass=x
    generalize surfaceTangentSpinCharacter E μ hμ v.tangentClass=z
    calc
      x+z+1=x+1+(z+1)+1-(1+1) := by abel
      _ = _ := by rw [two,sub_zero]

end TwoAxisHelicoid.Paper
