import TwoAxisHelicoid.PaperSelfCrossingComponentTangents
import TwoAxisHelicoid.PaperActualTransverseSpinCorrection
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The two curves obtained by smoothing a transverse self-crossing conserve the
original tangent homology class and satisfy the predicted intrinsic spin correction. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2100000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem actual_self_crossing_tangent_sum (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) (cross : circleRealParameter u.map 0=circleRealParameter u.map s)
    (W : TopologicalSpace.Opens Y) (cw : circleRealParameter u.map 0∈W) :
    let f := circleRealParameter u.map
    let g := fun t : ℝ=>f (t+s)
    let e := chartAt ℂ (f 0)
    crossingDeterminant (deriv (e ∘ f) 0) (deriv (e ∘ g) 0)≠0 →
    ∃ (U : TopologicalSpace.Opens Y) (R : SurfaceCrossingResolution f g U) (w₁ w₂ : RegularSpinCurve Y),
      f 0∈U ∧ U≤W ∧ 8*R.scale<1-s ∧ 8*R.scale<s ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w₁.map) ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w₂.map) ∧
      (∀ t∈Icc (0:ℝ) 1,w₁.map (t : OrientationCircle)=
        selfCrossingComponentTimeline g R.first R.scale (1-s) (selfCrossingCurveDuration R.scale (1-s)*t)) ∧
      (∀ t∈Icc (0:ℝ) 1,w₂.map (t : OrientationCircle)=
        selfCrossingComponentTimeline f R.second R.scale s (selfCrossingCurveDuration R.scale s*t)) ∧
      w₁.tangentClass+w₂.tangentClass=u.tangentClass := by
  intro f g e tr
  let y := f 0
  let a := deriv (e ∘ f) 0
  let b := deriv (e ∘ g) 0
  let C := crossingTangentCone a b
  let N : TopologicalSpace.Opens Y := ⟨(W : Set Y)∩e.source,W.isOpen.inter e.open_source⟩
  obtain ⟨U,zu,inc,⟨homeo⟩⟩ := surface_disk_neighborhood N y ⟨cw,mem_chart_source ℂ y⟩
  let _ : ContractibleSpace U := homeo.contractibleSpace
  have incU : (U : Set Y)⊆e.source := fun z hz=>(inc hz).2
  have sf : ContDiffAt ℝ ∞ (e ∘ f) 0 := (contMDiffAt_iff_target.mp (hu 0)).2.contDiffAt
  have sg : ContDiffAt ℝ ∞ (e ∘ f) s := by
    change ContDiffAt ℝ ∞ (chartAt ℂ (f 0) ∘ f) s
    rw [show f 0=f s from cross]
    exact (contMDiffAt_iff_target.mp (hu s)).2.contDiffAt
  have shift_deriv : b=deriv (e ∘ f) s := by
    change deriv (fun t=> (e ∘ f) (t+s)) 0=_
    rw [deriv_comp_add_const,zero_add]
  have openC : IsOpen C := crossingTangentCone_open _ _
  obtain ⟨ac,bc⟩ := crossingTangentCone_directions tr
  have atS : deriv (e ∘ f) s∈C := by rw [←shift_deriv];exact bc
  have n₀ : ∀ᶠ t in 𝓝 (0:ℝ),f t∈U ∧ deriv (e ∘ f) t∈C :=
    inter_mem (f.continuous.continuousAt (U.isOpen.mem_nhds zu))
      (((sf.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply (continuousAt_const (y:=(1:ℝ)))) (openC.mem_nhds ac))
  have n₁ : ∀ᶠ t in 𝓝 s,f t∈U ∧ deriv (e ∘ f) t∈C :=
    inter_mem (f.continuous.continuousAt (U.isOpen.mem_nhds (cross ▸ zu)))
      (((sg.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply (continuousAt_const (y:=(1:ℝ)))) (openC.mem_nhds atS))
  obtain ⟨ε,ep,near₀⟩ := Metric.mem_nhds_iff.mp n₀
  obtain ⟨η,hp,near₁⟩ := Metric.mem_nhds_iff.mp n₁
  obtain ⟨R,w₁,w₂,bd,sm₁,sm₂,sw₁,sw₂,t₁,t₂⟩ := surface_actual_self_crossing_splits u hu s hs cross U.isOpen zu
    ((min ε η)/3) (div_pos (lt_min ep hp) (by norm_num)) tr
  refine ⟨U,R,w₁,w₂,zu,fun z hz=>(inc hz).1,sm₁,sm₂,sw₁,sw₂,t₁,t₂,?_⟩
  let δ := R.scale
  have pos : 0<δ := R.scale_pos
  have drε : 2*δ<ε := by linarith [min_le_left ε η]
  have drη : 2*δ<η := by linarith [min_le_right ε η]
  let S := nonzeroTangentChartRegion (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y) (U:Set Y) C
  have simple : IsSimplyConnected S := transverseTangentChart_simplyConnected _ _ incU tr
  have rf (t : ℝ) : SmoothRegularSurfaceGerm f t := ⟨hu t,u.regular t⟩
  have r₁ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) : SmoothRegularSurfaceGerm R.first t :=
    SmoothRegularSurfaceGerm.of_fixed_chart y (R.first_chart t ht) (R.first_smooth t ht)
      (fun h=>crossingTangentCone_missing_zero a b (h ▸ R.first_velocity t ht))
  have r₂ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) : SmoothRegularSurfaceGerm R.second t :=
    SmoothRegularSurfaceGerm.of_fixed_chart y (R.second_chart t ht) (R.second_smooth t ht)
      (fun h=>crossingTangentCone_missing_zero a b (h ▸ R.second_velocity t ht))
  have shift₁ (t : ℝ) : g (t+(1-s))=f t := by
    change f ((t+(1-s))+s)=f t
    rw [show (t+(1-s))+s=t+1 by ring]
    exact circleRealParameter_periodic u.map t
  obtain ⟨out₁,in₁⟩ := selfCrossingComponent_tangent_arcs u w₁ hu sw₁ δ (1-s) s pos sm₁ shift₁ (fun t=>rfl)
    R.first_left r₁ t₁ S (fun t ht=>scaled_germ_tangent_mem_region (r₁ t ht) one_ne_zero y incU (R.first_in t ht)
      (by simpa only [Complex.ofReal_one,one_mul] using R.first_velocity t ht))
  obtain ⟨out₂,in₂⟩ := selfCrossingComponent_tangent_arcs u w₂ hu sw₂ δ s 0 pos sm₂
    (fun t=>rfl : ∀ t,f (t+s)=g t) (fun t=>by rw [add_zero]) R.second_left r₂ t₂ S
    (fun t ht=>scaled_germ_tangent_mem_region (r₂ t ht) one_ne_zero y incU (R.second_in t ht)
      (by simpa only [Complex.ofReal_one,one_mul] using R.second_velocity t ht))
  let F := scaledCurveRealTangent δ pos.ne' f rf
  have old (m p : ℝ) (lemp : m≤p)
      (near : ∀ t∈Icc m p,f t∈U ∧ deriv (e ∘ f) t∈C) : range (affineCurveSegment F m p)⊆S := by
    rintro _ ⟨t,rfl⟩
    rw [affineCurveSegment_apply]
    let z := (1-t.1)*m+t.1*p
    have rn : z∈Icc m p := by
      dsimp [z];constructor <;> nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr lemp),mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr lemp)]
    obtain ⟨vp,vd⟩ := near z rn
    apply scaled_germ_tangent_mem_region (rf z) pos.ne' y incU vp
    change 0<crossingConeFunctional a b ((δ:ℂ)*deriv (e ∘ f) z)
    change 0<crossingConeFunctional a b (deriv (e ∘ f) z) at vd
    rw [←Complex.real_smul,map_smul,smul_eq_mul]
    exact mul_pos pos vd
  have old₁ := old (-2*δ) (2*δ) (by linarith) (fun t ht=>near₀ (by rw [mem_ball,Real.dist_eq,sub_zero,abs_lt];constructor <;>linarith [ht.1,ht.2]))
  have old₂ := old (s-2*δ) (2*δ+s) (by linarith) (fun t ht=>near₁ (by rw [mem_ball,Real.dist_eq,abs_lt];constructor <;>linarith [ht.1,ht.2]))
  have p₁ := one_div_pos.mpr (selfCrossingCurveDuration_pos pos sm₁)
  have p₂ := one_div_pos.mpr (selfCrossingCurveDuration_pos pos sm₂)
  have pu := scaledRealCircleTangent_periodic u.map rf δ pos.ne'
  have pp₁ := scaledRealCircleTangent_periodic w₁.map (fun t=>⟨sw₁ t,w₁.regular t⟩) _ p₁.ne'
  have pp₂ := scaledRealCircleTangent_periodic w₂.map (fun t=>⟨sw₂ t,w₂.regular t⟩) _ p₂.ne'
  have sum := affineCurveEdge_oriented_split _ _ _ pu pp₁ pp₂ (-2*δ) (2*δ) (s-2*δ) (2*δ+s) _ _
    simple (fun t=> (out₁ t).trans (by
      rw [affineCurveSegment_apply,affineCurveSegment_apply]
      apply congrArg F
      ring))
      (fun t=> (out₂ t).trans (by
        rw [affineCurveSegment_apply,affineCurveSegment_apply]
        apply congrArg F
        ring)) old₁ old₂ in₁ in₂
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1)).mp inferInstance
  rw [map_add,genuineTangentClass_scaled_edge w₁ sw₁ _ p₁,genuineTangentClass_scaled_edge w₂ sw₂ _ p₂,
    genuineTangentClass_scaled_edge u hu δ pos]
  exact sum

/-- A transverse double point of a single smooth regular curve admits a smoothing into
two closed smooth regular loops. In every genus, their base homology classes add to the
original one and their lift-defined spin values differ by the single correction 1. -/
theorem paper_spin_winding_at_actual_self_crossing
    (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)
    (u : RegularSpinCurve Y) (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) (cross : circleRealParameter u.map 0=circleRealParameter u.map s)
    (W : TopologicalSpace.Opens Y) (cw : circleRealParameter u.map 0∈W) :
    let f := circleRealParameter u.map
    let g := fun t : ℝ=>f (t+s)
    let e := chartAt ℂ (f 0)
    crossingDeterminant (deriv (e ∘ f) 0) (deriv (e ∘ g) 0)≠0 →
    ∃ (U : TopologicalSpace.Opens Y) (R : SurfaceCrossingResolution f g U) (w₁ w₂ : RegularSpinCurve Y),
      f 0∈U ∧ U≤W ∧ 8*R.scale<1-s ∧ 8*R.scale<s ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w₁.map) ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w₂.map) ∧
      (∀ t∈Icc (0:ℝ) 1,w₁.map (t : OrientationCircle)=
        selfCrossingComponentTimeline g R.first R.scale (1-s) (selfCrossingCurveDuration R.scale (1-s)*t)) ∧
      (∀ t∈Icc (0:ℝ) 1,w₂.map (t : OrientationCircle)=
        selfCrossingComponentTimeline f R.second R.scale s (selfCrossingCurveDuration R.scale s*t)) ∧
      geometricCircleHomologyClass u.map=geometricCircleHomologyClass w₁.map+geometricCircleHomologyClass w₂.map ∧
      u.spinValue E μ hμ=w₁.spinValue E μ hμ+w₂.spinValue E μ hμ+1 := by
  intro f g e tr
  obtain ⟨U,R,w₁,w₂,zu,inc,sm₁,sm₂,h₁,h₂,v₁,v₂,h⟩ := actual_self_crossing_tangent_sum u hu s hs cross W cw tr
  have base := congrArg (geometricSingularH1Map (nonzeroTangentProjection (Y:=Y))) h.symm
  refine ⟨U,R,w₁,w₂,zu,inc,sm₁,sm₂,h₁,h₂,v₁,v₂,?_,?_⟩
  · simpa only [RegularSpinCurve.tangentClass,map_add,regularCurveTangentH1_projection] using base
  · rw [u.spin_eq_character E μ hμ,w₁.spin_eq_character E μ hμ,w₂.spin_eq_character E μ hμ,←h,map_add]
    have two : (1:ZMod 2)+1=0 := by decide
    generalize surfaceTangentSpinCharacter E μ hμ w₁.tangentClass=x
    generalize surfaceTangentSpinCharacter E μ hμ w₂.tangentClass=z
    calc
      x+z+1=x+1+(z+1)+1-(1+1) := by abel
      _ = _ := by rw [two,sub_zero]

end TwoAxisHelicoid.Paper
