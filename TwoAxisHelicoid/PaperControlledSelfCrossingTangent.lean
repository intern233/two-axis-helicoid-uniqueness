import TwoAxisHelicoid.PaperActualSelfCrossingSpinCorrection

/-! The actual tangent-sum proof uniformly for any sufficiently small chosen resolution.
This variant of the self-crossing proof allows the resolution to satisfy extra geometric
localization properties simultaneously. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2100000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem every_small_self_crossing_resolution_has_tangent_sum (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) (cross : circleRealParameter u.map 0=circleRealParameter u.map s)
    (W : TopologicalSpace.Opens Y) (cw : circleRealParameter u.map 0∈W) :
    let f := circleRealParameter u.map
    let g := fun t : ℝ=>f (t+s)
    let e := chartAt ℂ (f 0)
    crossingDeterminant (deriv (e ∘ f) 0) (deriv (e ∘ g) 0)≠0 →
    ∃ (U : TopologicalSpace.Opens Y) (bound : ℝ), f 0∈U ∧ U≤W ∧ 0<bound ∧
      ∀ R : SurfaceCrossingResolution f g U, R.scale < bound →
      ∃ w₁ w₂ : RegularSpinCurve Y, 8*R.scale<1-s ∧ 8*R.scale<s ∧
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
  let bound := min ((min ε η)/3) (min (1-s) s/8)
  have bp : 0<bound := lt_min (div_pos (lt_min ep hp) (by norm_num))
    (div_pos (lt_min (by linarith [hs.2]) hs.1) (by norm_num))
  refine ⟨U,bound,zu,fun z hz=>(inc hz).1,bp,?_⟩
  intro R cut
  have bd := cut.trans_le (min_le_left _ _)
  have ss := cut.trans_le (min_le_right _ _)
  have sm₁ : 8*R.scale<1-s := by linarith [min_le_left (1-s) s]
  have sm₂ : 8*R.scale<s := by linarith [min_le_right (1-s) s]
  have rf (t : ℝ) : SmoothRegularSurfaceGerm f t := ⟨hu t,u.regular t⟩
  have rg (t : ℝ) : SmoothRegularSurfaceGerm g t := by
    have d := (hasDerivAt_id t).add_const s
    simp only [id_eq] at d
    exact SmoothRegularSurfaceGerm.reparam (g:=fun t : ℝ=>t+s) (rf _) (by fun_prop)
      (by rw [d.deriv];norm_num)
  have r₁ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) : SmoothRegularSurfaceGerm R.first t :=
    SmoothRegularSurfaceGerm.of_fixed_chart (f 0) (R.first_chart t ht) (R.first_smooth t ht)
      (fun h=>crossingTangentCone_missing_zero _ _ (h ▸ R.first_velocity t ht))
  have r₂ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) : SmoothRegularSurfaceGerm R.second t :=
    SmoothRegularSurfaceGerm.of_fixed_chart (f 0) (R.second_chart t ht) (R.second_smooth t ht)
      (fun h=>crossingTangentCone_missing_zero _ _ (h ▸ R.second_velocity t ht))
  have shift₁ (t : ℝ) : g (t+(1-s))=f t := by
    change f ((t+(1-s))+s)=f t
    rw [show (t+(1-s))+s=t+1 by ring]
    exact circleRealParameter_periodic u.map t
  obtain ⟨w₁,sw₁,t₁⟩ := selfCrossingComponent_closes _ _ R.scale_pos sm₁ shift₁ rg r₁ R.first_left R.first_right
  obtain ⟨w₂,sw₂,t₂⟩ := selfCrossingComponent_closes _ _ R.scale_pos sm₂ (fun t=>rfl : ∀ t,f (t+s)=g t) rf r₂ R.second_left R.second_right
  refine ⟨w₁,w₂,sm₁,sm₂,sw₁,sw₂,t₁,t₂,?_⟩
  let δ := R.scale
  have pos : 0<δ := R.scale_pos
  have drε : 2*δ<ε := by linarith [min_le_left ε η]
  have drη : 2*δ<η := by linarith [min_le_right ε η]
  let S := nonzeroTangentChartRegion (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y) (U:Set Y) C
  have simple : IsSimplyConnected S := transverseTangentChart_simplyConnected _ _ incU tr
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

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_small_self_crossing_resolution_has_tangent_sum
