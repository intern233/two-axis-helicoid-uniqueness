import TwoAxisHelicoid.PaperJoinedCircleHomology
import TwoAxisHelicoid.PaperIntrinsicAffineCurveVelocity

/-! The actual tangent homology of the global smooth resolution of a transverse crossing. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2600000

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

private def joinBlend (a b : ℝ) (t : unitInterval) := (1-t.1)*a+t.1*b
private theorem joinBlend_mem {a b : ℝ} (h : a ≤ b) (t : unitInterval) : joinBlend a b t∈Icc a b := by
  unfold joinBlend
  constructor <;> nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr h),mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr h)]
private theorem joinBlend_div (a b T : ℝ) (t : unitInterval) : joinBlend (a/T) (b/T) t=joinBlend a b t/T := by
  unfold joinBlend; ring

/-- The constructed closed curve's true tangent H₁ class is the sum of those of the two
input loops whenever the genuine local chart velocities fit their single crossing cone.
The exterior paths and all three global tangent loop decompositions are derived, not assumed. -/
theorem joined_regular_circle_tangent_homology (u v w : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v.map))
    (hw : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map))
    {W : Set Y} [ContractibleSpace W]
    (R : SurfaceCrossingResolution (circleRealParameter u.map) (circleRealParameter v.map) W)
    (small : R.scale < 1/8)
    (inc : W⊆(chartAt ℂ (circleRealParameter u.map 0)).source)
    (joined : ∀ t∈Icc (0:ℝ) 1,w.map (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t)) :
    let c := chartAt ℂ (circleRealParameter u.map 0)
    let a := deriv (c ∘ circleRealParameter u.map) 0
    let b := deriv (c ∘ circleRealParameter v.map) 0
    crossingDeterminant a b≠0 →
    (∀ s∈Icc (-2*R.scale) (2*R.scale),circleRealParameter u.map s∈W ∧ deriv (c ∘ circleRealParameter u.map) s∈crossingTangentCone a b) →
    (∀ s∈Icc (-2*R.scale) (2*R.scale),circleRealParameter v.map s∈W ∧ deriv (c ∘ circleRealParameter v.map) s∈crossingTangentCone a b) →
    w.tangentClass=u.tangentClass+v.tangentClass := by
  intro c a b transverse oldU oldV
  let δ := R.scale
  let A := crossingOutsideDuration δ
  let T := crossingTotalDuration δ
  let m := -2*δ
  let p := 2*δ
  let U := circleRealParameter u.map
  let V := circleRealParameter v.map
  let Z := circleRealParameter w.map
  let y := U 0
  let C := crossingTangentCone a b
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y
  let S := nonzeroTangentChartRegion e W C
  have simple : IsSimplyConnected S := transverseTangentChart_simplyConnected e W inc transverse
  have du (s : ℝ) : SmoothRegularSurfaceGerm U s := ⟨hu s,u.regular s⟩
  have dv (s : ℝ) : SmoothRegularSurfaceGerm V s := ⟨hv s,v.regular s⟩
  have dw (s : ℝ) : SmoothRegularSurfaceGerm Z s := ⟨hw s,w.regular s⟩
  have pos : 0<δ := R.scale_pos
  have len : δ*(A+4)=1 := by unfold A crossingOutsideDuration; field_simp [pos.ne']; ring
  have ha : 4<A := by
    have ss : 8*δ<1 := by linarith
    by_contra! h
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h)]
  have tp : 0<T := by change 0<2*A+6; linarith
  have tt : T=2*A+6 := rfl
  let K := 1/T
  have kp : 0<K := one_div_pos.mpr tp
  have kt : K*T=1 := one_div_mul_cancel tp.ne'
  have kdt : K*(δ*T)=δ := by linarith only [show K*(δ*T)=δ*(K*T) by ring,show δ*(K*T)=δ by rw [kt,mul_one]]
  let UF := scaledCurveRealTangent δ pos.ne' U du
  let VF := scaledCurveRealTangent δ pos.ne' V dv
  let ZF := scaledCurveRealTangent K kp.ne' Z dw
  obtain ⟨s₁,s₂,s₃,s₄⟩ := crossingJoinedTimeline_on_pieces R small (circleRealParameter_periodic u.map) (circleRealParameter_periodic v.map)
  let F := crossingJoinedTimeline R
  have norm (i j z : ℝ) (ni : 0 ≤ i) (jt : j ≤ T) (hz : z∈Icc (i/T) (j/T)) : z∈Icc 0 1 ∧ T*z∈Icc i j := by
    have l : i ≤ z*T := (div_le_iff₀ tp).mp hz.1
    have h : z*T ≤ j := (le_div_iff₀ tp).mp hz.2
    exact ⟨⟨(div_nonneg ni tp.le).trans hz.1,hz.2.trans ((div_le_one tp).mpr jt)⟩,
      by rw [mul_comm T z]; exact ⟨l,h⟩⟩
  have outsideU : EqOn Z (U ∘ (fun z : ℝ=>δ*(T*z+2))) (Icc (0/T) (A/T)) := by
    intro z hz
    have h := norm 0 A z (by norm_num) (by rw [tt]; linarith) hz
    exact (joined z h.1).trans (s₁ _ h.2)
  have outsideV : EqOn Z (V ∘ (fun z : ℝ=>δ*(T*z-A-1))) (Icc ((A+3)/T) ((2*A+3)/T)) := by
    intro z hz
    have h := norm _ _ z (by linarith) (by rw [tt]; linarith) hz
    exact (joined z h.1).trans (s₃ _ h.2)
  have inOne : EqOn Z (R.first ∘ (fun z : ℝ=>T*z-A-1)) (Icc (A/T) ((A+3)/T)) := by
    intro z hz
    have h := norm _ _ z (by linarith) (by rw [tt]; linarith) hz
    exact (joined z h.1).trans (s₂ _ h.2)
  have inTwo : EqOn Z (R.second ∘ (fun z : ℝ=>T*z-2*A-4)) (Icc ((2*A+3)/T) (T/T)) := by
    intro z hz
    have h := norm _ T z (by linarith) le_rfl hz
    have ht : T*z∈Icc (2*A+3) (2*A+6) := ⟨h.2.1,h.2.2.trans (le_of_eq tt)⟩
    exact (joined z h.1).trans (s₄ _ ht)
  have d₁ (z : ℝ) : HasDerivAt (fun t : ℝ=>δ*(T*t+2)) (δ*T) z := by
    simpa using (((hasDerivAt_id z).const_mul T).add_const 2).const_mul δ
  have d₂ (z : ℝ) : HasDerivAt (fun t : ℝ=>δ*(T*t-A-1)) (δ*T) z := by
    simpa using ((((hasDerivAt_id z).const_mul T).sub_const A).sub_const 1).const_mul δ
  have d₃ (z : ℝ) : HasDerivAt (fun t : ℝ=>T*t-A-1) T z := by
    simpa using (((hasDerivAt_id z).const_mul T).sub_const A).sub_const 1
  have d₄ (z : ℝ) : HasDerivAt (fun t : ℝ=>T*t-2*A-4) T z := by
    simpa using (((hasDerivAt_id z).const_mul T).sub_const (2*A)).sub_const 4
  have uo (t : unitInterval) : affineCurveSegment ZF 0 (A/T) t=affineCurveSegment UF p (m+1) t := by
    let z := joinBlend (0/T) (A/T) t
    have cut : 0/T<A/T := (div_lt_div_iff_of_pos_right tp).mpr (by linarith)
    have ht : z∈Icc (0/T) (A/T) := joinBlend_mem cut.le t
    have scaled := scaled_germ_tangent_of_affine_agreement cut ht _ (δ*T) K δ kdt kp.ne' pos.ne' (d₁ z) (dw z) (du _) outsideU
    have tz : T*z=joinBlend 0 A t := by dsimp [z]; rw [joinBlend_div]; field_simp [tp.ne']
    have vr : δ*(T*z+2)=joinBlend p (m+1) t := by rw [tz]; dsimp [joinBlend,p,m]; linear_combination t.1*len
    rw [affineCurveSegment_apply,affineCurveSegment_apply]
    change ZF (joinBlend 0 (A/T) t)=UF (joinBlend p (m+1) t)
    change ZF z = UF (δ*(T*z+2)) at scaled
    rw [vr] at scaled
    simpa only [z,zero_div] using scaled
  have vo (t : unitInterval) : affineCurveSegment ZF ((A+3)/T) ((2*A+3)/T) t=affineCurveSegment VF p (m+1) t := by
    let z := joinBlend ((A+3)/T) ((2*A+3)/T) t
    have cut : (A+3)/T<(2*A+3)/T := (div_lt_div_iff_of_pos_right tp).mpr (by linarith)
    have ht : z∈Icc ((A+3)/T) ((2*A+3)/T) := joinBlend_mem cut.le t
    have scaled := scaled_germ_tangent_of_affine_agreement cut ht _ (δ*T) K δ kdt kp.ne' pos.ne' (d₂ z) (dw z) (dv _) outsideV
    have tz : T*z=joinBlend (A+3) (2*A+3) t := by dsimp [z]; rw [joinBlend_div]; field_simp [tp.ne']
    have vr : δ*(T*z-A-1)=joinBlend p (m+1) t := by rw [tz]; dsimp [joinBlend,p,m]; linear_combination t.1*len
    rw [affineCurveSegment_apply,affineCurveSegment_apply]
    change ZF z=VF (joinBlend p (m+1) t)
    change ZF z=VF (δ*(T*z-A-1)) at scaled
    rwa [vr] at scaled
  have oldMem {f : ℝ → Y} (df : ∀ t,SmoothRegularSurfaceGerm f t)
      (ov : ∀ s∈Icc m p,f s∈W ∧ deriv (c ∘ f) s∈C) :
      range (affineCurveSegment (scaledCurveRealTangent δ pos.ne' f df) m p)⊆S := by
    rintro _ ⟨t,rfl⟩; rw [affineCurveSegment_apply]
    let z := joinBlend m p t
    obtain ⟨hz,hv⟩ := ov z (joinBlend_mem (by change -2*δ ≤ 2*δ; linarith) t)
    apply scaled_germ_tangent_mem_region (df z) pos.ne' y inc hz
    change 0<crossingConeFunctional a b ((δ:ℂ)*deriv (c ∘ f) z)
    change 0<crossingConeFunctional a b (deriv (c ∘ f) z) at hv
    rw [←Complex.real_smul,map_smul,smul_eq_mul]
    exact mul_pos pos hv
  have r₁ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) : SmoothRegularSurfaceGerm R.first t :=
    SmoothRegularSurfaceGerm.of_fixed_chart y (R.first_chart t ht) (R.first_smooth t ht)
      (fun h=>crossingTangentCone_missing_zero a b (h ▸ R.first_velocity t ht))
  have r₂ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) : SmoothRegularSurfaceGerm R.second t :=
    SmoothRegularSurfaceGerm.of_fixed_chart y (R.second_chart t ht) (R.second_smooth t ht)
      (fun h=>crossingTangentCone_missing_zero a b (h ▸ R.second_velocity t ht))
  have oneIn : range (affineCurveSegment ZF (A/T) ((A+3)/T))⊆S := by
    rintro _ ⟨t,rfl⟩; rw [affineCurveSegment_apply]
    let z := joinBlend (A/T) ((A+3)/T) t
    have cut : A/T<(A+3)/T := (div_lt_div_iff_of_pos_right tp).mpr (by linarith)
    have ht : z∈Icc (A/T) ((A+3)/T) := joinBlend_mem cut.le t
    have h := (norm _ _ z (by linarith) (by rw [tt]; linarith) ht).2
    have mZ : T*z-A-1∈Icc (-1:ℝ) 2 := ⟨by linarith [h.1],by linarith [h.2]⟩
    have scaled := scaled_germ_tangent_of_affine_agreement cut ht _ T K 1 kt kp.ne' one_ne_zero (d₃ z) (dw z) (r₁ _ mZ) inOne
    change ZF z∈S
    change ZF z=_ at scaled
    rw [scaled]
    exact scaled_germ_tangent_mem_region (r₁ _ mZ) one_ne_zero y inc (R.first_in _ mZ) (by simpa using R.first_velocity _ mZ)
  have twoIn : range (affineCurveSegment ZF ((2*A+3)/T) 1)⊆S := by
    rintro _ ⟨t,rfl⟩; rw [affineCurveSegment_apply]
    let z := joinBlend ((2*A+3)/T) (T/T) t
    have cut : (2*A+3)/T<T/T := (div_lt_div_iff_of_pos_right tp).mpr (by rw [tt]; linarith)
    have ht : z∈Icc ((2*A+3)/T) (T/T) := joinBlend_mem cut.le t
    have h := (norm _ _ z (by linarith) le_rfl ht).2
    have mZ : T*z-2*A-4∈Icc (-1:ℝ) 2 := ⟨by linarith [h.1],by linarith [h.2,tt]⟩
    have scaled := scaled_germ_tangent_of_affine_agreement cut ht _ T K 1 kt kp.ne' one_ne_zero (d₄ z) (dw z) (r₂ _ mZ) inTwo
    change ZF (joinBlend ((2*A+3)/T) 1 t)∈S
    rw [←div_self tp.ne']
    change ZF z∈S
    change ZF z=_ at scaled
    rw [scaled]
    exact scaled_germ_tangent_mem_region (r₂ _ mZ) one_ne_zero y inc (R.second_in _ mZ) (by simpa using R.second_velocity _ mZ)
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1)).mp inferInstance
  rw [map_add,genuineTangentClass_scaled_edge w hw K kp,genuineTangentClass_scaled_edge u hu δ pos,genuineTangentClass_scaled_edge v hv δ pos]
  exact affineCurveEdge_oriented_join UF VF ZF (scaledRealCircleTangent_periodic u.map du δ pos.ne')
    (scaledRealCircleTangent_periodic v.map dv δ pos.ne') (scaledRealCircleTangent_periodic w.map dw K kp.ne')
    m p (A/T) ((A+3)/T) ((2*A+3)/T) simple uo vo (oldMem du oldU) (oldMem dv oldV) oneIn twoIn

end TwoAxisHelicoid.Paper
