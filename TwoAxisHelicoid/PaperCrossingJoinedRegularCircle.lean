import TwoAxisHelicoid.PaperRegularSurfaceCurveCollar

/-! Construction of the global smooth regular circle which joins two actual closed curves at a crossing. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def crossingOutsideDuration (δ : ℝ) := 1/δ-4
def crossingTotalDuration (δ : ℝ) := 2*crossingOutsideDuration δ+6

/-- In positive time order: exterior of the first circle, first resolved branch, exterior
of the second circle, second resolved branch. The last formula extends the seam germ. -/
def crossingJoinedTimeline {u v : ℝ → Y} {W : Set Y} (R : SurfaceCrossingResolution u v W) (s : ℝ) : Y :=
  let A := crossingOutsideDuration R.scale
  if s ≤ A then u (R.scale*(s+2))
  else if s ≤ A+3 then R.first (s-A-1)
  else if s ≤ 2*A+3 then v (R.scale*(s-A-1))
  else if s ≤ 2*A+6 then R.second (s-2*A-4)
  else u (R.scale*(s-2*A-4))

/-- The four outside and smoothing pieces form an actual C∞ regular closed surface curve.
A crossing resolution is accepted here so it can later be chosen together with tangent
paths, embeddings, or a prescribed tight scale. -/
theorem surface_crossing_resolution_closes_to_regular_circle {u v : ℝ → Y} {W : Set Y}
    (R : SurfaceCrossingResolution u v W) (small : R.scale<1/8)
    (pu : Function.Periodic u 1) (pv : Function.Periodic v 1)
    (ru : ∀ t,SmoothRegularSurfaceGerm u t) (rv : ∀ t,SmoothRegularSurfaceGerm v t) :
    ∃ w : RegularSpinCurve Y,ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ=>w.map (t : OrientationCircle)) ∧
      (∀ t∈Icc (0:ℝ) 1,w.map (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t)) ∧
      ∀ t∈Ico (0:ℝ) 1,(fun s : ℝ=>w.map (s : OrientationCircle)) =ᶠ[𝓝 t]
        (fun s=>crossingJoinedTimeline R (crossingTotalDuration R.scale*s)) := by
  let δ := R.scale
  let A := crossingOutsideDuration δ
  let T := crossingTotalDuration δ
  let w := crossingJoinedTimeline R
  have pos : 0<δ := R.scale_pos
  have len : δ*(A+4)=1 := by unfold A crossingOutsideDuration; field_simp [pos.ne']; ring
  have a : 4<A := by
    have h : 8*δ < 1 := by linarith
    by_contra! hh
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr hh)]
  have Tpos : 0<T := by change 0<2*A+6; linarith
  have wdef (s : ℝ) : w s = (if s ≤ A then u (δ*(s+2)) else if s ≤ A+3 then R.first (s-A-1)
    else if s ≤ 2*A+3 then v (δ*(s-A-1)) else if s ≤ 2*A+6 then R.second (s-2*A-4) else u (δ*(s-2*A-4))) := rfl
  have h₁ (s : ℝ) (hs : s<A+1) : w s=u (δ*(s+2)) := by
    rw [wdef]
    by_cases h : s ≤ A
    · rw [ite_eq_left h]
    rw [ite_eq_right h,ite_eq_left (by linarith : s ≤ A+3)]
    rw [R.first_left _ ⟨by linarith,by linarith⟩]
    change u (δ*((s-A-1)-1))=u (δ*(s+2))
    rw [show δ*(s+2)=δ*((s-A-1)-1)+1 by linarith only [show δ*(s+2)-(δ*((s-A-1)-1))=δ*(A+4) by ring,len],pu]
  have h₂ (s : ℝ) (hs : s∈Ioo A (A+3)) : w s=R.first (s-A-1) := by
    rw [wdef,ite_eq_right (not_le.mpr hs.1),ite_eq_left hs.2.le]
  have h₃ (s : ℝ) (hs : s∈Ioo (A+2) (2*A+4)) : w s=v (δ*(s-A-1)) := by
    rw [wdef,ite_eq_right (by linarith [hs.1])]
    by_cases h : s ≤ A+3
    · rw [ite_eq_left h]
      exact R.first_right _ ⟨by linarith [hs.1],by linarith⟩
    rw [ite_eq_right h]
    by_cases j : s ≤ 2*A+3
    · rw [ite_eq_left j]
    rw [ite_eq_right j,ite_eq_left (by linarith [hs.2] : s ≤ 2*A+6)]
    · rw [R.second_left _ ⟨by linarith,by linarith [hs.2]⟩]
      change v (δ*((s-2*A-4)-1))=v (δ*(s-A-1))
      rw [show δ*(s-A-1)=δ*((s-2*A-4)-1)+1 by linarith only [show δ*(s-A-1)-(δ*((s-2*A-4)-1))=δ*(A+4) by ring,len],pv]
  have h₄ (s : ℝ) (hs : s∈Ioo (2*A+3) (2*A+6)) : w s=R.second (s-2*A-4) := by
    rw [wdef,ite_eq_right (by linarith [hs.1]),ite_eq_right (by linarith [hs.1]),ite_eq_right (not_le.mpr hs.1),ite_eq_left hs.2.le]
  have h₅ (s : ℝ) (hs : 2*A+5<s) : w s=u (δ*(s-2*A-4)) := by
    rw [wdef,ite_eq_right (by linarith),ite_eq_right (by linarith),ite_eq_right (by linarith)]
    split_ifs with h
    · exact R.second_right _ ⟨by linarith,by linarith⟩
    · rfl
  have r₁ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) : SmoothRegularSurfaceGerm R.first t := by
    apply SmoothRegularSurfaceGerm.of_fixed_chart (u 0) (R.first_chart t ht) (R.first_smooth t ht)
    intro h; exact crossingTangentCone_missing_zero _ _ (h ▸ R.first_velocity t ht)
  have r₂ (t : ℝ) (ht : t∈Icc (-1:ℝ) 2) : SmoothRegularSurfaceGerm R.second t := by
    apply SmoothRegularSurfaceGerm.of_fixed_chart (u 0) (R.second_chart t ht) (R.second_smooth t ht)
    intro h; exact crossingTangentCone_missing_zero _ _ (h ▸ R.second_velocity t ht)
  have rr (s : ℝ) : SmoothRegularSurfaceGerm w s := by
    by_cases c₁ : s<A+1
    · have d := ((hasDerivAt_id s).add_const 2).const_mul δ
      simp only [id_eq] at d
      have g := SmoothRegularSurfaceGerm.reparam (g:=fun t : ℝ=>δ*(t+2)) (ru (δ*(s+2)))
        (by fun_prop) (by rw [d.deriv,mul_one]; exact pos.ne')
      exact g.congr ((gt_mem_nhds c₁).mono h₁)
    by_cases c₂ : s<A+3
    · have hs : s∈Ioo A (A+3) := ⟨by linarith,c₂⟩
      have d := ((hasDerivAt_id s).sub_const A).sub_const 1
      simp only [id_eq] at d
      have g := SmoothRegularSurfaceGerm.reparam (g:=fun t : ℝ=>t-A-1)
        (r₁ _ ⟨by linarith,by linarith⟩) (by fun_prop) (by rw [d.deriv]; norm_num)
      exact g.congr (by filter_upwards [isOpen_Ioo.mem_nhds hs] with z hz; exact h₂ z hz)
    by_cases c₃ : s<2*A+4
    · have hs : s∈Ioo (A+2) (2*A+4) := ⟨by linarith,c₃⟩
      have d := (((hasDerivAt_id s).sub_const A).sub_const 1).const_mul δ
      simp only [id_eq] at d
      have g := SmoothRegularSurfaceGerm.reparam (g:=fun t : ℝ=>δ*(t-A-1)) (rv (δ*(s-A-1)))
        (by fun_prop) (by rw [d.deriv,mul_one]; exact pos.ne')
      exact g.congr (by filter_upwards [isOpen_Ioo.mem_nhds hs] with z hz; exact h₃ z hz)
    by_cases c₄ : s<2*A+6
    · have hs : s∈Ioo (2*A+3) (2*A+6) := ⟨by linarith,c₄⟩
      have d := ((hasDerivAt_id s).sub_const (2*A)).sub_const 4
      simp only [id_eq] at d
      have g := SmoothRegularSurfaceGerm.reparam (g:=fun t : ℝ=>t-2*A-4)
        (r₂ _ ⟨by linarith,by linarith⟩) (by fun_prop) (by rw [d.deriv]; norm_num)
      exact g.congr (by filter_upwards [isOpen_Ioo.mem_nhds hs] with z hz; exact h₄ z hz)
    · have hs : 2*A+5<s := by linarith
      have d := (((hasDerivAt_id s).sub_const (2*A)).sub_const 4).const_mul δ
      simp only [id_eq] at d
      have g := SmoothRegularSurfaceGerm.reparam (g:=fun t : ℝ=>δ*(t-2*A-4)) (ru (δ*(s-2*A-4)))
        (by fun_prop) (by rw [d.deriv,mul_one]; exact pos.ne')
      exact g.congr ((lt_mem_nhds hs).mono h₅)
  let G := fun s : ℝ => w (T*s)
  have rG (s : ℝ) : SmoothRegularSurfaceGerm G s := by
    have d := (hasDerivAt_id s).const_mul T
    simp only [id_eq] at d
    exact SmoothRegularSurfaceGerm.reparam (g:=fun t : ℝ=>T*t) (rr (T*s))
      (by fun_prop) (by rw [d.deriv,mul_one]; exact Tpos.ne')
  have seam : (fun s : ℝ=>G (s+1)) =ᶠ[𝓝 0] G := by
    have ev₁ : ∀ᶠ s : ℝ in 𝓝 0,T*s<A+1 :=
      (show ContinuousAt (fun s : ℝ=>T*s) 0 by fun_prop) (gt_mem_nhds (show T*0<A+1 by linarith))
    have ev₂ : ∀ᶠ s : ℝ in 𝓝 0,2*A+5<T*(s+1) :=
      (show ContinuousAt (fun s : ℝ=>T*(s+1)) 0 by fun_prop) (lt_mem_nhds (show 2*A+5<T*(0+1) by change 2*A+5<(2*A+6)*(0+1); linarith))
    filter_upwards [ev₁,ev₂] with s p q
    change w (T*(s+1))=w (T*s)
    rw [h₅ _ q,h₁ _ p]
    congr 1; change δ*((2*A+6)*(s+1)-2*A-4)=δ*((2*A+6)*s+2); ring
  exact regular_surface_curve_of_closed_collar G (fun s _=>rG s) seam

/-- From two actual smooth regular loops on any Riemann surface and one transverse
crossing, construct their globally smooth regular oriented join in any prescribed
neighborhood. Other intersections between the input loops are permitted. -/
theorem smooth_transverse_closed_curves_have_regular_resolution
    (u v : C(OrientationCircle,Y))
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ=>u (t : OrientationCircle)))
    (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ=>v (t : OrientationCircle)))
    (ru : ∀ t : ℝ,surfaceCurveVelocity u t≠0) (rv : ∀ t : ℝ,surfaceCurveVelocity v t≠0)
    (cross : u (0:OrientationCircle)=v 0) {W : Set Y} (ow : IsOpen W) (cw : u 0∈W)
    (transverse : crossingDeterminant (deriv (fun t : ℝ=>chartAt ℂ (u 0) (u (t : OrientationCircle))) 0)
      (deriv (fun t : ℝ=>chartAt ℂ (u 0) (v (t : OrientationCircle))) 0)≠0) :
    ∃ (R : SurfaceCrossingResolution (fun t : ℝ=>u (t : OrientationCircle)) (fun t : ℝ=>v (t : OrientationCircle)) W)
       (w : RegularSpinCurve Y),R.scale<1/8 ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ=>w.map (t : OrientationCircle)) ∧
      ∀ t∈Icc (0:ℝ) 1,w.map (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t) := by
  obtain ⟨R,small⟩ := surface_transverse_curves_have_local_resolution hu hv (by simpa using cross) ow
    (by simpa using cw) (by simpa [Function.comp_def] using transverse) (1/8) (by norm_num)
  obtain ⟨w,hw,eq,_⟩ := surface_crossing_resolution_closes_to_regular_circle R small (fun t=>by simp) (fun t=>by simp)
    (fun t=>⟨hu t,ru t⟩) (fun t=>⟨hv t,rv t⟩)
  exact ⟨R,w,small,hw,eq⟩

end TwoAxisHelicoid.Paper
