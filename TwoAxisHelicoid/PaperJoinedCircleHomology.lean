import TwoAxisHelicoid.PaperPeriodicCurveHomologyCuts
import TwoAxisHelicoid.PaperEmbeddedDiskSpinRepresentative

/-! The global smooth join of an actual transverse crossing represents the sum of both classes. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem crossingJoinedTimeline_on_pieces {u v : ℝ → Y} {W : Set Y} (R : SurfaceCrossingResolution u v W)
    (small : R.scale<1/8) (pu : Function.Periodic u 1) (pv : Function.Periodic v 1) :
    let A := crossingOutsideDuration R.scale
    let f := crossingJoinedTimeline R
    (∀ s∈Icc 0 A,f s=u (R.scale*(s+2))) ∧
    (∀ s∈Icc A (A+3),f s=R.first (s-A-1)) ∧
    (∀ s∈Icc (A+3) (2*A+3),f s=v (R.scale*(s-A-1))) ∧
    ∀ s∈Icc (2*A+3) (2*A+6),f s=R.second (s-2*A-4) := by
  intro A f
  let δ := R.scale
  have pos : 0<δ := R.scale_pos
  have len : δ*(A+4)=1 := by unfold A crossingOutsideDuration; change δ*(1/δ-4+4)=1; field_simp [pos.ne']; ring
  have ha : 4<A := by
    have ss : 8*δ<1 := by linarith
    by_contra! h
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h)]
  have hdef (s : ℝ) : f s = (if s ≤ A then u (δ*(s+2)) else if s ≤ A+3 then R.first (s-A-1)
    else if s ≤ 2*A+3 then v (δ*(s-A-1)) else if s ≤ 2*A+6 then R.second (s-2*A-4) else u (δ*(s-2*A-4))) := rfl
  have armU : u (δ*(A+2))=u (-2*δ) := by
    rw [show δ*(A+2)=-2*δ+1 by nlinarith only [len],pu]
  have armV : v (δ*(A+2))=v (-2*δ) := by
    rw [show δ*(A+2)=-2*δ+1 by nlinarith only [len],pv]
  refine ⟨fun s h=>?_,fun s h=>?_,fun s h=>?_,fun s h=>?_⟩
  · rw [hdef,ite_eq_left h.2]
  · rw [hdef]
    by_cases hx : s ≤ A
    · have eq : s=A := le_antisymm hx h.1; subst s
      rw [ite_eq_left (le_refl _),sub_self,zero_sub,R.first_left _ (by norm_num)]
      change u (δ*(A+2))=u (δ*(-1-1))
      rw [armU]; congr 1; ring
    · rw [ite_eq_right hx,ite_eq_left h.2]
  · rw [hdef,ite_eq_right (by linarith [h.1])]
    by_cases hx : s ≤ A+3
    · have eq : s=A+3 := le_antisymm hx h.1; subst s
      rw [ite_eq_left (le_refl _),show A+3-A-1=2 by ring,R.first_right _ (by norm_num)]
    · rw [ite_eq_right hx,ite_eq_left h.2]
  · rw [hdef,ite_eq_right (by linarith [h.1]),ite_eq_right (by linarith [h.1])]
    by_cases hx : s ≤ 2*A+3
    · have eq : s=2*A+3 := le_antisymm hx h.1; subst s
      rw [ite_eq_left (le_refl _),show 2*A+3-2*A-4=-1 by ring,R.second_left _ (by norm_num)]
      change v (δ*(2*A+3-A-1))=v (δ*(-1-1))
      rw [show 2*A+3-A-1=A+2 by ring,armV]; congr 1; ring
    · rw [ite_eq_right hx,ite_eq_left h.2]

private theorem blending_mem {a b : ℝ} (h : a≤b) (t : unitInterval) :
    (1-t.1)*a+t.1*b∈Icc a b := by
  constructor <;> nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr h),mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr h)]

/-- For the produced smooth regular join, the class of the actual circle is the sum of the
two input classes. The only geometric locality required is containment of the removed
subarcs and the rounding in a simply connected open set. -/
theorem geometric_homology_of_joined_surface_circle (u v w : C(OrientationCircle,Y))
    {W : Set Y} (R : SurfaceCrossingResolution (circleRealParameter u) (circleRealParameter v) W)
    (small : R.scale < 1/8) (simple : IsSimplyConnected W)
    (oldU : ∀ s∈Icc (-2*R.scale) (2*R.scale),circleRealParameter u s∈W)
    (oldV : ∀ s∈Icc (-2*R.scale) (2*R.scale),circleRealParameter v s∈W)
    (joined : ∀ t∈Icc (0:ℝ) 1,w (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t)) :
    geometricCircleHomologyClass w=geometricCircleHomologyClass u+geometricCircleHomologyClass v := by
  let δ := R.scale
  let A := crossingOutsideDuration δ
  let T := crossingTotalDuration δ
  let m := -2*δ
  let p := 2*δ
  have pos : 0<δ := R.scale_pos
  have len : δ*(A+4)=1 := by unfold A crossingOutsideDuration; field_simp [pos.ne']; ring
  have a : 4<A := by
    have ss : 8*δ<1 := by linarith
    by_contra! h
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h)]
  have tp : 0<T := by change 0<2*A+6; linarith
  have tt : T=2*A+6 := rfl
  obtain ⟨s₁,s₂,s₃,s₄⟩ := crossingJoinedTimeline_on_pieces R small (circleRealParameter_periodic u) (circleRealParameter_periodic v)
  let F := crossingJoinedTimeline R
  have wseg (x y : ℝ) (nx : 0≤x) (xy : x≤y) (yt : y≤T) (t : unitInterval) :
      affineCurveSegment (circleRealParameter w) (x/T) (y/T) t=F ((1-t.1)*x+t.1*y) := by
    rw [affineCurveSegment_apply]
    let z := (1-t.1)*(x/T)+t.1*(y/T)
    have hz : T*z=(1-t.1)*x+t.1*y := by dsimp [z]; field_simp [tp.ne']
    have h := blending_mem xy t
    have z0 : 0≤z := nonneg_of_mul_nonneg_right (hz.symm ▸ nx.trans h.1) tp
    have z1 : z≤1 := (le_of_mul_le_mul_left (by rw [hz,mul_one]; exact h.2.trans yt) tp)
    exact (joined z ⟨z0,z1⟩).trans (congrArg F hz)
  have uo (t : unitInterval) : affineCurveSegment (circleRealParameter w) 0 (A/T) t =
      affineCurveSegment (circleRealParameter u) p (m+1) t := by
    rw [show (0:ℝ)=0/T by simp,wseg 0 A (by norm_num) (by linarith) (by rw [tt]; linarith)]
    unfold F
    rw [s₁ _ (blending_mem (by linarith : 0≤A) t),affineCurveSegment_apply]
    congr 1
    change δ*((1-t.1)*0+t.1*A+2)=(1-t.1)*(2*δ)+t.1*(-2*δ+1)
    linear_combination t.1*len
  have vo (t : unitInterval) : affineCurveSegment (circleRealParameter w) ((A+3)/T) ((2*A+3)/T) t =
      affineCurveSegment (circleRealParameter v) p (m+1) t := by
    rw [wseg _ _ (by linarith) (by linarith) (by rw [tt]; linarith)]
    unfold F
    rw [s₃ _ (blending_mem (by linarith : A+3≤2*A+3) t),affineCurveSegment_apply]
    congr 1
    change δ*((1-t.1)*(A+3)+t.1*(2*A+3)-A-1)=(1-t.1)*(2*δ)+t.1*(-2*δ+1)
    linear_combination t.1*len
  have inside₁ : range (affineCurveSegment (circleRealParameter w) (A/T) ((A+3)/T))⊆W := by
    rintro _ ⟨t,rfl⟩
    rw [wseg _ _ (by linarith) (by linarith) (by rw [tt]; linarith)]
    have h := blending_mem (by linarith : A≤A+3) t
    unfold F
    rw [s₂ _ h]
    exact R.first_in _ ⟨by linarith [h.1],by linarith [h.2]⟩
  have inside₂ : range (affineCurveSegment (circleRealParameter w) ((2*A+3)/T) 1)⊆W := by
    rintro _ ⟨t,rfl⟩
    rw [show (1:ℝ)=T/T from (div_self tp.ne').symm,wseg (2*A+3) T (by linarith) (by rw [tt]; linarith) le_rfl]
    have h := blending_mem (by rw [tt]; linarith : 2*A+3≤T) t
    have h' : (1-t.1)*(2*A+3)+t.1*T∈Icc (2*A+3) (2*A+6) := tt ▸ h
    unfold F
    rw [s₄ _ h']
    exact R.second_in _ ⟨by linarith [h'.1],by linarith [h'.2]⟩
  have uin : range (affineCurveSegment (circleRealParameter u) m p)⊆W := by
    rintro _ ⟨t,rfl⟩; rw [affineCurveSegment_apply]; exact oldU _ (blending_mem (by change -2*δ≤2*δ; linarith) t)
  have vin : range (affineCurveSegment (circleRealParameter v) m p)⊆W := by
    rintro _ ⟨t,rfl⟩; rw [affineCurveSegment_apply]; exact oldV _ (blending_mem (by change -2*δ≤2*δ; linarith) t)
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex Y).homologyι 1)).mp inferInstance
  rw [map_add,geometricCircleHomologyClass_edge,geometricCircleHomologyClass_edge,geometricCircleHomologyClass_edge]
  exact affineCurveEdge_oriented_join _ _ _ (circleRealParameter_periodic u) (circleRealParameter_periodic v)
    (circleRealParameter_periodic w) m p (A/T) ((A+3)/T) ((2*A+3)/T) simple uo vo uin vin inside₁ inside₂

/-- Any pair of actual smooth regular closed curves with a specified transverse intersection
on any Riemann surface has a single smooth regular oriented resolution representing their sum
in the actual mod-two singular H₁. The local change can be confined to any prescribed
neighborhood of the crossing. -/
theorem smooth_transverse_curves_have_single_homology_sum
    (u v : C(OrientationCircle,Y))
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ=>u (t : OrientationCircle)))
    (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ=>v (t : OrientationCircle)))
    (ru : ∀ t : ℝ,surfaceCurveVelocity u t≠0) (rv : ∀ t : ℝ,surfaceCurveVelocity v t≠0)
    (cross : u (0:OrientationCircle)=v 0) (W : TopologicalSpace.Opens Y) (cw : u 0∈W)
    (transverse : crossingDeterminant (deriv (fun t : ℝ=>chartAt ℂ (u 0) (u (t : OrientationCircle))) 0)
      (deriv (fun t : ℝ=>chartAt ℂ (u 0) (v (t : OrientationCircle))) 0)≠0) :
    ∃ (U : TopologicalSpace.Opens Y) (R : SurfaceCrossingResolution (circleRealParameter u) (circleRealParameter v) U)
      (w : RegularSpinCurve Y),u 0∈U ∧ U≤W ∧ R.scale<1/8 ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ=>w.map (t : OrientationCircle)) ∧
      (∀ t∈Icc (0:ℝ) 1,w.map (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t)) ∧
      geometricCircleHomologyClass w.map=geometricCircleHomologyClass u+geometricCircleHomologyClass v := by
  obtain ⟨U,zu,inc,⟨e⟩⟩ := surface_disk_neighborhood W (u 0) cw
  let _ : ContractibleSpace U := e.contractibleSpace
  have simple : IsSimplyConnected (U : Set Y) := inferInstanceAs (SimplyConnectedSpace U)
  have um : (circleRealParameter u 0)∈U := by simpa [circleRealParameter] using zu
  have vm : (circleRealParameter v 0)∈U := by simpa [circleRealParameter,←cross] using zu
  have au : (circleRealParameter u ⁻¹' (U : Set Y)) ∈ 𝓝 (0:ℝ) := (circleRealParameter u).continuous.continuousAt (U.isOpen.mem_nhds um)
  have av : (circleRealParameter v ⁻¹' (U : Set Y)) ∈ 𝓝 (0:ℝ) := (circleRealParameter v).continuous.continuousAt (U.isOpen.mem_nhds vm)
  have nbh := inter_mem au av
  obtain ⟨ε,ep,near⟩ := Metric.mem_nhds_iff.mp nbh
  have he : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u) := hu
  have hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter v) := hv
  obtain ⟨R,hs⟩ := surface_transverse_curves_have_local_resolution he hf (by simpa [circleRealParameter] using cross) U.isOpen um
    (by simpa [circleRealParameter,Function.comp_def] using transverse) (min (1/8) (ε/3)) (lt_min (by norm_num) (by positivity))
  have small := hs.trans_le (min_le_left _ _)
  have se := hs.trans_le (min_le_right _ _)
  have inboth (s : ℝ) (h : s∈Icc (-2*R.scale) (2*R.scale)) : circleRealParameter u s∈U ∧ circleRealParameter v s∈U := by
    apply near
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith [h.1,h.2]
  obtain ⟨w,hw,eq,_⟩ := surface_crossing_resolution_closes_to_regular_circle R small
    (circleRealParameter_periodic u) (circleRealParameter_periodic v) (fun t=>⟨hu t,ru t⟩) (fun t=>⟨hv t,rv t⟩)
  exact ⟨U,R,w,zu,inc,small,hw,eq,geometric_homology_of_joined_surface_circle u v w.map R small simple
    (fun t h=>(inboth t h).1) (fun t h=>(inboth t h).2) eq⟩

end TwoAxisHelicoid.Paper
