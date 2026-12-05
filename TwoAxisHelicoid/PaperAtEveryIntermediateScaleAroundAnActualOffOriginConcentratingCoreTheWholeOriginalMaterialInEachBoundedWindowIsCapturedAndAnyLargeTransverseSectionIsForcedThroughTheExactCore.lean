import TwoAxisHelicoid.PaperAHighCurvatureOriginalCoreIsTheExactCentralMarkOfEveryTransverseProjectedSectionMeetingItsSmallerBallAndCoveringItsUniversalCaptureWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- At every intermediate zoom about an off-origin concentrating material core,
all material in a fixed ball is captured inside a universal multiple of it.
Every transverse projected section over the larger disk meeting the smaller ball
on its normal fiber must have the exact high-curvature core as its central mark. -/
theorem all_material_is_captured_at_every_intermediate_zoom_about_a_nonzero_concentrating_original_core_and_each_sufficiently_wide_transverse_section_is_forced_through_the_core:
    ∃P>0,∀(s:PaperSurface){l:Filter ℕ}{a r:ℕ→ℝ},(∀i,0<a i)→(∀i,0<r i)→
    Tendsto a l (𝓝 0)→Tendsto r l (𝓝 0)→∀(q:ℕ→s.carrier){z:E3},z≠0→
    let X:=fun i (w:s.carrier)=>a i • coordinateToEuclidean (s.position w)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    Tendsto (fun i=>X i (q i)) l (𝓝 z)→Tendsto (fun i=>r i*κ i (q i)) l atTop →
    let Z:=fun i (w:s.carrier)=>(r i)⁻¹ • (X i w-X i (q i))
    ∀T>0,∀ᶠ i in l,
      (∀w:s.carrier,‖Z i w‖<T→w∈connectedComponentIn ((Z i) ⁻¹' ball 0 (P*T)) (q i)) ∧
      ∀(π:E3→L[ℝ]ℂ),(∀x,‖π x‖≤‖x‖)→∀{B:ℝ}(bp:0<B),P*T≤B →
        ∀F:C(closedBall (0:ℂ) B,s.carrier),(∀w,π (Z i (F w))=w.val) →
        (∀w,∃V∈𝓝 (F w),InjOn (π ∘ Z i) V) →
        ‖Z i (F ⟨0,mem_closedBall_self bp.le⟩)‖<T→F ⟨0,mem_closedBall_self bp.le⟩=q i:=by
  obtain ⟨P,pp,produce⟩:=a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball
  refine ⟨P,pp,?_⟩
  intro s l a r ap rp sh shrink q z nz X κ here high Z T tp
  let _:LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ _
  obtain ⟨D,_,raw⟩:=produce s
  have far:Tendsto (fun i=>a i*D+P*(T*r i)) l (𝓝 0):=by simpa only [zero_mul,mul_zero,add_zero] using (sh.mul_const D).add ((shrink.const_mul T).const_mul P)
  have len(i:ℕ)(v:s.carrier):‖Z i v‖=dist (X i v) (X i (q i))/r i:=by rw [show Z i v=(r i)⁻¹ • (X i v-X i (q i)) from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (rp i).le),←dist_eq_norm,div_eq_inv_mul]
  filter_upwards [far.eventually_lt here.norm (norm_pos_iff.mpr nz),high.eventually_ge_atTop (1/T)] with i room big
  have mul:1≤(T*r i)*κ i (q i):=by have h:=(div_le_iff₀ tp).mp big;linarith only [h,mul_assoc T (r i) (κ i (q i)),mul_comm T (r i*κ i (q i))]
  let U:=(Z i) ⁻¹' ball 0 (P*T)
  have eq:U=(X i) ⁻¹' ball (X i (q i)) (P*(T*r i)):=by
    ext v;change dist _ 0<_ ↔ dist _ _<_
    rw [dist_zero_right,len,div_lt_iff₀ (rp i),mul_assoc]
  have cap(w:s.carrier)(hw:‖Z i w‖<T):w∈connectedComponentIn U (q i):=by
    rw [eq]
    apply raw (a i) (ap i) (T*r i) (mul_pos tp (rp i)) (q i) room.le mul
    exact (div_lt_iff₀ (rp i)).mp ((len i w) ▸ hw)
  refine ⟨cap,?_⟩
  intro π contract B bp enough F proj tr near
  have xc:Continuous (X i):=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
  have zc:Continuous (Z i):=(xc.sub (continuous_const (y:=X i (q i)))).const_smul (r i)⁻¹
  exact (a_material_component_inside_a_projection_disk_contains_only_the_section_lift_of_each_projection_if_it_meets_the_section (π ∘ Z i) (π.continuous.comp zc) (U:=U) (isOpen_ball.preimage zc) bp F proj tr (by simp only [comp_apply,Z,sub_self,smul_zero,map_zero]) (cap _ near) (fun w hw=>(contract _).trans ((mem_ball_zero_iff.mp hw).le.trans enough))).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_material_is_captured_at_every_intermediate_zoom_about_a_nonzero_concentrating_original_core_and_each_sufficiently_wide_transverse_section_is_forced_through_the_core

