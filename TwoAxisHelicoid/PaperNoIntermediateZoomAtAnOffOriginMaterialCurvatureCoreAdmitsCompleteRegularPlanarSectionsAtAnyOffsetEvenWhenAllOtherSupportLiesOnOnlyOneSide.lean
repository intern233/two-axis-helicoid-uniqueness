import TwoAxisHelicoid.PaperAtEveryIntermediateScaleAroundAnActualOffOriginConcentratingCoreTheWholeOriginalMaterialInEachBoundedWindowIsCapturedAndAnyLargeTransverseSectionIsForcedThroughTheExactCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- At intermediate scale, no full transverse regular plane can be realized by sections
over arbitrarily large disks, even if all other support lies on one side. Already one
sufficiently wide disk excludes all sections whose central mark stays bounded and
either differs from the core's spatial origin or has bounded rescaled curvature. -/
theorem in_every_intermediate_zoom_at_an_off_origin_concentrating_core_one_fixed_projected_disk_excludes_all_genuine_regular_sections_with_center_in_a_prescribed_bounded_window
    (s:PaperSurface){l:Filter ℕ}{a r:ℕ→ℝ}(ap:∀i,0<a i)(rp:∀i,0<r i)
    (sh:Tendsto a l (𝓝 0))(small:Tendsto r l (𝓝 0))(q:ℕ→s.carrier){z:E3}(nz:z≠0):
    let X:=fun i (w:s.carrier)=>a i • coordinateToEuclidean (s.position w)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    Tendsto (fun i=>X i (q i)) l (𝓝 z) → Tendsto (fun i=>r i*κ i (q i)) l atTop →
    let Z:=fun i (w:s.carrier)=>(r i)⁻¹ • (X i w-X i (q i))
    ∀T>0,∃B>0,∀K:ℝ,∀ᶠ i in l,∀(π:E3→L[ℝ]ℂ),(∀x,‖π x‖≤‖x‖) →
      ∀F:C(closedBall (0:ℂ) B,s.carrier),(∀w,π (Z i (F w))=w.val) →
      (∀w,∃V∈𝓝 (F w),InjOn (π ∘ Z i) V) →
      ∀x:closedBall (0:ℂ) B,x.val=0 → ‖Z i (F x)‖<T →
        Z i (F x)=0 ∧ K<surfaceCurvatureScale (fun w=>(a i/r i) • s.position w) (F x):=by
  intro X κ here blow Z T tp
  obtain ⟨P,pp,all⟩:=all_material_is_captured_at_every_intermediate_zoom_about_a_nonzero_concentrating_original_core_and_each_sufficiently_wide_transverse_section_is_forced_through_the_core
  have bp:0<P*T:=mul_pos pp tp
  refine ⟨P*T,bp,?_⟩
  intro K
  filter_upwards [all s ap rp sh small q nz here blow T tp,blow.eventually_gt_atTop K] with i row high π contract F proj tr x x0 near
  have mark:x=⟨0,mem_closedBall_self bp.le⟩:=Subtype.ext x0
  have hit:F x=q i:=by rw [mark];exact row.2 π contract bp le_rfl F proj tr (mark ▸ near)
  rw [hit]
  refine ⟨by simp only [Z,sub_self,smul_zero],?_⟩
  have top:=positive_surface_dilation_curvature s.regular_charts s.minimal (div_pos (ap i) (rp i)) 0 (q i)
  have bot:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 (q i)
  simp only [sub_zero] at top bot
  rw [top]
  change K<r i*surfaceCurvatureScale (fun w=>a i • s.position w) (q i) at high
  rw [bot] at high
  convert high using 1
  field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_intermediate_zoom_at_an_off_origin_concentrating_core_one_fixed_projected_disk_excludes_all_genuine_regular_sections_with_center_in_a_prescribed_bounded_window

