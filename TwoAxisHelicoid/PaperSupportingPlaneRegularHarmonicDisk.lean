import TwoAxisHelicoid.PaperBoundaryLeafHarmonicDisk
import TwoAxisHelicoid.NormalPlaneProjectionIsomorphism

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- If an immersed harmonic disk touches a supporting plane at its center,
its image contains a neighborhood of that center inside the plane. -/
theorem supporting_plane_neighborhood_in_harmonic_disk
    (Y:ℂ→E3) (n:E3) (unit:‖n‖=1) {d:ℝ} (dp:0<d)
    (harm:HarmonicAt Y 0) (smooth:ContDiffAt ℝ 1 Y 0) (inj:Injective (fderiv ℝ Y 0))
    (side:∀ z∈ball 0 d,⟪Y 0,n⟫_ℝ≤⟪Y z,n⟫_ℝ):
    ∃ W:Set E3,IsOpen W ∧ Y 0∈W ∧ W∩{v|⟪v,n⟫_ℝ=⟪Y 0,n⟫_ℝ}⊆Y '' ball 0 d := by
  let K:=normalReferencePlane n
  let π:E3→L[ℝ]K:=K.orthogonalProjectionOnto
  let h:=fun z=> -(innerSL ℝ n) (Y z)
  have loc:IsLocalMax h 0:=by
    filter_upwards [ball_mem_nhds (0:ℂ) dp] with z hz
    exact neg_le_neg (by simpa only [innerSL_apply_apply,real_inner_comm n] using side z hz)
  have ha:HarmonicAt h 0:=(harm.comp_CLM (innerSL ℝ n)).neg
  have plateau:=harmonic_eventually_constant_at_local_max ha loc
  have inK:∀ᶠ z in 𝓝 (0:ℂ),Y z-Y 0∈K:=by
    filter_upwards [plateau] with z hz
    apply (normalReferencePlane_mem _ _).mpr
    rw [inner_sub_left,sub_eq_zero]
    calc
      _ = inner ℝ n (Y z) := real_inner_comm _ _
      _ = inner ℝ n (Y 0) := neg_injective hz
      _ = _ := real_inner_comm _ _
  let φ:=fun w=>π (Y w-Y 0)
  let D:=π.comp (fderiv ℝ Y 0)
  have Yd:=smooth.differentiableAt one_ne_zero
  have hd:HasFDerivAt φ D 0:=π.hasFDerivAt.comp 0 (Yd.hasFDerivAt.sub_const _)
  have S:ContDiffAt ℝ 1 φ 0:=π.contDiff.contDiffAt.comp 0 (smooth.sub contDiffAt_const)
  have pr(v:E3)(hv:v∈K):(π v:E3)=v:=
    congrArg Subtype.val (K.orthogonalProjectionOnto_mem_subspace_eq_self (⟨v,hv⟩:K))
  have eq:(fun z=>(φ z:E3))=ᶠ[𝓝 (0:ℂ)] fun z=>Y z-Y 0:=inK.mono (fun z hz=>pr _ hz)
  have cder:K.subtypeL.comp D=fderiv ℝ Y 0:=
    (K.subtypeL.hasFDerivAt.comp 0 hd).unique ((Yd.hasFDerivAt.sub_const _).congr_of_eventuallyEq eq)
  have di:Injective D:=fun u v e=>inj (by rw [←cder];exact congrArg K.subtypeL e)
  have sur:Surjective D:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Complex.finrank_real_complex,normalReferencePlane_finrank unit])).mp di
  let E:ℂ≃L[ℝ]K:=(LinearEquiv.ofBijective D.toLinearMap ⟨di,sur⟩).toContinuousLinearEquiv
  have he:HasFDerivAt φ (E:ℂ→L[ℝ]K) 0:=hd
  let e:=S.toOpenPartialHomeomorph φ he (by simp)
  have es:(0:ℂ)∈e.source:=S.mem_toOpenPartialHomeomorph_source he (by simp)
  obtain ⟨r,rp,near⟩:=Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds (0:ℂ) dp) (show {z:ℂ|Y z-Y 0∈K}∈𝓝 0 from inK))
  let O:=ball (0:ℂ) r ∩e.source
  let W:=fun z:E3=>π (z-Y 0)
  refine ⟨W ⁻¹' (e '' O),(e.isOpen_image_of_subset_source (isOpen_ball.inter e.open_source) inter_subset_right).preimage
    (π.continuous.comp (continuous_id.sub continuous_const)),⟨0,⟨mem_ball_self rp,es⟩,rfl⟩,?_⟩
  rintro v ⟨⟨z,hz,same⟩,vp⟩
  have vk:v-Y 0∈K:=(normalReferencePlane_mem _ _).mpr (by rw [inner_sub_left,vp,sub_self])
  have vz:Y z-Y 0=v-Y 0:=by
    calc
      _ = (π (Y z-Y 0):E3) := (pr _ (near hz.1).2).symm
      _ = (π (v-Y 0):E3) := congrArg Subtype.val same
      _ = _ := pr _ vk
  exact ⟨z,(near hz.1).1,sub_left_injective vz⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.supporting_plane_neighborhood_in_harmonic_disk
