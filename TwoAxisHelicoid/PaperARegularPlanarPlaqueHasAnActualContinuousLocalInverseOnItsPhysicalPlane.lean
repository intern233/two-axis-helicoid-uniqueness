import TwoAxisHelicoid.PaperSupportingPlaneRegularHarmonicDisk

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A prescribed sufficiently small planar patch really parametrizes every
nearby physical point of its plane by a continuous choice of parameters. -/
theorem genuine_planar_plaque_has_continuous_local_inverse_inside_any_parameter_neighborhood
    (Y:ℂ→E3) {n:E3} (unit:‖n‖=1) (smooth:ContDiffAt ℝ 1 Y 0)
    (inj:Injective (fderiv ℝ Y 0))
    (plane:∀ᶠ z in 𝓝 (0:ℂ),inner ℝ (Y z) n=inner ℝ (Y 0) n)
    {U:Set ℂ}(near:U∈𝓝 0):
    ∃O:Set E3,IsOpen O ∧ Y 0∈O ∧ ∃b:E3→ℂ,ContinuousOn b O ∧ b (Y 0)=0 ∧
      ∀v∈O,b v∈U ∧ (inner ℝ v n=inner ℝ (Y 0) n → Y (b v)=v):=by
  let K:=normalReferencePlane n
  let π:E3→L[ℝ]K:=K.orthogonalProjectionOnto
  let W:=fun v:E3=>π (v-Y 0)
  let φ:=W ∘ Y
  let D:=π.comp (fderiv ℝ Y 0)
  have ip(v:E3)(mem:v∈K):(π v:E3)=v:=congrArg Subtype.val (K.orthogonalProjectionOnto_mem_subspace_eq_self (⟨v,mem⟩:K))
  have inK:∀ᶠ z in 𝓝 (0:ℂ),Y z-Y 0∈K:=plane.mono fun z hz=>(normalReferencePlane_mem _ _).mpr (by rw [inner_sub_left,hz,sub_self])
  have Yd:=smooth.differentiableAt one_ne_zero
  have hd:HasFDerivAt φ D 0:=π.hasFDerivAt.comp 0 (Yd.hasFDerivAt.sub_const _)
  have sm:ContDiffAt ℝ 1 φ 0:=π.contDiff.contDiffAt.comp 0 (smooth.sub contDiffAt_const)
  have eq:(fun z=>(φ z:E3))=ᶠ[𝓝 (0:ℂ)] fun z=>Y z-Y 0:=inK.mono (fun z hz=>ip _ hz)
  have cd:K.subtypeL.comp D=fderiv ℝ Y 0:=(K.subtypeL.hasFDerivAt.comp 0 hd).unique ((Yd.hasFDerivAt.sub_const _).congr_of_eventuallyEq eq)
  have di:Injective D:=fun u v e=>inj (by rw [←cd];exact congrArg K.subtypeL e)
  have sur:Surjective D:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Complex.finrank_real_complex,normalReferencePlane_finrank unit])).mp di
  let E:ℂ≃L[ℝ]K:=(LinearEquiv.ofBijective D.toLinearMap ⟨di,sur⟩).toContinuousLinearEquiv
  have de:HasFDerivAt φ (E:ℂ→L[ℝ]K) 0:=hd
  let e:=sm.toOpenPartialHomeomorph φ de (by simp)
  have es:(0:ℂ)∈e.source:=sm.mem_toOpenPartialHomeomorph_source de (by simp)
  obtain ⟨r,rp,ballsub⟩:=Metric.mem_nhds_iff.mp (inter_mem near (show {z:ℂ|Y z-Y 0∈K}∈𝓝 0 from inK))
  let V:=ball (0:ℂ) r ∩e.source
  let O:=W ⁻¹' (e '' V)
  have cw:Continuous W:=π.continuous.comp (continuous_id.sub continuous_const)
  have ot:IsOpen O:=(e.isOpen_image_of_subset_source (isOpen_ball.inter e.open_source) inter_subset_right).preimage cw
  have zero:Y 0∈O:=⟨0,⟨mem_ball_self rp,es⟩,rfl⟩
  have inside:MapsTo W O e.target:=by rintro v ⟨z,zv,hz⟩;rw [←hz];exact e.map_source zv.2
  refine ⟨O,ot,zero,e.symm ∘ W,e.continuousOn_symm.comp cw.continuousOn inside,e.left_inv es,?_⟩
  rintro v ⟨z,hz,ev⟩
  have loc:(e.symm ∘ W) v=z:=by change e.symm (W v)=z;rw [←ev,e.left_inv hz.2]
  rw [loc]
  refine ⟨(ballsub hz.1).1,?_⟩
  intro same
  have vk:v-Y 0∈K:=(normalReferencePlane_mem _ _).mpr (by rw [inner_sub_left,same,sub_self])
  exact sub_left_injective ((ip _ (ballsub hz.1).2).symm.trans ((congrArg Subtype.val ev).trans (ip _ vk)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_planar_plaque_has_continuous_local_inverse_inside_any_parameter_neighborhood
