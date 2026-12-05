import TwoAxisHelicoid.PaperEmbeddedDiskSmoothPhysicalLift
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff
/-- The physical patch only needs to be continuous and lie on the material leaf on its own true open domain. Its actual disk parameter is uniquely pinned there, and inherits smoothness at each genuine smooth seed. -/
theorem a_material_patch_on_an_arbitrary_open_domain_has_a_single_actual_continuous_disk_parameter_with_smoothness_at_each_smooth_seed
    (Z E:ℂ→E3)(U:Set ℂ)(op:IsOpen U)(emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ Injective (fderiv ℝ Z w))(ce:ContinuousOn E U)
    (land:∀z∈U,E z∈range (fun w:complexUnitDisk=>Z (w:ℂ))):
    ∃G:ℂ→ℂ,ContinuousOn G U ∧ (∀z∈U,G z∈complexUnitDisk ∧ Z (G z)=E z) ∧
      ∀z∈U,ContDiffAt ℝ ∞ E z → ContDiffAt ℝ ∞ G z:=by
  classical
  let X:complexUnitDisk→E3:=fun w=>Z (w:ℂ)
  let _ :Nonempty complexUnitDisk:=⟨⟨0,by simp [complexUnitDisk]⟩⟩
  let f(v:ℂ):=invFun X (E v)
  have eq(v:ℂ)(hv:v∈U):X (f v)=E v:=invFun_eq (land v hv)
  have cf:ContinuousOn f U:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply emb.continuous_iff.mpr
    have ii:X∘(fun v:U=>f v)=(fun v:U=>E v):=funext (fun v=>eq _ v.property)
    change Continuous (X∘(fun v:U=>f v))
    rw [ii]
    exact continuousOn_iff_continuous_domRestrict.mp ce
  let G(v:ℂ):ℂ:=(f v:ℂ)
  have cG:ContinuousOn G U:=continuous_subtype_val.comp_continuousOn cf
  refine ⟨G,cG,fun z hz=>⟨(f z).property,eq z hz⟩,?_⟩
  intro z hz sm
  have wx:G z∈complexUnitDisk:=(f z).property
  have xs:ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ Z) (G z):=by
    apply contDiffAt_pi.mpr
    intro j
    exact (_root_.HarmonicAt.analyticAt (((geo _ wx).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj j))).contDiffAt
  have sZ:ContDiffAt ℝ ∞ Z (G z):=by
    convert coordinateToEuclidean.contDiff.contDiffAt.comp (G z) xs using 1
    exact (funext (fun w=>surfaceEuclidean_toCartesian (Z w))).symm
  have germ:Z∘G=ᶠ[𝓝 z] E:=by filter_upwards [op.mem_nhds hz] with w hw using eq w hw
  exact contDiffAt_of_comp_immersion sZ (geo _ wx).2 ((cG z hz).continuousAt (op.mem_nhds hz)) (sm.congr_of_eventuallyEq germ)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_material_patch_on_an_arbitrary_open_domain_has_a_single_actual_continuous_disk_parameter_with_smoothness_at_each_smooth_seed
