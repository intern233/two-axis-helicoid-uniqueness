import TwoAxisHelicoid.PaperPositiveLeafNormalizedCurvatureChart
import TwoAxisHelicoid.SmoothImmersionLeftInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- A regular smooth parametrization of a patch of an embedded immersed
disk is open in its actual parameter surface, including when only its
physical values were originally specified. -/
theorem embedded_regular_disk_patch_parameter {Z Y:ℂ→E3}{U:Set ℂ}
    (op:IsOpen U)(emb:Topology.IsEmbedding (fun p:cm1OpenDisk 1=>Z p))
    (zg:∀p:cm1OpenDisk 1,ContDiffAt ℝ ∞ Z p ∧ Injective (fderiv ℝ Z p))
    (yg:∀z∈U,ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z))
    (im:∀z∈U,Y z∈range (fun p:cm1OpenDisk 1=>Z p)):
    ∃ f:ℂ→cm1OpenDisk 1,(∀z∈U,Z (f z)=Y z) ∧ ContinuousOn f U ∧
      ∀V:Set ℂ,IsOpen V → V⊆U → IsOpen (f '' V):=by
  classical
  let o:cm1OpenDisk 1:=⟨0,mem_ball_self (by norm_num)⟩
  let f(z:ℂ):cm1OpenDisk 1:=if h:z∈U then (im z h).choose else o
  have eq(z:ℂ)(h:z∈U):Z (f z)=Y z:=by simp [f,h,(im z h).choose_spec]
  have eqAt(z:ℂ)(h:z∈U):(fun t=>Z (f t))=ᶠ[𝓝 z] Y:=by
    filter_upwards [op.mem_nhds h] with t ht using eq t ht
  have fc(z:ℂ)(h:z∈U):ContinuousAt f z:=by
    apply emb.isInducing.continuousAt_iff.mpr
    exact (yg z h).1.continuousAt.congr_of_eventuallyEq (eqAt z h)
  refine ⟨f,eq,fun z h=>(fc z h).continuousWithinAt,?_⟩
  intro V ov sub
  let g:ℂ→ℂ:=fun z=>(f z:ℂ)
  have ident(z:ℂ)(h:z∈U):Z ∘ g=ᶠ[𝓝 z] Y:=eqAt z h
  have openG:IsOpen (g '' V):=by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    have inside:=sub hz
    have sy:ContDiffAt ℝ ∞ (Z ∘ g) z:=(yg z inside).1.congr_of_eventuallyEq (ident z inside)
    have sg:ContDiffAt ℝ ∞ g z:=contDiffAt_of_comp_immersion (zg (f z)).1 (zg (f z)).2 (continuous_subtype_val.continuousAt.comp (fc z inside)) sy
    have deriv:=fderiv_comp z ((zg (f z)).1.differentiableAt (by simp)) (sg.differentiableAt (by simp))
    have e:fderiv ℝ (Z ∘ g) z=fderiv ℝ Y z:=(ident z inside).fderiv_eq
    have inj:Injective (fderiv ℝ g z):=by
      intro x y h
      apply (yg z inside).2
      rw [←e,deriv]
      exact congrArg (fderiv ℝ Z (g z)) h
    have sur:Surjective (fderiv ℝ g z):=LinearMap.surjective_of_injective (f:=(fderiv ℝ g z).toLinearMap) inj
    have locally:=((sg.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr sur))
    rw [←locally]
    exact Filter.image_mem_map (ov.mem_nhds hz)
  have equal:f '' V=Subtype.val ⁻¹' (g '' V):=by
    ext p
    constructor
    · rintro ⟨z,h,rfl⟩
      exact ⟨z,h,rfl⟩
    · rintro ⟨z,h,e⟩
      exact ⟨z,h,Subtype.ext e⟩
  rw [equal]
  exact openG.preimage continuous_subtype_val
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_regular_disk_patch_parameter
