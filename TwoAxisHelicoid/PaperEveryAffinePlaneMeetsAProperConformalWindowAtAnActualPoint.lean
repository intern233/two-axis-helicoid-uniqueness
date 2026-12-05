import TwoAxisHelicoid.PaperAProperHarmonicConformalEuclideanWindowCannotOmitAnAffineHalfspace
import Mathlib.Topology.Order.IntermediateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace Function
open scoped Topology ComplexOrder RealInnerProductSpace
/-- Both open halfspaces of any affine plane meet the very same connected
window, so it contains an actual point of that plane. -/
theorem proper_harmonic_conformal_window_takes_each_exact_physical_height
    {a:ℝ}(ap:0<a)(X:ℂ→E3)
    (harm:∀z:ℂ,z.re∈Ioc (0:ℝ) a → z.im∈Icc (-a) a → HarmonicAt X z)
    (conf:∀z:ℂ,z.re∈Ioc (0:ℝ) a → z.im∈Icc (-a) a →
      inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (escape:∀B:ℝ,∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ → z.re<a → z.im∈Ioo (-a) a → B<‖X z‖)
    (U:E3≃ₗᵢ[ℝ]E3)(v:E3):
    ∃z:ℂ,z.re∈Ioc (0:ℝ) a ∧ z.im∈Icc (-a) a ∧ (U (X z)-v) 2=0:=by
  obtain ⟨p,pr,pi,low⟩:=proper_harmonic_conformal_Euclidean_window_meets_the_negative_height_halfspace ap X harm conf escape U v
  obtain ⟨q,qr,qi,neg⟩:=proper_harmonic_conformal_Euclidean_window_meets_the_negative_height_halfspace ap X harm conf escape
    (U.trans (LinearIsometryEquiv.neg ℝ)) (-v)
  have high:0<(U (X q)-v) 2:=by
    change (-U (X q) - -v) 2<0 at neg
    change -((U (X q)) 2) - -v 2<0 at neg
    change 0<(U (X q)) 2-v 2
    linarith
  let D:Set ℂ:=Ioc (0:ℝ) a ×ℂ Icc (-a) a
  let H:=fun z=>(U (X z)-v) 2
  have cv:Convex ℝ D:=((convex_Ioc (0:ℝ) a).linear_preimage reCLM.toLinearMap).inter ((convex_Icc (-a) a).linear_preimage imCLM.toLinearMap)
  have ch:ContinuousOn H D:=by
    intro z hz
    have hh:=harm z hz.1 hz.2
    exact ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).continuous.continuousAt.comp
      ((U.continuous.continuousAt.comp hh.1.continuousAt).sub_const v)).continuousWithinAt
  obtain ⟨z,hz,zero⟩:=(cv.isPreconnected.image H ch).Icc_subset (mem_image_of_mem H (show p∈D from ⟨pr,pi⟩))
    (mem_image_of_mem H (show q∈D from ⟨qr,qi⟩)) (show (0:ℝ)∈Icc (H p) (H q) from ⟨low.le,high.le⟩)
  exact ⟨z,hz.1,hz.2,zero⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_harmonic_conformal_window_takes_each_exact_physical_height
