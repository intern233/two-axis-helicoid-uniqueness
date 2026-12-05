import TwoAxisHelicoid.PaperOriginalAntiholomorphicCollarHasAPositiveReflectedLogGerm
import TwoAxisHelicoid.PaperFixedApproachesInAReflectedPositiveLogGermAreAsymptoticallyReal
import TwoAxisHelicoid.PaperOriginalMaterialLogNormalityControlsExactRadialError
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology ComplexConjugate Manifold ContDiff

/-- Every genuine material approach fixed by the actual antiholomorphic
surface action is first-order equivalent to the straight ray at the same
modulus, at its specified boundary fixed point. -/
theorem every_genuine_fixed_approach_is_little_o_from_its_own_exact_material_radius
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]
    (d:OpenPartialHomeomorph M ℂ)(f:M≃ₜM)(anti:AntiholomorphicInSurfaceCharts f)
    {r R:ℝ}(rp:0<r)(rr:r<R)(atlas:d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (atR:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (escape:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (p:RoundEndIdealCircle r)(trace:Tendsto (d ∘ f ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (p:ℂ)))
    {ι:Type*}{l:Filter ι}[l.NeBot]{z:ι→ℂ}(lim:Tendsto z l (𝓝 (p:ℂ)))
    (out:∀ᶠ k in l,r<‖z k‖)(fixed:∀ᶠ k in l,d (f (d.symm (z k)))=z k):
    Tendsto (fun k=>dist (z k) (roundIdealRadialPoint p ‖z k‖)/(‖z k‖-r)) l (𝓝 0):=by
  obtain ⟨F,_,fz,⟨c,cn,der⟩,extend⟩:=original_antiholomorphic_end_at_a_fixed_mark_has_a_positive_reflected_log_germ d f anti rp rr atlas core target atR escape p trace
  let s:=fun k=>Complex.log (z k/(p:ℂ))
  have pn:(p:ℂ)≠0:=norm_pos_iff.mp (rp.trans_eq p.property.symm)
  have divL:Tendsto (fun k=>z k/(p:ℂ)) l (𝓝 1):=by simpa only [div_self pn] using lim.div_const (p:ℂ)
  have sl:Tendsto s l (𝓝 0):=by
    change Tendsto (Complex.log ∘ (fun k=>z k/(p:ℂ))) l (𝓝 0)
    simpa only [Complex.log_one] using (continuousAt_clog one_mem_slitPlane).tendsto.comp divL
  have pos:∀ᶠ k in l,0<(s k).re:=out.mono fun k h=>by
    change 0<(Complex.log (z k/(p:ℂ))).re
    rw [Complex.log_re,norm_div,p.property];exact Real.log_pos ((one_lt_div rp).mpr h)
  have into:Tendsto (conj ∘ s) l (𝓝[{z:ℂ|0<z.re}] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [map_zero] using (Complex.continuous_conj.tendsto 0).comp sl,?_⟩
    exact pos.mono fun k h=>by simpa only [Function.comp_apply,mem_ofPred_eq,conj_re] using h
  have fix:∀ᶠ k in l,F (conj (s k))=s k:=by
    filter_upwards [into.eventually extend,fixed,out] with k eq hold low
    have nz:z k≠0:=norm_pos_iff.mp (rp.trans low)
    have inv:(p:ℂ)*Complex.exp (s k)=z k:=by change (p:ℂ)*Complex.exp (Complex.log (z k/(p:ℂ)))=z k;rw [Complex.exp_log (div_ne_zero nz pn)];field_simp
    simpa only [Function.comp_apply,starRingEnd_self_apply,inv,hold] using eq
  have angle:=(fixed_approach_to_a_positive_reflection_germ_is_asymptotically_normal cn der fz sl pos fix).2
  exact vanishing_log_angular_slope_forces_little_o_of_genuine_radial_depth rp p lim out angle
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_genuine_fixed_approach_is_little_o_from_its_own_exact_material_radius
