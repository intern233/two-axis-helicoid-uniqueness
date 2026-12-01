import TwoAxisHelicoid.SmoothTorusCurveLift
import TwoAxisHelicoid.TorusOrientationCirclePeriods

/-! Actual C¹ torus circles have C¹ plane lifts with their actual lattice
period. Nonzero chart velocity forces nonzero lift velocity; neither a
chosen smooth lift nor its regularity is an additional curve hypothesis. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1700000

 theorem torus_curve_lift_chart_derivative (L : PeriodPair) (g : ℝ → PeriodTorus L)
    (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 g) (F : ℝ → ℂ) (hF : Continuous F)
    (project : ∀ s,periodTorusProjection L (F s)=g s) (s : ℝ) :
    deriv F s=deriv (fun r => chartAt ℂ (g s) (g r)) s := by
  let e:=chartAt ℂ (g s)
  let p:ℝ → ℂ:=fun u=>e (g u)
  have hp:ContDiffAt ℝ 1 p s:=(contMDiffAt_iff_target.mp (hg s)).2.contDiffAt
  have hnh:∀ᶠ u in 𝓝 s,g u∈e.source:=
    hg.continuous.continuousAt (e.open_source.mem_nhds (mem_chart_source ℂ (g s)))
  have hl:∀ᶠ u in 𝓝 s,F u-p u∈L.lattice:=by
    filter_upwards [hnh] with u hu
    apply (periodTorusProjection_eq_iff L (p u) (F u)).mp
    rw [project,← periodTorus_chart_symm_eq_projection L (g s)]
    exact e.left_inv hu
  have hd:IsDiscrete (L.lattice:Set ℂ):=
    isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology L.lattice))
  have ht:Tendsto (fun u=>F u-p u) (𝓝 s) (𝓝[L.lattice] (F s-p s)):=
    tendsto_nhdsWithin_iff.mpr ⟨hF.continuousAt.sub hp.continuousAt,hl⟩
  rw [hd.nhdsWithin _ hl.self_of_nhds] at ht
  have he:F =ᶠ[𝓝 s] (fun u=>p u+(F s-p s)):=by
    filter_upwards [tendsto_pure.mp ht] with u hu
    linear_combination hu
  simpa only [deriv_add_const] using he.deriv_eq

 theorem smooth_torus_orientation_circle_period (L : PeriodPair)
    (u : C(OrientationCircle,PeriodTorus L))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ=>u (t:OrientationCircle))) :
    ∃ (γ : ℝ → ℂ) (ν : L.lattice),ContDiff ℝ 1 γ ∧
      (∀ t,periodTorusProjection L (γ t)=u (t:OrientationCircle)) ∧
      (∀ t,γ (t+1)=γ t+ν.1) ∧
      ∀ t,deriv γ t=deriv (fun r : ℝ=>chartAt ℂ (u (t:OrientationCircle))
        (u (r:OrientationCircle))) t := by
  obtain ⟨z,hz⟩:=(Quotient.mk_surjective:Function.Surjective (periodTorusProjection L)) (u ((0:ℝ):OrientationCircle))
  obtain ⟨γ,hγ,_,proj⟩:=smooth_torus_curve_has_plane_lift L
    (fun t : ℝ=>u (t:OrientationCircle)) smooth z hz
  let v:=γ 1-γ 0
  have hv:v∈L.lattice:=(periodTorusProjection_eq_iff L _ _).mp (by
    rw [proj,proj]
    congr 1
    exact (AddCircle.coe_period (1:ℝ)).symm)
  refine ⟨γ,⟨v,hv⟩,hγ,proj,?_,?_⟩
  · intro t
    have eq:=(periodTorusProjection_isCoveringMap L).eq_of_comp_eq
      (hγ.continuous.comp (continuous_id.add continuous_const))
      (hγ.continuous.add continuous_const) (by
        funext r
        change periodTorusProjection L (γ (r+1))=periodTorusProjection L (γ r+v)
        rw [periodTorusProjection_add_lattice L _ _ hv,proj,proj,AddCircle.coe_add_period])
      0 (by dsimp [v];simp)
    exact congrFun eq t
  · exact torus_curve_lift_chart_derivative L _ smooth γ hγ.continuous proj

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_torus_orientation_circle_period
