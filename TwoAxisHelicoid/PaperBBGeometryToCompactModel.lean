import TwoAxisHelicoid.PaperBBActualHeightPole
import TwoAxisHelicoid.PaperBBGaussBothPoles
import TwoAxisHelicoid.PaperPunctureDoublePoleModel
import TwoAxisHelicoid.RawRoundAnnularCollar

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology Manifold ContDiff

/-- The complete BB §4.3 passage from actual horizontal levels and Gauss
half-planes in the raw annular collar to two geometric double poles,
placed on the same actual immersion and marked end. -/
theorem bb_compact_double_pole_model_of_log_halfplanes {M : Type} [TopologicalSpace M]
    [T2Space M] [NoncompactSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    {X : M→Fin 3→ℝ} (charts : ∀ e∈atlas ℂ M,HarmonicImmersionChart X e)
    (frame : HelicoidSpatialFrame) (c : OpenPartialHomeomorph M ℂ)
    {r ρ R U kappa H b : ℝ} (hr : 0≤r) (lt : r<ρ) (small : ρ<R) (inside : R≤U) (pos : 0<kappa)
    (atlas : c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M) (core : IsCompact c.sourceᶜ)
    (target : c.target={z : ℂ | r<‖z‖ ∧ ‖z‖<U})
    (lim : Tendsto (fun x=>‖c x‖) (cocompact M) (𝓝 r))
    {W F : ℂ→ℂ} (an : AnalyticOnNhd ℂ W {z : ℂ | r<‖z‖ ∧ ‖z‖<R})
    (af : AnalyticOnNhd ℂ F {z : ℂ | r<‖z‖ ∧ ‖z‖<R})
    (inj : InjOn W {z : ℂ | r<‖z‖ ∧ ‖z‖<R})
    (height : ∀ z : ℂ,r<‖z‖ → ‖z‖<ρ → frame.homeo (X (c.symm z)) 2=(W z).re+b)
    (gauss : ∀ z : ℂ,r<‖z‖ → ‖z‖<ρ → immersionGaussMap ((frame.homeo ∘ X) ∘ c.symm) z=exp (F z))
    (plus : BBNormLogInverse (BBClosedRoundTail r ρ) (fun z=>W z.val) (fun z=>F z.val-(kappa:ℂ)))
    (minus : BBNormLogInverse (BBClosedRoundTail r ρ) (fun z=>W z.val) (fun z=> -F z.val-(kappa:ℂ)))
    (tail : ∀ d : ℝ,∃ K : Set (BBClosedRoundTail r ρ),IsCompact K ∧
      ∀ x : BBClosedRoundTail r ρ,(W x.val).re=d → x∉K → kappa < |(F x.val).re|)
    (crossing : ∀ d : ℝ, H < |d| → ∃ A : Set (BBClosedRoundTail r ρ),IsPreconnected A ∧
      (∀ x∈A,(W x.val).re=d) ∧ (∃ p∈A,kappa<(F p.val).re) ∧ (∃ q∈A,(F q.val).re< -kappa))
    (limbs : ∀ d : ℝ,Nonempty (BBHorizontalLevelArms (BBClosedRoundTail r ρ) (fun z=>W z.val) d)) :
    r=0 ∧ Nonempty (CompactDoublePoleModel X) := by
  have cf : Continuous (fun z : BBClosedRoundTail r ρ => F z.val) :=
    continuous_iff_continuousAt.mpr (fun x=>(af x.val ⟨x.property.1,x.property.2.trans_lt small⟩).continuousAt.comp
      continuous_subtype_val.continuousAt)
  obtain ⟨r0,mw,_ow,md,od⟩ := bb_height_double_pole_of_actual_log_halfplanes hr lt small pos
    an inj cf plus minus tail crossing limbs
  subst r
  have radius := lt.trans (small.trans_le inside)
  have ext : c.target=ball (0:ℂ) U \ {0} := by
    rw [target]
    ext z
    change (0<‖z‖ ∧ ‖z‖<U) ↔ dist z 0<U ∧ z≠0
    rw [dist_zero_right,norm_pos_iff]
    exact and_comm
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let E := puncturedComplexEndOfChart c radius ext core (tendsto_zero_iff_norm_tendsto_zero.mpr lim)
  obtain ⟨mg,og⟩ := bb_actual_gauss_double_pole_of_log_halfplane lt small af plus
    ((frame.homeo ∘ X) ∘ c.symm) gauss
  refine ⟨rfl,compactDoublePoles_of_measured_height_and_gauss charts frame E atlas W b ?_
    (mw.eventually_analyticAt.mono fun _ h=>h.differentiableAt) md (by simpa using od) mg (by
      change meromorphicOrderAt (immersionGaussLogDerivative ((frame.homeo ∘ X) ∘ c.symm)) 0= -2
      simpa using og)⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) lt)] with z hn hz
  exact height z (norm_pos_iff.mpr hn) (mem_ball_zero_iff.mp hz)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bb_compact_double_pole_model_of_log_halfplanes
