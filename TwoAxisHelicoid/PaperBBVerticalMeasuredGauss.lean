import TwoAxisHelicoid.PaperBBClosedMeasuredGaussPatch
import TwoAxisHelicoid.PaperVerticalAxisGaussLog
import TwoAxisHelicoid.PaperPunctureDoublePoleModel

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology Manifold ContDiff

/-- After conformal compactification, one measured closed local
logarithm patch and the logarithm germ give the double pole of the
actual Gauss differential. No logarithm is needed on a thick annulus. -/
theorem measured_gauss_double_pole_from_local_patch {Y : ℂ→Fin 3→ℝ} {ρ k : ℝ} (rp : 0<ρ)
    (logg : ∃ F : ℂ→ℂ,∀ᶠ z in 𝓝[≠] (0:ℂ),AnalyticAt ℂ F z ∧ immersionGaussMap Y z=exp (F z))
    (p : ℂ→BBClosedRoundTail 0 ρ) (cl : IsClosedEmbedding (({z : ℂ | 0≤z.re}).domRestrict p))
    (val : ∀ z : ℂ,0≤z.re → immersionGaussMap Y (p z).val=exp (z+(k:ℂ)))
    (onto : ∀ x : BBClosedRoundTail 0 ρ, Real.exp k≤‖immersionGaussMap Y x.val‖ → ∃ z : ℂ,0≤z.re ∧ p z=x) :
    MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧ meromorphicOrderAt (immersionGaussLogDerivative Y) 0= -2 := by
  obtain ⟨F,hF⟩ := logg
  obtain ⟨δ,dp,hδ⟩ := Metric.mem_nhdsWithin_iff.mp hF
  have fg (z : ℂ) (hz : 0<‖z‖) (small : ‖z‖<δ) : AnalyticAt ℂ F z ∧ immersionGaussMap Y z=exp (F z) :=
    hδ ⟨by simpa [mem_ball,dist_zero_right] using small,norm_pos_iff.mp hz⟩
  obtain ⟨high,B,inj⟩ := punctured_log_data_of_closed_measured_gauss_halfplane dp
    (fun z hz hs=>⟨(fg z hz hs).1.continuousAt,(fg z hz hs).2⟩) p cl val onto
  obtain ⟨m,o⟩ := immersion_gauss_double_pole_of_univalent_log_halfplane Y F (lt_min dp rp)
    (fun z hz hs=>(fg z hz (hs.trans_le (min_le_left _ _))).1.differentiableAt)
    (fun z hz hs=>(fg z hz (hs.trans_le (min_le_left _ _))).2) (B:=B) (by
      intro K
      let D := max K 0+1
      have pd : 0<D := by dsimp [D]; positivity
      apply ((high (Real.log D)).and_eventually hF).mono
      intro z h
      rw [h.2.2,norm_exp]
      have e := Real.exp_lt_exp.mpr h.1
      rw [Real.exp_log pd] at e
      dsimp [D] at e
      linarith [le_max_left K 0]) inj
  exact ⟨m,by simpa using o⟩

/-- The vertical straight axis constructs the global punctured logarithm
internally. The locally measured end sheet then determines the logarithmic
Gauss pole for the original immersion. -/
theorem vertical_axis_local_gauss_patch_gives_double_pole {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    [PreconnectedSpace M] [NoncompactSpace M] (X : M→Fin 3→ℝ) (closed : IsClosedEmbedding X)
    (charts : ∀ e∈atlas ℂ M,HarmonicImmersionChart X e)
    (axis : ∀ t : ℝ, (![0,0,t] : Fin 3→ℝ)∈Set.range X) (E : PuncturedComplexEnd M)
    (hE : E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (hne : ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionComplexCoefficient (X ∘ E.coord.symm) z 2≠0)
    {ρ k : ℝ} (rp : 0<ρ) (p : ℂ→BBClosedRoundTail 0 ρ)
    (cl : IsClosedEmbedding (({z : ℂ | 0≤z.re}).domRestrict p))
    (val : ∀ z : ℂ,0≤z.re → immersionGaussMap (X ∘ E.coord.symm) (p z).val=exp (z+(k:ℂ)))
    (onto : ∀ x : BBClosedRoundTail 0 ρ, Real.exp k≤‖immersionGaussMap (X ∘ E.coord.symm) x.val‖ →
      ∃ z : ℂ,0≤z.re ∧ p z=x) :
    MeromorphicAt (immersionGaussLogDerivative (X ∘ E.coord.symm)) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative (X ∘ E.coord.symm)) 0= -2 :=
  measured_gauss_double_pole_from_local_patch rp
    (vertical_axis_gauss_log_of_regular_height X closed charts axis E hE hne) p cl val onto

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.measured_gauss_double_pole_from_local_patch
#print axioms TwoAxisHelicoid.Paper.vertical_axis_local_gauss_patch_gives_double_pole
