import TwoAxisHelicoid.PaperEveryArbitrarilyFarAndArbitrarilyThinOpenAffineHeightSlabOfThePointedMinimalPlaneContainsNormalsUniformlyTransverseToEveryPrescribedDirection
import TwoAxisHelicoid.PaperAnAffinePlaneContainingOneParameterGermOfTheActualPointedMinimalSurfaceContainsItsEntireSpatialTrace
import TwoAxisHelicoid.HarmonicLocalMaximum
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- On the same actual chart containing any chosen parameter center, the affine height
crosses both sides of its value at that center. This holds even at a critical point. -/
theorem CenteredOriginalPlaneCharts.every_actual_minimal_chart_of_a_height_surjective_pointed_plane_crosses_both_sides_of_its_center_height
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(u:ℂ)(T:E3→L[ℝ]ℝ)(surj:Surjective (T ∘ F)):
    let Q:=A.disk u
    let D:=ball (0:ℂ) (A.radius u)
    let h:=T ∘ coordinateToEuclidean ∘ Q.position
    (∃x∈D,h x<T (F u)) ∧ ∃y∈D,T (F u)<h y:=by
  intro Q D h
  let p:D:=⟨0,mem_ball_self (A.positive u)⟩
  let G:=A.parameter u
  have fac(t:D):h t=T (F (G t)):=congrArg T (A.factor u t).symm
  have value:h 0=T (F u):=(fac p).trans (congrArg (T ∘ F) (A.center u))
  have z0:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
  have harm:HarmonicAt h 0:=((Q.harmonic 0 z0).comp_CLM coordinateToEuclidean).comp_CLM T
  have varying:¬∀ᶠ w in 𝓝 (0:ℂ),h w=h 0:=by
    intro flat
    have cv:Filter.map G (𝓝 p)=𝓝 u:=((A.open_embedding u).map_nhds_eq p).trans (congrArg _ (A.center u))
    have lift:∀ᶠ v in 𝓝 u,T (F v)=T (F u):=by
      rw [←cv]
      change ∀ᶠ w:D in 𝓝 p,T (F (G w))=T (F u)
      filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually flat] with w hw
      exact (fac w).symm.trans (hw.trans value)
    obtain ⟨v,hi⟩:=surj (T (F u)+1)
    have fixed:=A.affine_height_unique_continuation T (T (F u)) lift v
    change T (F v)=T (F u)+1 at hi
    linarith
  have room:∀ᶠ w in 𝓝 (0:ℂ),w∈D:=ball_mem_nhds 0 (A.positive u)
  constructor
  · by_contra! no
    have low:IsLocalMax (-h) 0:=room.mono fun w hw=>by change -h w≤ -h 0;rw [value];exact neg_le_neg (no w hw)
    have constant:=harmonic_eventually_constant_at_local_max harm.neg low
    exact varying (constant.mono fun w hw=>neg_injective hw)
  · by_contra! no
    have high:IsLocalMax h 0:=room.mono fun w hw=>by rw [value];exact no w hw
    exact varying (harmonic_eventually_constant_at_local_max harm high)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.every_actual_minimal_chart_of_a_height_surjective_pointed_plane_crosses_both_sides_of_its_center_height
