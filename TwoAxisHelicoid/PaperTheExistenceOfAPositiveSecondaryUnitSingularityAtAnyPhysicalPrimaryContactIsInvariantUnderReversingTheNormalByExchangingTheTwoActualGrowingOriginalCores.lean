import TwoAxisHelicoid.PaperAnyPositiveSecondarySingularityOfAnyIntermediateZoomAtTheSameFirstMergerContactCanBeNormalizedToItsUnitSphereUsingTheSameGrowingOriginalCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Switching the two diverging original cores in a genuine unit-distance
zoom reverses its signed height while preserving its physical contact. -/
theorem a_positive_secondary_unit_singularity_at_a_fixed_physical_contact_also_exists_with_the_opposite_normal
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){w n:E3}:
    HasPositiveUnitSecondarySingularity D w n → HasPositiveUnitSecondarySingularity D w (-n):=by
  rintro ⟨t,tp,tz,c,v,z,here,cgrow,lim,vgrow,unit,pos,_⟩
  let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let o:=fun i=>X i (c i)
  let O:=fun i=>X i (v i)
  let Z:=fun i=>(t i)⁻¹ • (O i-o i)
  let W:=fun i=>(t i)⁻¹ • (o i-O i)
  have original:Tendsto Z (D.l:Filter ℕ) (𝓝 z):=lim
  have oz:Tendsto o (D.l:Filter ℕ) (𝓝 w):=here
  have swap:Tendsto W (D.l:Filter ℕ) (𝓝 (-z)):=by
    have eq:W=fun i=>-Z i:=by funext i;dsimp only [W,Z];rw [←smul_neg,neg_sub]
    rw [eq]
    exact original.neg
  have recovered:Tendsto O (D.l:Filter ℕ) (𝓝 w):=by
    have eq:O=fun i=>o i+t i • Z i:=by
      funext i
      dsimp only [Z]
      rw [smul_smul,mul_inv_cancel₀ (tp i).ne',one_smul]
      abel
    rw [eq]
    simpa only [zero_smul,add_zero] using oz.add (tz.smul original)
  refine ⟨t,tp,tz,v,c,-z,recovered,vgrow,swap,cgrow,by simpa only [norm_neg] using unit,by simpa only [inner_neg_left,inner_neg_right,neg_neg] using pos,?_⟩
  intro ε ep B
  filter_upwards [(Metric.tendsto_nhds.mp swap) ε ep,cgrow.eventually (eventually_gt_atTop B)] with i close large
  exact ⟨c i,close,large⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_secondary_unit_singularity_at_a_fixed_physical_contact_also_exists_with_the_opposite_normal
