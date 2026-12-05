import TwoAxisHelicoid.PaperTheUnconditionalTrueGaussQuotientOfATwoAxisOriginalIsNotMeromorphicAtAnyConformalFilling
import TwoAxisHelicoid.PaperAComplexPuncturedAnalyticFunctionWithMeromorphicSquareExtendsMeromorphically
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace OnePoint Manifold ContDiff
/-- In a genuine puncture of the original surface, simultaneous
meromorphic extendibility of any two distinct Cartesian differentials
would force meromorphic extendibility of the actual Gauss quotient. -/
theorem at_most_one_of_the_three_original_cartesian_weierstrass_differentials_is_meromorphic
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
    ∀(i j:Fin 3),MeromorphicAt (fun z=>immersionComplexCoefficient Y z i) 0 →
      MeromorphicAt (fun z=>immersionComplexCoefficient Y z j) 0 → i=j:=by
  let _:=S
  let _:=hS.1
  intro E he Y i j hi hj
  let f:=fun k:Fin 3=>fun z=>immersionComplexCoefficient Y z k
  change MeromorphicAt (f i) 0 at hi
  change MeromorphicAt (f j) 0 at hj
  have charts:∀e∈atlas ℂ M,HarmonicImmersionChart (fun q:M=>WithLp.ofLp (q:E3)) e:=by
    intro c hc w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic hm hS normal.continuous normal.unit c hc
    exact ⟨fun k=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj k),(harm w hw).2,(reg w hw).2⟩
  have target:∀ᶠ z in 𝓝[≠](0:ℂ),z∈E.coord.target:=by
    rw [E.target_eq];exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have reg:=target.mono fun z hz=>harmonic_immersion_chart_maximal charts he z hz
  have null:∀ᶠ z in 𝓝[≠](0:ℂ), f 0 z^2+f 1 z^2+f 2 z^2=0:=
    reg.mono (fun _ r=>immersionComplexCoefficient_null r.2.1)
  have third(a b k:Fin 3)(ma:MeromorphicAt (f a) 0)(mb:MeromorphicAt (f b) 0)
      (id:∀ᶠ z in 𝓝[≠](0:ℂ),-(f a z^2+f b z^2)=f k z^2):MeromorphicAt (f k) 0:=by
    apply a_holomorphic_puncture_with_meromorphic_square_is_meromorphic
      (reg.mono fun _ r=>(scalarComplexCoefficient_analyticAt (r.1 k)).differentiableAt)
    apply ((ma.pow 2).add (mb.pow 2)).neg.congr id
  have absurd3(m0:MeromorphicAt (f 0) 0)(m1:MeromorphicAt (f 1) 0)(m2:MeromorphicAt (f 2) 0):False:=by
    apply the_original_weierstrass_gauss_quotient_is_not_meromorphic_at_the_filled_puncture hm normal hS ax az E he
    exact m2.div (m0.sub ((MeromorphicAt.const I 0).mul m1))
  have pair01(h0:MeromorphicAt (f 0) 0)(h1:MeromorphicAt (f 1) 0):False:=
    absurd3 h0 h1 (third 0 1 2 h0 h1 (null.mono fun _ eq=>by linear_combination -eq))
  have pair02(h0:MeromorphicAt (f 0) 0)(h2:MeromorphicAt (f 2) 0):False:=
    absurd3 h0 (third 0 2 1 h0 h2 (null.mono fun _ eq=>by linear_combination -eq)) h2
  have pair12(h1:MeromorphicAt (f 1) 0)(h2:MeromorphicAt (f 2) 0):False:=
    absurd3 (third 1 2 0 h1 h2 (null.mono fun _ eq=>by linear_combination -eq)) h1 h2
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact (pair01 hi hj).elim | exact (pair01 hj hi).elim | exact (pair02 hi hj).elim | exact (pair02 hj hi).elim | exact (pair12 hi hj).elim | exact (pair12 hj hi).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_most_one_of_the_three_original_cartesian_weierstrass_differentials_is_meromorphic
