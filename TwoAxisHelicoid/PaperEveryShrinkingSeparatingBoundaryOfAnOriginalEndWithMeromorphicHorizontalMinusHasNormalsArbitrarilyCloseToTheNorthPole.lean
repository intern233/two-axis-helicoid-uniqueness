import TwoAxisHelicoid.PaperARegularMeromorphicHorizontalNullDifferentialAndMeromorphicGaussRatioForceAllThreeCartesianCoefficientsToExtend
import TwoAxisHelicoid.PaperAUniformBoundOnCofinalSeparatingMaterialBoundariesForcesMeromorphicExtensionOfAnyHolomorphicGaussRatio
import TwoAxisHelicoid.PaperAtLeastTwoDistinctCartesianHeightDifferentialsAreEssentialAtEveryConformalFillingOfAnyOriginalSurface
import TwoAxisHelicoid.PaperOmissionOfOneNorthPolarCapMakesTheHorizontalMinusNullCoefficientUniformlyDominatePhysicalSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology Manifold ContDiff

/-- On the prescribed complex structure, if the genuine horizontal-minus
differential is a nonzero meromorphic germ then every cofinal family of
separators approaches the omitted Gauss chart pole on every late member. -/
theorem a_nonvanishing_meromorphic_horizontal_minus_of_an_actual_unmarked_end_forces_north_pole_samples_on_every_late_separating_material_boundary
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T):
    letI:=T
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun p:M=>WithLp.ofLp (p:E3)) ∘ E.coord.symm
    let P:=immersionComplexCoefficient Y
    MeromorphicAt (fun z=>nullHorizontalMinus (P z)) 0 →
    (∀ᶠ z in 𝓝[≠] (0:ℂ),nullHorizontalMinus (P z)≠0) →
    ∀ {ι:Type*}{l:Filter ι}(U:ι→Set ℂ),(∀i,IsOpen (U i))→(∀i,(0:ℂ)∈U i)→
    (∀δ>0,∀ᶠ i in l,closure (U i)⊆ball 0 δ)→
    ∀ c : ℝ, c < 1 → ∀ᶠ i in l,∃ z ∈ frontier (U i),c < N (E.coord.symm z:E3) 2:=by
  let _:=T
  let _:=hT.1
  intro E he Y P mL nz ι l U op owns sh c cp
  have charts:∀e∈atlas ℂ M,HarmonicImmersionChart (fun q:M=>WithLp.ofLp (q:E3)) e:=by
    intro t ht w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic raw hT normal.continuous normal.unit t ht
    exact ⟨fun k=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj k),(harm w hw).2,(reg w hw).2⟩
  have target:∀ᶠ z in 𝓝[≠](0:ℂ),z∈E.coord.target:=by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have nil:=target.mono (fun z hz=>immersionComplexCoefficient_null (harmonic_immersion_chart_maximal charts he z hz).2.1)
  obtain ⟨d,dp,deep⟩:=Metric.mem_nhdsWithin_iff.mp (nz.and target)
  have data(z:ℂ)(h:0<‖z‖ ∧ ‖z‖<d):nullHorizontalMinus (P z)≠0 ∧ z∈E.coord.target:=
    deep ⟨mem_ball_zero_iff.mpr h.2,norm_pos_iff.mp h.1⟩
  have analytic:AnalyticOnNhd ℂ (fun z=>nullGauss (P z)) {z:ℂ|0<‖z‖ ∧ ‖z‖<d}:=by
    intro z hz
    have pc(k:Fin 3):AnalyticAt ℂ (fun w=>P w k) z:=
      scalarComplexCoefficient_analyticAt ((harmonic_immersion_chart_maximal charts he z (data z hz).2).1 k)
    exact (pc 2).div ((pc 0).sub (analyticAt_const.mul (pc 1))) (data z hz).1
  by_contra no
  have bad:=Filter.not_eventually.mp no
  let B:=2/(1-c)+1
  have bound:∃ᶠ i in l,∀z∈frontier (U i),‖nullGauss (P z)‖≤B:=by
    apply (bad.and_eventually (sh d dp)).mono
    intro i h z hz
    have zpos:0<‖z‖:=norm_pos_iff.mpr (fun e=>hz.2 ((op i).interior_eq.symm ▸ (e ▸ owns i)))
    have zd:‖z‖<d:=mem_ball_zero_iff.mp (h.2 (frontier_subset_closure hz))
    let n:=N (E.coord.symm z:E3)
    have low:n 2≤c:=le_of_not_gt (fun hi=>h.1 ⟨z,hz,hi⟩)
    have gn:stereoGauss n=nullGauss (P z):=(paper_maximal_chart_weierstrass raw hT normal.continuous normal.unit E.coord he z (data z ⟨zpos,zd⟩).2).2
    have north:n≠e3:=by intro eq; rw [eq] at low; norm_num [e3,coordinateToEuclidean] at low; linarith
    have sq:=stereoGauss_norm_sq (normal.unit _ (E.coord.symm z).property) north
    rw [gn] at sq
    have est:‖nullGauss (P z)‖^2≤2/(1-c):=by
      rw [sq]
      exact (div_le_div_of_nonneg_right (by linarith : 1+n 2≤2) (sub_pos.mpr (low.trans_lt cp)).le).trans
        (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr cp) (by linarith))
    dsimp [B]
    nlinarith [sq_nonneg (‖nullGauss (P z)‖-1/2)]
  have mQ:=(a_holomorphic_puncture_bounded_on_cofinal_shrinking_separating_boundaries_has_a_bounded_meromorphic_extension dp _ analytic U op owns sh B bound).2
  have all:=meromorphic_horizontal_minus_and_gauss_ratio_of_a_nonzero_meromorphic_null_frame_force_all_cartesian_differentials P nil mL nz mQ
  obtain ⟨j,_,_,essential,_⟩:=at_least_two_different_cartesian_height_differentials_of_any_original_filled_end_are_essential raw normal hT E he
  exact essential (all j)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonvanishing_meromorphic_horizontal_minus_of_an_actual_unmarked_end_forces_north_pole_samples_on_every_late_separating_material_boundary
