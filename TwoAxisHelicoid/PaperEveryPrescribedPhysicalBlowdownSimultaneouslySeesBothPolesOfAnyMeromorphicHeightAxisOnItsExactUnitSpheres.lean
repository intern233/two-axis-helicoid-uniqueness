import TwoAxisHelicoid.PaperEachPrescribedLargePhysicalSphereSeesEveryEventuallyOmittedNormalOrTheNormalIsHitExactlyCofinally
import TwoAxisHelicoid.PaperTheTwoPolesOfEveryPossibleMeromorphicHeightAxisAreEventuallyOmittedByTheTrueOrientedNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

private theorem choose_level_points_with_the_given_normal_limit
    {M:Type*} [TopologicalSpace M] (r:M→ℝ) (pr:IsProperMap r) (N:M→E3) (cn:Continuous N)
    (R:ℕ→ℝ) (n:E3) (full:∀ ε>0,∀ᶠ i in atTop,∃p:M,r p=R i ∧ dist (N p) n<ε):
    ∃p:ℕ→M,(∀ᶠ i in atTop,r (p i)=R i) ∧ Tendsto (N ∘ p) atTop (𝓝 n) := by
  obtain ⟨_,p0,_,_⟩:=(full 1 zero_lt_one).exists
  have select (i:ℕ):∃p:M,∀ q:M,r q=R i → r p=R i ∧ dist (N p) n≤dist (N q) n:=by
    let level:=r ⁻¹' {R i}
    by_cases hn:level.Nonempty
    · obtain ⟨p,hp,least⟩:=(pr.isCompact_preimage (isCompact_singleton (x:=R i))).exists_isMinOn hn
        (cn.dist continuous_const).continuousOn
      exact ⟨p,fun q hq=>⟨hp,least (show q∈level from hq)⟩⟩
    · exact ⟨p0,fun q hq=>False.elim (hn ⟨q,hq⟩)⟩
  choose p choice using select
  refine ⟨p,?_,Metric.tendsto_nhds.mpr ?_⟩
  · filter_upwards [full 1 zero_lt_one] with i h
    obtain ⟨q,hq,_⟩:=h
    exact (choice i q hq).1
  · intro ε ep
    filter_upwards [full ε ep] with i h
    obtain ⟨q,hq,angle⟩:=h
    exact ((choice i q hq).2).trans_lt angle

/-- Every original choice of scales and center carries two physical
sequences converging to the opposite polar normals of a meromorphic
height direction, on the very same exact unit spheres of that blowdown. -/
theorem every_prescribed_physical_blowdown_simultaneously_sees_both_oriented_poles_of_any_meromorphic_height_axis_on_its_exact_unit_spheres
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S):
    letI:=S
    ∀ E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ n:E3,‖n‖=1 → MeromorphicAt (paperChartDirectionalHeight N E.coord n) 0 →
    ∀ (o:E3) (a:ℕ→ℝ),(∀i,0<a i) → Tendsto a atTop (𝓝 0) →
    ∃p q:ℕ→M,(∀ᶠ i in atTop,‖a i • ((p i:E3)-o)‖=1 ∧ ‖a i • ((q i:E3)-o)‖=1) ∧
      Tendsto (fun i=>N (p i:E3)) atTop (𝓝 n) ∧ Tendsto (fun i=>N (q i:E3)) atTop (𝓝 (-n)) := by
  let _:=S
  let _:=hS.1
  intro E he n unit mer o a pos shrink
  have miss:=both_oriented_normal_poles_of_any_meromorphic_physical_height_direction_are_eventually_omitted raw normal hS E he n unit mer
  obtain ⟨s,hs⟩:=raw
  have cm:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  let r:M→ℝ:=dist o ∘ Subtype.val
  have pr:IsProperMap r:=(isProperMap_dist o).comp cm.isClosedEmbedding_subtypeVal.isProperMap
  have cn:Continuous (fun p:M=>N (p:E3)):=continuousOn_iff_continuous_domRestrict.mp normal.continuous
  have high:Tendsto (fun i=>(a i)⁻¹) atTop atTop:=tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨shrink,.of_forall pos⟩)
  have get (v:E3) (uv:‖v‖=1) (missing:∀ᶠ p:M in cocompact M,N (p:E3)≠v):
      ∃p:ℕ→M,(∀ᶠ i in atTop,r (p i)=(a i)⁻¹) ∧ Tendsto (fun i=>N (p i:E3)) atTop (𝓝 v):=by
    refine choose_level_points_with_the_given_normal_limit r pr _ cn _ v fun ε ep=>?_
    exact high.eventually (any_eventually_omitted_true_normal_is_approached_on_every_sufficiently_large_original_ambient_sphere
      ⟨s,hs⟩ normal hS o v uv missing ε ep)
  obtain ⟨p,hp,lp⟩:=get n unit (miss.mono fun _ h=>h.1)
  obtain ⟨q,hq,lq⟩:=get (-n) (by simpa only [norm_neg] using unit) (miss.mono fun _ h=>h.2)
  have convert (i:ℕ) (p:M) (h:r p=(a i)⁻¹):‖a i • ((p:E3)-o)‖=1:=by
    change dist o (p:E3)=(a i)⁻¹ at h
    rw [dist_comm,dist_eq_norm] at h
    rw [norm_smul,Real.norm_of_nonneg (pos i).le,h,mul_inv_cancel₀ (pos i).ne']
  exact ⟨p,q,(hp.and hq).mono fun i h=>⟨convert i _ h.1,convert i _ h.2⟩,lp,lq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_prescribed_physical_blowdown_simultaneously_sees_both_oriented_poles_of_any_meromorphic_height_axis_on_its_exact_unit_spheres
