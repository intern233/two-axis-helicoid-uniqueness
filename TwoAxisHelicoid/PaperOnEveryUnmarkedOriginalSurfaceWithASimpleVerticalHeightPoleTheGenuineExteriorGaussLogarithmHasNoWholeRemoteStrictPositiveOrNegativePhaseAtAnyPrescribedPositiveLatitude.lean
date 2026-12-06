import TwoAxisHelicoid.PaperInAnActualSimpleHeightExteriorChartThinCylinderPathsToHeightZeroAndALinearStrictGaussLatitudeBoundExcludeAllCompleteFarStrictGaussPhasesOfEitherSign
import TwoAxisHelicoid.PaperOnAnUnmarkedOriginalSurfaceAnyGenuineMeromorphicVerticalHeightGivesPhysicalPathsOnItsTrueHorizontalProjectionCylinderToHeightZeroWithinAnyPrescribedCone
import TwoAxisHelicoid.PaperActualCentralInverseChart
import TwoAxisHelicoid.PaperRawQualitativeLogOrder
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Bornology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The argument takes place on the actual original surface. In its genuine
simple height coordinate every strict phase of the physical Gauss logarithm
with a fixed positive finite-boundary latitude has to return to a fixed disk. -/
theorem on_an_unmarked_original_surface_with_a_simple_physical_height_pole_the_actual_exterior_gauss_logarithm_has_no_whole_remote_phase_of_either_sign_at_every_strictly_positive_latitude
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S) :
    letI:=S
    ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    ∀H J:ℂ→ℂ,MeromorphicAt H 0→meromorphicOrderAt H 0=(-1:ℤ)→
    (∀ᶠ z in 𝓝[≠](0:ℂ),(H z).re=Y z 2)→
    (∀ᶠ z in 𝓝[≠](0:ℂ),immersionGaussMap Y z=exp (J z))→
    ∃K:ℂ→ℂ,Tendsto K (cobounded ℂ) (𝓝[≠] 0) ∧ Tendsto H (𝓝[≠] (0:ℂ)) (cobounded ℂ) ∧
       (∀ᶠ z in 𝓝[≠](0:ℂ),K (H z)=z) ∧ (∀ᶠ w in cobounded ℂ,H (K w)=w ∧ AnalyticAt ℂ K w) ∧
       ∀c>0,∃T>0,∀U:Set ℂ,IsOpen U→(∀w∈closure U,T<‖w‖)→(∀w∈frontier U,(J (K w)).re=c)→
       (∀w∈U,c<(J (K w)).re)∨(∀w∈U,(J (K w)).re<c)→U=∅:=by
  let _:=S
  let _:=hS.1
  intro E he Y H J mer ord measured gauss
  obtain ⟨target,_,_,_,_⟩:=raw_annular_horizontal_chart_data raw normal hS E he
  have charts:∀d∈atlas ℂ M,HarmonicImmersionChart (fun x:M=>WithLp.ofLp (x:E3)) d:=by
    intro d hd z hz
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic raw hS normal.continuous normal.unit d hd
    exact ⟨fun i=>(harm z hz).1.comp_CLM (ContinuousLinearMap.proj i),(harm z hz).2,(reg z hz).2⟩
  have ev:∀ᶠ z in 𝓝[≠] (0:ℂ),z∈E.coord.target:=target
  have regular:=ev.mono fun z hz=>harmonic_immersion_chart_maximal charts he z hz
  have e:=genuine_exterior_normalized_height_chart (Y:=Y) (d:=0) mer ord
    (measured.mono fun z eq=>by simpa only [add_zero] using eq.symm) regular 0
  simp only [zero_div,ofReal_zero,mul_zero,sub_zero] at e
  obtain ⟨K,ht,kt,left,right⟩:=e
  refine ⟨K,kt,ht,left,right.mono (fun _ hw=>⟨hw.1,hw.2.1⟩),?_⟩
  intro c cp
  have neg:meromorphicOrderAt H 0<0:=by rw [ord];decide
  obtain ⟨P,pcont,psize,paths⟩:=every_genuine_meromorphic_vertical_height_on_an_unmarked_original_surface_has_actual_far_horizontal_cylinder_paths_to_zero_height_in_every_prescribed_cone raw normal E H mer neg measured
  let j:=E.coord.symm ∘ K
  let F:=H ∘ E.coord
  let h:=fun p:M=>(p:E3) 2
  let X:=Y ∘ K
  let u:=fun w:ℂ=>(J (K w)).re
  have src:∀ᶠ p:M in cocompact M,p∈E.coord.source:=mem_cocompact.mpr ⟨_,E.compact_core,by simp⟩
  have zero:Tendsto E.coord (cocompact M) (𝓝[≠] (0:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨E.to_zero,src.mono fun _ hp=>E.coord_ne_zero hp⟩
  have back(T:ℝ):∃B:ℝ,∀p:M,B<‖P p‖→ ContinuousAt F p ∧ (F p).re=h p ∧ j (F p)=p ∧ T<‖F p‖:=by
    have all:∀ᶠ p:M in cocompact M,ContinuousAt F p ∧ (F p).re=h p ∧ j (F p)=p ∧ T<‖F p‖:=by
      filter_upwards [src,zero.eventually mer.eventually_analyticAt,zero.eventually measured,zero.eventually left,
         (tendsto_norm_cobounded_atTop.comp (ht.comp zero)).eventually_gt_atTop T] with q mem hol hq inv far
      refine ⟨hol.continuousAt.comp (E.coord.continuousAt mem),?_,?_,far⟩
      · simpa only [F,h,Y,Function.comp_apply,E.coord.left_inv mem] using hq
      · simp only [j,F,Function.comp_apply,inv,E.coord.left_inv mem]
    obtain ⟨L,lc,out⟩:=mem_cocompact.mp all
    obtain ⟨B,bd⟩:=lc.exists_bound_of_continuousOn pcont.continuousOn
    exact ⟨B,fun p far=>out (fun inside=>far.not_ge (bd p inside))⟩
  have geom:∀ᶠ w in cobounded ℂ,(∀i,HarmonicAt (fun v=>X v i) w) ∧ ConformalCoordinateDerivatives X w ∧
      ((fun v=>X v 2)=ᶠ[𝓝 w] fun v=>v.re+(0:ℝ)) ∧ F (j w)=w ∧ X w 2=h (j w) ∧
      centralHorizontalSquare X w=‖P (j w)‖^2 ∧ u w=Real.log ‖immersionGaussMap X w‖:=by
    filter_upwards [right,kt.eventually target,kt.eventually gauss] with w r t g
    refine ⟨r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.2.1,?_,rfl,?_,?_⟩
    · simpa only [F,j,Function.comp_apply,E.coord.right_inv t] using r.1
    · simpa only [X,Y,j,Function.comp_apply,centralHorizontalSquare,←sq] using (psize (j w)).2.symm
    · change (J (K w)).re=Real.log ‖immersionGaussMap (Y ∘ K) w‖
      rw [r.2.2.2.2.2.2.2.1,g,norm_exp,Real.log_exp]
  have latitude:∃δ>0,∀ᶠ w in cobounded ℂ,u w=c→δ*‖P (j w)‖≤|h (j w)| ∧ 0< |h (j w)|:=by
    obtain ⟨ν,strict,level⟩:=a_fixed_strictly_positive_logarithmic_gauss_modulus_selects_one_signed_physical_normal_latitude_strictly_between_the_true_poles c cp
    obtain ⟨δ,dp,R,rp,est⟩:=on_every_actual_end_where_a_complex_vertical_height_has_a_pole_its_absolute_real_height_grows_linearly_on_each_prescribed_strict_gauss_latitude raw normal E H mer neg measured ν strict
    obtain ⟨s,hs⟩:=raw
    have cl:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
    have esc:Tendsto (fun w=>‖(j w:E3)‖) (cobounded ℂ) atTop:=
      tendsto_norm_cocompact_atTop.comp ((isProperMap_iff_tendsto_cocompact.mp cl.isClosedEmbedding_subtypeVal.isProperMap).2.comp (E.from_zero.comp kt))
    refine ⟨δ,dp,?_⟩
    filter_upwards [esc.eventually_gt_atTop R,kt.eventually target,kt.eventually gauss] with w far mem eq same
    have stereo:stereoGauss (N (j w:E3))=immersionGaussMap Y (K w):=
      (paper_maximal_chart_weierstrass ⟨s,hs⟩ hS normal.continuous normal.unit E.coord he (K w) mem).2
    have sel:=level (N (j w:E3)) (normal.unit _ (j w).property) (by rw [stereo,eq,norm_exp,Real.log_exp];exact same)
    have low:=est (j w) far.le sel
    exact ⟨(mul_le_mul_of_nonneg_left (psize (j w)).1 dp.le).trans low,(mul_pos dp (rp.trans far)).trans_le low⟩
  exact in_a_true_simple_height_exterior_chart_all_far_strict_gauss_phases_of_either_sign_are_excluded_by_thin_physical_cylinder_paths_to_height_zero j F P h X u c geom back latitude paths
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_an_unmarked_original_surface_with_a_simple_physical_height_pole_the_actual_exterior_gauss_logarithm_has_no_whole_remote_phase_of_either_sign_at_every_strictly_positive_latitude
