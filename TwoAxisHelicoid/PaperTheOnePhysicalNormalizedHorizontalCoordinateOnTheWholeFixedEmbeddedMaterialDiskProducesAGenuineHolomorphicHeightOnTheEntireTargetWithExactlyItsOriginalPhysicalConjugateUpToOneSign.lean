import TwoAxisHelicoid.PaperTheSingleValuedNormalizedHorizontalProjectionOfTheTrueExternalGraphHasOneActualContinuousInverseOnEveryPrescribedTargetRegionWithUnitRoom
import TwoAxisHelicoid.PaperBothOrientationsOfTheActualHolomorphicHorizontalCoordinateAreNoncriticalAtEveryTrueLogarithmicSeedWithCartesianSlopeAtMostOneQuarter
import TwoAxisHelicoid.PaperAContinuousTrueMaterialInverseOfANoncriticalHorizontalHolomorphicCoordinateIsAutomaticallyHolomorphicAndItsConjugatedVersionWorksForTheOppositeOrientation
import TwoAxisHelicoid.PaperEveryTrueMaterialPatchMappingIntoOneEmbeddedHarmonicDiskHasAnActualSingleValuedContinuousDiskParameterOnItsOpenDomainAndEverySmoothSeedLiftsSmoothly
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- For one fixed physical disk, one actual material graph, one global conjugate and one normalized horizontal component, build a genuinely holomorphic height on the entire target. The real height and the original physical conjugate are exact on the actual inverse lifts. Global smoothness of the material patch away from its true domain is unnecessary. -/
theorem a_single_actual_embedded_disk_and_its_global_normalized_horizontal_coordinate_produce_a_genuinely_holomorphic_physical_height_on_the_entire_true_target_with_one_fixed_conjugate_sign
    (Z Y:ℂ→E3)(P:E3→ℂ)(H φ:E3→ℝ)(F W:ℂ→ℂ)(U₀:E3→ℂ)(p:ℂ→ℂ)(b:ℂ){R:ℝ}(rp:0<R)
    (Ω V:Set ℂ)(op:IsOpen Ω)(ov:IsOpen V)(room:∀w∈V,closedBall w 1⊆Ω)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))(geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ Injective (fderiv ℝ Z w))
    (cy:ContinuousOn Y Ω)(land:∀z∈Ω,Y z∈range (fun w:complexUnitDisk=>Z (w:ℂ)))(sm:∀z∈Ω,ContDiffAt ℝ ∞ Y z)
    (af:AnalyticOnNhd ℂ F complexUnitDisk)(aw:AnalyticOnNhd ℂ W complexUnitDisk)
    (hgt:∀w∈complexUnitDisk,(F w).re=H (Z w) ∧ (F w).im=φ (Z w))
    (ori:(∀w∈complexUnitDisk,W w=P (Z w)-U₀ (Z w)) ∨ ∀w∈complexUnitDisk,starRingEnd ℂ (W w)=P (Z w)-U₀ (Z w))
    (proj:∀z∈Ω,P (Y z)=materialHorizontalLogProjection R z)
    (estimate:∀z∈Ω,‖b-U₀ (Y z)‖≤‖materialHorizontalLogProjection R z‖/16 ∧ ‖p z‖≤1/4 ∧ DifferentiableAt ℝ (U₀∘Y) z ∧
      ∀v,fderiv ℝ (U₀∘Y) z v=horizontalGraphConjugateError (p z) (v*materialHorizontalLogProjection R z)):
    let E:=materialHorizontalLogProjection R
    let S:=materialNormalizedLogHorizontalShift (U₀∘Y) b R
    ∃(G L:ℂ→ℂ)(σ:ℝ),(σ=1 ∨ σ= -1) ∧ ContinuousOn G V ∧ AnalyticOnNhd ℂ L V ∧
      (∀w∈V,‖G w-w‖≤1/4 ∧ G w-S (G w)=w ∧ E (G w)-U₀ (Y (G w))+b=E w ∧
        (L w).re=H (Y (G w)) ∧ (L w).im=σ*φ (Y (G w))) ∧
      ∀w∈V,∀x∈closedBall w 1,∀y∈closedBall w 1,‖S x-S y‖≤‖x-y‖/2:=by
  let E:=materialHorizontalLogProjection R
  let U:=U₀∘Y
  let S:=materialNormalizedLogHorizontalShift U b R
  obtain ⟨G,cg,gdata,_,lip⟩:=the_material_normalized_horizontal_log_projection_has_a_unique_actual_continuous_inverse_near_each_target_point_on_the_entire_prescribed_domain U p b rp V (fun w hw z hz=>estimate z (room w hw hz))
  have gm(w:ℂ)(hw:w∈V):G w∈Ω:=by
    apply room w hw
    rw [mem_closedBall,dist_eq_norm]
    linarith [(gdata w hw).2.2.2.1]
  obtain ⟨D,cd,data,smooth⟩:=a_material_patch_on_an_arbitrary_open_domain_has_a_single_actual_continuous_disk_parameter_with_smoothness_at_each_smooth_seed Z Y Ω op emb geo cy land
  let K:=D∘G
  have dk(w:ℂ)(hw:w∈V):K w∈complexUnitDisk:=(data _ (gm w hw)).1
  have ck:ContinuousOn K V:=cd.comp cg gm
  have fval(w:ℂ)(hw:w∈V):(F (K w)).re=H (Y (G w)) ∧ (F (K w)).im=φ (Y (G w)):=by
    have e:Z (K w)=Y (G w):=(data _ (gm w hw)).2
    simpa only [e] using hgt _ (dk w hw)
  let T (w:ℂ):=E w-b
  have atT(w:ℂ):AnalyticAt ℂ T w:=((analyticAt_cexp.mul analyticAt_const).sub analyticAt_const)
  let signed(σ:ℝ)(z:ℂ):ℂ:=if σ=1 then z else starRingEnd ℂ z
  have neq:(-1:ℝ)≠1:=by norm_num
  have branch(σ:ℝ)(ss:σ=1 ∨ σ= -1)(eq:∀w∈complexUnitDisk,signed σ (W w)=P (Z w)-U₀ (Z w)):
      ∃L:ℂ→ℂ,AnalyticOnNhd ℂ L V ∧ ∀w∈V,(L w).re=H (Y (G w)) ∧ (L w).im=σ*φ (Y (G w)):=by
    have global(z:ℂ)(hz:z∈Ω):signed σ (W (D z))+U z=E z:=by
      rw [eq _ (data z hz).1,(data z hz).2,proj _ hz]
      change E z-U z+U z=E z
      ring
    have reg(z:ℂ)(hz:z∈Ω):deriv W (D z)≠0:=by
      have dg: DifferentiableAt ℝ D z:=(smooth z hz (sm z hz)).differentiableAt (by simp)
      obtain ⟨_,q,du,law⟩:=estimate z hz
      apply a_true_quarter_slope_log_surface_horizontal_correction_forces_its_complementary_holomorphic_disk_coordinate_to_be_noncritical_in_either_orientation W D U rp (p z) q (aw _ (data z hz).1) dg du (by simpa only [one_mul] using law 1)
      have g:(fun t=>signed σ (W (D t))+U t)=ᶠ[𝓝 z] E:=by filter_upwards [op.mem_nhds hz] with t ht using global t ht
      rcases ss with yes|no
      · left;simpa only [signed,yes,ite_true] using g
      · right;simpa [signed,no,neq] using g
    have identity(w:ℂ)(hw:w∈V):signed σ (W (K w))=T w:=by
      have gg:=global _ (gm w hw)
      have act:= (gdata w hw).2.1
      change E (G w)-U (G w)+b=E w at act
      change signed σ (W (D (G w)))=E w-b
      linear_combination (norm:=abel) gg+act
    let L(w:ℂ):=signed σ (F (K w))
    refine ⟨L,?_,?_⟩
    · intro w hw
      have lift:(fun y=>signed σ (W (K y)))=ᶠ[𝓝 w] T:=by filter_upwards [ov.mem_nhds hw] with y hy using identity y hy
      have ca:ContinuousAt K w:=(ck w hw).continuousAt (ov.mem_nhds hw)
      have nz:deriv W (K w)≠0:=reg _ (gm w hw)
      rcases ss with yes|no
      · have go:(W∘K)=ᶠ[𝓝 w] T:=by simpa only [signed,yes,ite_true,Function.comp_def] using lift
        have res:=a_continuous_material_branch_lifting_an_actual_holomorphic_horizontal_coordinate_is_holomorphic_at_each_noncritical_seed W K T F (aw _ (dk w hw)) nz ca (atT w) go (af _ (dk w hw))
        simpa only [L,signed,yes,ite_true,Function.comp_def] using res.2
      · have go:(fun y=>starRingEnd ℂ (W (K y)))=ᶠ[𝓝 w] T:=by simpa [signed,no,neq] using lift
        have res:=the_conjugate_of_the_true_height_of_a_continuous_material_branch_is_holomorphic_when_the_global_horizontal_coordinate_has_reversed_orientation W K T F (aw _ (dk w hw)) nz ca (atT w) go (af _ (dk w hw))
        simpa [L,signed,no,neq] using res
    · intro w hw
      rcases ss with yes|no
      · simpa [L,signed,yes] using fval w hw
      · simpa [L,signed,no,neq] using fval w hw
  have choice:∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀w∈complexUnitDisk,signed σ (W w)=P (Z w)-U₀ (Z w):=by
    obtain yes|no:=ori
    · exact ⟨1,Or.inl rfl,by simpa [signed] using yes⟩
    · exact ⟨-1,Or.inr rfl,by simpa [signed,neq] using no⟩
  obtain ⟨σ,ss,eq⟩:=choice
  obtain ⟨L,a,val⟩:=branch σ ss eq
  exact ⟨G,L,σ,ss,cg,a,fun w hw=>⟨(gdata w hw).2.2.2.1,(gdata w hw).1,(gdata w hw).2.1,val w hw⟩,lip⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_actual_embedded_disk_and_its_global_normalized_horizontal_coordinate_produce_a_genuinely_holomorphic_physical_height_on_the_entire_true_target_with_one_fixed_conjugate_sign
