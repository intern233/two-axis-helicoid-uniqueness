import TwoAxisHelicoid.PaperOnEveryPrescribedSublinearGenuinePhysicalSpiralTheTrueHorizontalCorrectionCanBeMadeArbitrarilySmallRelativeToRadiusAndItsTurnErrorArbitrarilySmallRelativeToTheActualTurnHeight
import TwoAxisHelicoid.PaperOnEveryActualSublinearSpiralOfAnEmbeddedHarmonicDiskOnePrescribedGlobalHorizontalComponentSatisfiesItsExactCartesianSlopeCorrectionLawOnAnEntireDeepSignedDomain
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem a_true_ordered_sublinear_spiral_of_an_embedded_harmonic_disk_has_a_global_holomorphic_horizontal_coordinate_and_a_single_deep_region_paying_any_prescribed_small_slope_and_relative_turn_budget
    {s:PaperSurface}{o:s.carrier}{a₀:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a₀){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {x:E3}(xr:x∈D.L\D.P)(nf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n))
    {L R k ε:ℝ}(lp:0<L)(rp:0<R)(ep:0<ε)(kn:k≠0)(period:Complex.exp ((k:ℂ)*I)=1)(V E:ℂ→E3)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>V (w:ℂ)))
    (ran:range (fun w:complexUnitDisk=>V (w:ℂ))=D.atlas.leaf x)
    (geo:∀w∈complexUnitDisk,HarmonicAt V w ∧ (inner ℝ (fderiv ℝ V w 1) (fderiv ℝ V w I)=0 ∧ ‖fderiv ℝ V w 1‖=‖fderiv ℝ V w I‖) ∧ Injective (fderiv ℝ V w)):
    let P:=concentrationPlaneProjection flat.1
    let U:=primarySignedAngularDomain L k
    let h(z:ℂ):=inner ℝ (E z) n
    let g(z:ℂ):=h z/R
    let p:=materialCartesianSlopeOfLogHeight h R
    ContinuousOn E U → (∀z∈U,E z∈D.atlas.leaf x ∧ P (E z)=materialHorizontalLogProjection R z ∧ h z∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8))) →
    CMLogSeparationPair (fun z=>g (z+k • I)) g U → CMLogSeparationPair (fun _=>0) g U →
    ∃(W:ℂ→ℂ)(U₀:E3→ℂ)(Q:ℝ),1≤Q ∧ ∃(b:ℂ)(η C:ℝ),0<η ∧ 0<C ∧ η≤1/8 ∧ 128*C*η^2≤1 ∧ AnalyticOnNhd ℂ W complexUnitDisk ∧
      ((∀w∈complexUnitDisk,W w=P (V w)-U₀ (V w)) ∨ ∀w∈complexUnitDisk,starRingEnd ℂ (W w)=P (V w)-U₀ (V w)) ∧
      ∀z∈primarySignedAngularDomain Q k,z∈U ∧ ContDiffAt ℝ ∞ E z ∧ DifferentiableAt ℝ h z ∧ ‖p z‖≤η ∧ ‖b-U₀ (E z)‖≤‖materialHorizontalLogProjection R z‖/16 ∧
      DifferentiableAt ℝ (U₀∘E) z ∧ (∀v,fderiv ℝ (U₀∘E) z v=horizontalGraphConjugateError (p z) (v*materialHorizontalLogProjection R z)) ∧
      h (z+k • I)<h z ∧ ‖U₀ (E (z+k • I))-U₀ (E z)‖≤8*η*C*(h z-h (z+k • I)):=by
  intro P U h g p ce all pair zero
  obtain ⟨τ,sg,tk⟩:∃τ:ℝ,(τ=1 ∨ τ= -1) ∧ 0<τ/k:=by
    rcases lt_or_gt_of_ne kn with h|h
    · exact ⟨-1,Or.inr rfl,div_pos_of_neg_of_neg (by norm_num) h⟩
    · exact ⟨1,Or.inl rfl,div_pos zero_lt_one h⟩
  obtain ⟨S,s1,A,B,α,β,F,aa,ab,decomp,_,_,orient,field⟩:=on_any_true_primary_sublinear_spiral_of_a_given_embedded_harmonic_disk_one_fixed_global_horizontal_component_satisfies_its_exact_quadratic_slope_correction_law_throughout_a_deep_signed_domain D flat normal xr nf lp rp ep sg tk V E emb ran geo ce all
  obtain ⟨C,cp,small⟩:=for_any_chosen_physical_spiral_with_the_true_horizontal_differential_its_slope_and_normalized_horizontal_error_can_be_made_uniformly_small_and_the_turn_displacement_is_relative_to_the_actual_turn_height_gap D flat normal xr nf lp (zero_lt_one.trans_le s1) rp ep sg tk period E F ce all pair zero (fun z hz=>⟨(field z hz).2.2.2.1,(field z hz).2.2.2.2⟩)
  let η:ℝ:=min (1/8) (1/(128*C+1))
  have ηp:0<η:=lt_min (by norm_num) (by positivity)
  have η8:η≤1/8:=min_le_left _ _
  have η1:η≤1:=η8.trans (by norm_num)
  have pay:128*C*η^2≤1:=by
    have e:η*(128*C+1)≤1:=(le_div_iff₀ (by positivity : 0<128*C+1)).mp (min_le_right _ _)
    calc
      128*C*η^2≤128*C*η:=mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg ηp.le (sub_nonneg.mpr η1)]) (by positivity)
      _≤1:=by nlinarith only [e,ηp]
  obtain ⟨Q,q1,b,paid⟩:=small η ηp η1
  have choice:∃W:ℂ→ℂ,AnalyticOnNhd ℂ W complexUnitDisk ∧ ((∀w∈complexUnitDisk,W w=P (V w)-F (V w)) ∨ ∀w∈complexUnitDisk,starRingEnd ℂ (W w)=P (V w)-F (V w)):=by
    rcases orient with left|right
    · refine ⟨B,ab,Or.inr ?_⟩
      intro w hw
      obtain ⟨eqA,_,proj⟩:=decomp w hw
      rw [proj,left,←eqA];abel
    · refine ⟨A,aa,Or.inl ?_⟩
      intro w hw
      obtain ⟨_,eqB,proj⟩:=decomp w hw
      rw [proj,right,eqB];simp
  obtain ⟨W,aw,ori⟩:=choice
  refine ⟨W,F,Q,q1,b,η,C,ηp,cp,η8,pay,aw,ori,?_⟩
  intro z hz
  obtain ⟨zu,zs,sl,bn,tn⟩:=paid z hz
  obtain ⟨_,sm,dh,df,law⟩:=field z zs
  have height:h (z+k • I)<h z:=(div_lt_div_iff_of_pos_right rp).mp (pair.ordered z zu)
  have factor:4*η^2≤1/16:=by nlinarith only [(sq_le_sq₀ ηp.le (by norm_num : 0≤(1/8:ℝ))).mpr η8]
  refine ⟨zu,sm,dh,sl,?_,df,law,height,?_⟩
  · rw [norm_sub_rev]
    exact bn.trans ((mul_le_mul_of_nonneg_right factor (norm_nonneg _)).trans_eq (by ring))
  · rw [norm_sub_rev];exact tn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_ordered_sublinear_spiral_of_an_embedded_harmonic_disk_has_a_global_holomorphic_horizontal_coordinate_and_a_single_deep_region_paying_any_prescribed_small_slope_and_relative_turn_budget
