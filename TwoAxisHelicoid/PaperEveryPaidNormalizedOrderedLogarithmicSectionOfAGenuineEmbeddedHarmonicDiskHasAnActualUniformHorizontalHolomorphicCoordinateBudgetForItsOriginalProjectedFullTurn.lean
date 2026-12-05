import TwoAxisHelicoid.PaperAnOrderedLogarithmicSectionInAnyActualEmbeddedHarmonicDiskHasOneGlobalHorizontalComponentWithTheExactQuadraticSlopeLawIndependentlyOfItsAffineHeightOrigin
import TwoAxisHelicoid.PaperOneArbitraryGenuineLogarithmicGraphWithItsActualFullTurnSeparationPaysTheSharpRelativeHorizontalCostOnADeepSignedDomainFromOnlyNormalizedMinimalGraphJets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem an_ordered_sublinear_logarithmic_graph_on_any_embedded_harmonic_disk_has_a_true_global_holomorphic_horizontal_coordinate_and_pays_its_relative_turn_budget_from_the_actual_minimal_jets
    {n:E3}(unit:‖n‖=1)(Λ:Set E3)
    {L R k ε K X:ℝ}(kp:0≤K)(lp:0<L)(rp:0<R)(kn:k≠0)(period:Complex.exp ((k:ℂ)*I)=1)(V E:ℂ→E3)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>V (w:ℂ)))
    (ran:range (fun w:complexUnitDisk=>V (w:ℂ))=Λ)
    (geo:∀w∈complexUnitDisk,HarmonicAt V w ∧ (inner ℝ (fderiv ℝ V w 1) (fderiv ℝ V w I)=0 ∧ ‖fderiv ℝ V w 1‖=‖fderiv ℝ V w I‖) ∧ Injective (fderiv ℝ V w)):
    let P:=concentrationPlaneProjection unit
    let U:=primarySignedAngularDomain L k
    let h(z:ℂ):=inner ℝ (E z) n
    let g(z:ℂ):=h z/R
    let p:=materialCartesianSlopeOfLogHeight h R
    ContinuousOn E U → (∀z∈U,E z∈Λ ∧ P (E z)=materialHorizontalLogProjection R z ∧ h z∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8))) →
    CMLogSeparationPair (fun z=>g (z+k • I)) g U → CMLogSeparationPair (fun _=>0) g U →
    (∀a∈({fun z=>g (z+k • I),g}:Set (ℂ→ℝ)),∀z∈U,X<z.re → ContDiffAt ℝ ∞ a z ∧ coordinateMeanCurvature (logarithmicGraph a) z=0 ∧ ∀d:ℂ,|fderiv ℝ a z d|≤K*a z*‖d‖) →
    ∃(W:ℂ→ℂ)(U₀:E3→ℂ)(Q:ℝ),1≤Q ∧ ∃(b:ℂ)(η C:ℝ),0<η ∧ 0<C ∧ η≤1/8 ∧ 128*C*η^2≤1 ∧ AnalyticOnNhd ℂ W complexUnitDisk ∧
      ((∀w∈complexUnitDisk,W w=P (V w)-U₀ (V w)) ∨ ∀w∈complexUnitDisk,starRingEnd ℂ (W w)=P (V w)-U₀ (V w)) ∧
      ∀z∈primarySignedAngularDomain Q k,z∈U ∧ ContDiffAt ℝ ∞ E z ∧ DifferentiableAt ℝ h z ∧ ‖p z‖≤η ∧ ‖b-U₀ (E z)‖≤‖materialHorizontalLogProjection R z‖/16 ∧
      DifferentiableAt ℝ (U₀∘E) z ∧ (∀v,fderiv ℝ (U₀∘E) z v=horizontalGraphConjugateError (p z) (v*materialHorizontalLogProjection R z)) ∧
      h (z+k • I)<h z ∧ ‖U₀ (E (z+k • I))-U₀ (E z)‖≤8*η*C*(h z-h (z+k • I)):=by
  intro P U h g p ce all pair zero jet
  obtain ⟨τ,sg,tk⟩:∃τ:ℝ,(τ=1 ∨ τ= -1) ∧ 0<τ/k:=by
    rcases lt_or_gt_of_ne kn with h|h
    · exact ⟨-1,Or.inr rfl,div_pos_of_neg_of_neg (by norm_num) h⟩
    · exact ⟨1,Or.inl rfl,div_pos zero_lt_one h⟩
  obtain ⟨S,s1,A,B,α,β,F,aa,ab,decomp,_,_,orient,field⟩:=any_embedded_harmonic_disk_with_a_true_logarithmic_graph_of_smooth_relative_height_has_a_single_global_horizontal_component_with_the_exact_signed_domain_correction_law (X:=X) unit Λ lp rp sg tk V E emb ran geo ce (fun z hz=>⟨(all z hz).1,(all z hz).2.1⟩) (fun z hz zx=>(jet g (by simp) z hz zx).1)
  obtain ⟨C,cp,small⟩:=the_actual_normalized_minimal_graph_equations_and_relative_height_gradient_of_two_ordered_turns_pay_uniform_arbitrarily_small_slope_and_horizontal_turn_costs_for_the_signed_domain (X:=X) kp lp (zero_lt_one.trans_le s1) rp sg tk period h (F∘E) (fun z hz=>(all z hz).2.2.2) pair zero jet (fun z hz=>⟨(field z hz).2.2.2.1,(field z hz).2.2.2.2⟩)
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
#print axioms TwoAxisHelicoid.Paper.an_ordered_sublinear_logarithmic_graph_on_any_embedded_harmonic_disk_has_a_true_global_holomorphic_horizontal_coordinate_and_pays_its_relative_turn_budget_from_the_actual_minimal_jets

