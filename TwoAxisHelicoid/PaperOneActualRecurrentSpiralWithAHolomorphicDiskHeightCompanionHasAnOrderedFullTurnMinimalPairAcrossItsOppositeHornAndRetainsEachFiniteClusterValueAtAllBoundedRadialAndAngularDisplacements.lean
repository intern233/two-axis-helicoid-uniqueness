import TwoAxisHelicoid.PaperEverySpecifiedGenuineStrictlyDescendingSquareRootExteriorLogarithmicSpiralHasASingleContinuousPhysicalContinuationAcrossTheWholeQuadrantAndAnOppositeQuadraticHornWithStrictFullTurnSeparation
import TwoAxisHelicoid.PaperAnyTwoStrictlyOrderedShallowPhysicalSectionsInLogarithmicPlaneCoordinatesOnAnArbitraryOpenSetGiveAnActualSmallSlopeMinimalSeparationPairWithNoCurvatureOrPDEInputs
import TwoAxisHelicoid.PaperSomeSingleGenuineExteriorLogarithmicSpiralOfEveryPositivePrimaryGapLeafHasAWholeIntervalOfDistinctRecurrentGlobalConjugateValuesAtItsExactNumberedFullTurns
import TwoAxisHelicoid.PaperOnAnyPrescribedPhysicalLogarithmicQuadrantWhoseOwnerIsAGenuineEmbeddedHarmonicDiskTheCompanionHeightsAlongBoundedDisplacementsOfDescendingFullTurnsDifferByVanishingErrors
set_option maxHeartbeats 1400000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem one_true_exterior_spiral_simultaneously_has_a_genuine_ordered_minimal_full_turn_pair_on_its_two_sided_continuation_and_an_interval_of_physical_companion_cluster_values_under_all_bounded_radial_and_phase_displacements
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    let Λ:=D.atlas.leaf x
    ∃(V:ℂ→E3)(f:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun w:complexUnitDisk=>V (w:ℂ)) ∧ range (fun w:complexUnitDisk=>V (w:ℂ))=Λ ∧
      (∀w∈complexUnitDisk,HarmonicAt V w ∧ (inner ℝ (fderiv ℝ V w 1) (fderiv ℝ V w I)=0 ∧ ‖fderiv ℝ V w 1‖=‖fderiv ℝ V w I‖) ∧ Injective (fderiv ℝ V w)) ∧
      AnalyticOnNhd ℂ f complexUnitDisk ∧ (∀w∈complexUnitDisk,(f w).re=H (V w) ∧ (f w).im=φ (V w)) ∧ ContinuousOn φ Λ ∧
    ∀T:ℝ,∀ε>0,∃L≥(1:ℝ),∃R>max T 0,∃k:ℝ,|k|=2*Real.pi ∧ ∃Y:C(ℂ,E3),∃E:ℂ→E3,∃C>0,
    let U:=primarySignedAngularDomain L k
    let m(i:ℕ):=Y ⟨0,k*(i:ℝ)⟩
    let g(z:ℂ):=H (E z)/R
    (∀z,Y z∈Λ) ∧ StrictAnti (H ∘ m) ∧ Tendsto (H ∘ m) atTop (𝓝 0) ∧
    (∀z:ℂ,0≤z.re → 0≤z.im/k → P (Y z)=Complex.exp z*(R:ℂ) ∧
       0<H (Y (z+k • I)) ∧ H (Y (z+k • I))<H (Y z) ∧ H (Y z)<ε*R*Real.exp (z.re/2) ∧
       H (Y z)≤C*Real.exp (z.re/2)*H (m ⌊z.im/k⌋₊)) ∧
    ContinuousOn E U ∧ (∀z∈U,E z∈Λ ∧ P (E z)=Complex.exp z*(R:ℂ) ∧
       H (E z)∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8)) ∧ (0≤z.im/k → E z=Y z)) ∧
    CMLogSeparationPair (fun z=>g (z+k • I)) g U ∧ CMLogSeparationPair (fun _=>0) g U ∧
    ∃b r:ℝ,0<r ∧ ∀v∈ball b r,∃j:ℕ→ℕ,StrictMono j ∧ Tendsto (fun i=>φ (m (j i))) atTop (𝓝 v) ∧
       ∀{S:ℝ}(u t:ℕ→ℝ),(∀l,0<u l ∧ u l≤S ∧ t l∈Icc (0:ℝ) 1) →
         Tendsto (fun i=>φ (Y ⟨u (j i),k*((j i:ℝ)+t (j i))⟩)) atTop (𝓝 v):=by
  intro P H Λ
  have act(q:E3):inner ℝ q n=H q:=real_inner_comm n q
  have nf:=gap _ ⟨xp,le_rfl⟩
  obtain ⟨L,lp,B,bp,d,dp,extend⟩:=any_prescribed_genuine_descending_exterior_log_spiral_continues_to_the_union_of_its_full_descending_quadrant_and_a_two_sided_quadratic_horn_with_strict_full_turn_separation D flat normal
  obtain ⟨B₁,b₁,d₁,d₁p,pairs⟩:=two_ordered_genuine_shallow_primary_sections_in_exponential_projection_coordinates_form_a_small_slope_logarithmic_minimal_pair_on_their_whole_open_domain D flat normal
  obtain ⟨B₂,b₂,d₂,d₂p,drift⟩:=the_prescribed_global_physical_conjugate_on_any_true_low_exterior_spiral_differs_by_a_vanishing_term_on_all_bounded_displacements_of_its_descending_turn_marks D flat normal
  obtain ⟨V,f,φ,emb,ran,geo,an,rep,cφ,initial⟩:=each_fixed_primary_gap_leaf_has_a_genuine_ordered_exterior_log_spiral_retaining_on_its_exact_full_turn_marks_a_nonempty_interval_of_cluster_values_of_its_global_harmonic_conjugate D flat normal ws nz wh xr xp gap
  refine ⟨V,f,φ,emb,ran,geo,an,rep,cφ,?_⟩
  intro T ε ep
  let δ:=min (min ε d) (min d₁ d₂)/2
  have mp:0< min (min ε d) (min d₁ d₂):=lt_min (lt_min ep dp) (lt_min d₁p d₂p)
  have δp:0<δ:=half_pos mp
  have ls:δ< min (min ε d) (min d₁ d₂):=half_lt_self mp
  have de:=ls.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have dd:=ls.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have da:=ls.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have db:=ls.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R,far,k,ak,Y,C,cp,land,anti,null,graph,cl⟩:=initial (max (max T B) (max B₁ B₂)) δ δp
  have rp:0<R:=(le_max_right _ _).trans_lt far
  have br:B<R:=((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt far
  have br₁:B₁<R:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt far
  have br₂:B₂<R:=((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt far
  have kn:k≠0:=by intro e;rw [e,abs_zero] at ak;linarith only [ak,Real.pi_pos]
  have per:Complex.exp ((k:ℂ)*I)=1:=by
    rcases le_or_gt 0 k with pos|neg
    · rw [abs_of_nonneg pos] at ak
      rw [ak];push_cast;exact Complex.exp_two_pi_mul_I
    · rw [abs_of_neg neg] at ak
      have eq:k= -(2*Real.pi):=by linarith
      rw [eq];push_cast;rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  obtain ⟨E,ce,ef⟩:=extend x xr nf br ⟨δp,dd⟩ kn per Y land (by
    intro z zr zi
    obtain ⟨p,a,b,c,_⟩:=graph z zr zi
    simpa only [act] using And.intro p (And.intro a (And.intro b c.le)))
  let U:=primarySignedAngularDomain L k
  let shift(z:ℂ):=z+k • I
  have inside:MapsTo shift U U:=fun _ hz=>primarySignedAngularDomain_turn kn hz
  have cs:Continuous shift:=continuous_id.add continuous_const
  have widen(q:ℝ):δ*R*Real.exp q≤ε*R*Real.exp q:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right de rp.le) (Real.exp_pos _).le
  have pj(z:ℂ)(hz:z∈U):E z∈Λ ∧ P (E z)=Complex.exp z*(R:ℂ) ∧ B₁<‖P (E z)‖ ∧ inner ℝ (E z) n∈Ioo (0:ℝ) (d₁*‖P (E z)‖):=by
    obtain ⟨land,p,lo,_,_⟩:=ef z hz
    have zr:0≤z.re:=by have s:=primarySignedAngularDomain_real hz;linarith
    have nr:‖P (E z)‖=Real.exp z.re*R:=by rw [p,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le]
    refine ⟨land,p,nr ▸ br₁.trans_le (le_mul_of_one_le_left rp.le (Real.one_le_exp zr)),lo.1,lo.2.trans_lt ?_⟩
    rw [nr]
    calc
      δ*R*Real.exp (5*z.re/8) ≤ δ*R*Real.exp z.re:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg δp.le rp.le)
      _=δ*(Real.exp z.re*R):=by ring
      _< _:=mul_lt_mul_of_pos_right da (mul_pos (Real.exp_pos _) rp)
  have both:=pairs x xr nf rp (primarySignedAngularDomain_open L k) (E ∘ shift) E (ce.comp cs.continuousOn inside) ce (by
    intro A mem z hz
    rcases Set.mem_insert_iff.mp mem with e|e
    · rw [e];obtain ⟨m,pr,br,low⟩:=pj _ (inside hz)
      have e':Complex.exp (shift z)=Complex.exp z:=by simp only [shift,Complex.exp_add,Complex.real_smul,per,mul_one]
      exact ⟨m,pr.trans (by rw [e']),br,low⟩
    · rw [Set.mem_singleton_iff.mp e];exact pj z hz) (fun z hz=>(ef z hz).2.2.2.2)
  refine ⟨L,lp,R,max_lt (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt far) rp,k,ak,Y,E,C,cp,?_⟩
  intro U' m g
  refine ⟨land,anti,null,?_,ce,?_,?_,?_,?_⟩
  · intro z a b
    obtain ⟨p,s,t,c,j⟩:=graph z a b
    exact ⟨p,s,t,c.trans_le (widen _),j⟩
  · intro z hz
    obtain ⟨m,p,ht,eq,_⟩:=ef z hz
    change inner ℝ (E z) n∈Ioc (0:ℝ) (δ*R*Real.exp (5*z.re/8)) at ht
    rw [act] at ht
    exact ⟨m,p,⟨ht.1,ht.2.trans (widen _)⟩,eq⟩
  · simpa only [Function.comp_apply,act] using both.1
  · simpa only [Function.comp_apply,act] using both.2
  obtain ⟨b,r,rp',hit⟩:=cl
  refine ⟨b,r,rp',?_⟩
  intro v hv
  obtain ⟨j,ji,lim⟩:=hit v hv
  refine ⟨j,ji,lim,?_⟩
  intro S u t bounds
  have pos(i:ℕ):0≤H (m i):=by
    have zi:0≤(⟨0,k*(i:ℝ)⟩:ℂ).im/k:=by change 0≤k*(i:ℝ)/k;rw [mul_div_cancel_left₀ _ kn];exact i.cast_nonneg
    have q:=graph (⟨0,k*(i:ℝ)⟩:ℂ) le_rfl zi
    exact (q.2.1.trans q.2.2.1).le
  have ev:=drift x xr (by simpa only [act] using nf) V f φ emb ran geo an rep cφ br₂ δp db kn cp.le Y land anti.antitone pos null (by
    intro z a b
    obtain ⟨p,ps,lt,ht,hi⟩:=graph z a.le b.le
    exact ⟨p,ps.trans lt,ht,hi⟩) u t bounds
  have sum:=(ev.comp ji.tendsto_atTop).add lim
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using sum
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_true_exterior_spiral_simultaneously_has_a_genuine_ordered_minimal_full_turn_pair_on_its_two_sided_continuation_and_an_interval_of_physical_companion_cluster_values_under_all_bounded_radial_and_phase_displacements
