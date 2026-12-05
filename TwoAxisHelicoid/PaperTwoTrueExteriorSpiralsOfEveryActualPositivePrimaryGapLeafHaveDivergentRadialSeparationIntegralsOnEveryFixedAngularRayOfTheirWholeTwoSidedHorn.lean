import TwoAxisHelicoid.PaperTheTwoActualInterleavedExteriorSpiralsOfOnePrimaryGapLeafExtendAsStrictlyOrderedRealSectionsOnAWholeTwoSidedQuadraticAngularHorn
import TwoAxisHelicoid.PaperAnyActualShallowSectionOnAnOpenLogarithmicDomainHasAnalyticNormalizedHeightSolvingThePhysicalMinimalEquationWithFirstDerivativeBoundedByItsHeight
import TwoAxisHelicoid.PaperTheRadialSeparationIntegralOfAnyTwoStrictlyOrderedPhysicalMinimalHeightGraphsOnATwoSidedQuadraticAngularHornDivergesOnEveryFiniteAngularRay
set_option maxHeartbeats 1250000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Interval
theorem every_actual_positive_primary_gap_leaf_has_two_true_strictly_ordered_exterior_sheets_whose_radial_separation_integral_diverges_to_infinity_on_every_fixed_angular_ray
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b)(T:ℝ){ε:ℝ}(ep:0<ε):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃L≥(1:ℝ),∃R>max T 0,∃k:ℝ,|k|=2*Real.pi ∧ ∃Y Z:C(ℂ,E3),∃F G:ℂ→E3,
    (∀z,Y z∈D.atlas.leaf x ∧ Z z∈D.atlas.leaf x) ∧
    (∀z:ℂ,0≤z.re → 0≤z.im/k → P (Y z)=Complex.exp z*(R:ℂ) ∧ P (Z z)=Complex.exp z*(R:ℂ) ∧
      0<h (Y (z+(k:ℂ)*I)) ∧ h (Y (z+(k:ℂ)*I))<h (Z z) ∧ h (Z z)<h (Y z) ∧ h (Y z)<ε*R*Real.exp (z.re/2)) ∧
    ContinuousOn F (primaryQuadraticAngularHorn L) ∧ ContinuousOn G (primaryQuadraticAngularHorn L) ∧
    (∀z∈primaryQuadraticAngularHorn L,F z∈D.atlas.leaf x ∧ G z∈D.atlas.leaf x ∧
      P (F z)=Complex.exp z*(R:ℂ) ∧ P (G z)=Complex.exp z*(R:ℂ) ∧
      0<h (G z) ∧ h (G z)<h (F z) ∧ h (F z)≤ε*R*Real.exp (5*z.re/8) ∧
      (0≤z.im/k → F z=Y z ∧ G z=Z z)) ∧
    ∀θ:ℝ,∃X≥(2:ℝ),∀x>X,Tendsto (fun r:ℝ=>∫s in (0:ℝ)..r,(h (F ⟨x+s,θ⟩)/R-h (G ⟨x+s,θ⟩)/R)) atTop atTop:=by
  intro P h
  obtain ⟨B,bp,d,dp,K,kp,jet⟩:=every_actual_shallow_section_on_an_open_log_domain_has_analytic_normalized_height_with_zero_graph_mean_curvature_the_polynomial_minimal_equation_and_all_first_derivatives_controlled_by_height D flat normal
  let δ:=min ε (min d (1/(4*K)))/2
  have mpos:0< min ε (min d (1/(4*K))):=lt_min ep (lt_min dp (by positivity))
  have δp:0<δ:=half_pos mpos
  have ds:δ< min ε (min d (1/(4*K))):=half_lt_self mpos
  have de:δ≤ε:=ds.le.trans (min_le_left _ _)
  have dd:δ<d:=ds.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have dk:δ<1/(4*K):=ds.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ks:K*δ≤1/4:=by have q:=(lt_div_iff₀ (by positivity : 0<4*K)).mp dk;nlinarith
  obtain ⟨L,lp,R,far,k,ak,Y,Z,F,G,land,quad,cF,cG,data⟩:=every_actual_positive_primary_gap_leaf_has_two_genuine_strictly_ordered_sheets_over_a_whole_two_sided_quadratic_angular_horn_agreeing_with_its_interleaved_spirals_on_their_common_quadrant D flat normal ws nz wh xr xp gap (max T B) δp
  have rp:0<R:=(le_max_right _ _).trans_lt far
  have br:B<R:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt far
  have widen(q:ℝ):δ*R*Real.exp q≤ε*R*Real.exp q:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right de rp.le) (Real.exp_pos _).le
  refine ⟨L,lp,R,max_lt (((le_max_left _ _).trans (le_max_left _ _)).trans_lt far) rp,k,ak,Y,Z,F,G,land,?_,cF,cG,?_,?_⟩
  · intro z zx zy
    obtain ⟨p,q,a,b,c,l⟩:=quad z zx zy
    exact ⟨p,q,a,b,c,l.trans_le (widen _)⟩
  · intro z hz
    obtain ⟨a,b,c,e,f,g,h,matchQ⟩:=data z hz
    exact ⟨a,b,c,e,f,g,h.trans (widen _),matchQ⟩
  let W:=primaryQuadraticAngularHorn L
  let f(z:ℂ):=h (F z)/R
  let g(z:ℂ):=h (G z)/R
  have field(A:ℂ→E3)(which:A=F ∨ A=G):
      ∀z∈W,ContDiffAt ℝ ∞ (fun t=>h (A t)/R) z ∧ coordinateMeanCurvature (logarithmicGraph (fun t=>h (A t)/R)) z=0 ∧
      ∀b:ℂ,|fderiv ℝ (fun t=>h (A t)/R) z b|≤(K*δ)*Real.exp ((5/8)*z.re)*‖b‖ ∧
        |fderiv ℝ (fun t=>h (A t)/R) z b|≤(Real.exp z.re/4)*‖b‖:=by
    have cA:ContinuousOn A W:=by rcases which with rfl|rfl;exact cF;exact cG
    have hA(z:ℂ)(hz:z∈W):A z∈D.atlas.leaf x ∧ P (A z)=Complex.exp z*(R:ℂ) ∧ 0<h (A z) ∧ h (A z)≤δ*R*Real.exp (5*z.re/8):=by
      obtain ⟨mem₁,mem₂,p₁,p₂,pos,ord,ub,_⟩:=data z hz
      rcases which with rfl|rfl
      · exact ⟨mem₁,p₁,pos.trans ord,ub⟩
      · exact ⟨mem₂,p₂,pos,ord.le.trans ub⟩
    have jets:=jet x xr (gap _ ⟨xp,le_rfl⟩) rp (primaryQuadraticAngularHorn_open L) A cA (by
      intro z hz
      obtain ⟨m,proj,pos,ub⟩:=hA z hz
      have zx:0≤z.re:=by have a:=hz.1;linarith
      have wide:R*Real.exp z.re≤‖A z‖:=by
        apply le_trans _ ((concentrationPlaneProjection_properties flat.1).2.2.1 _)
        rw [proj,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le,mul_comm]
      refine ⟨m,proj,br.trans_le ((le_mul_of_one_le_right rp.le (Real.one_le_exp zx)).trans wide),pos,ub.trans_lt ?_⟩
      calc
        δ*R*Real.exp (5*z.re/8) ≤ δ*(R*Real.exp z.re):=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg δp.le rp.le)
        _ < d*(R*Real.exp z.re):=mul_lt_mul_of_pos_right dd (mul_pos rp (Real.exp_pos _))
        _ ≤ _:=mul_le_mul_of_nonneg_left wide dp.le)
    intro z hz
    obtain ⟨sm,mean,_,grad⟩:=jets z hz
    refine ⟨sm.contDiffAt,mean,?_⟩
    intro b
    have cum:h (A z)/R≤δ*Real.exp ((5/8)*z.re):=by
      apply (div_le_iff₀ rp).mpr
      exact (hA z hz).2.2.2.trans_eq (by rw [show (5/8)*z.re=5*z.re/8 by ring];ring)
    have bd:K*(h (A z)/R)≤(K*δ)*Real.exp ((5/8)*z.re):=(mul_le_mul_of_nonneg_left cum kp.le).trans_eq (mul_assoc _ _ _).symm
    have comp:(K*δ)*Real.exp ((5/8)*z.re)≤Real.exp z.re/4:=by
      have a:=hz.1
      calc
        _≤(1/4)*Real.exp z.re:=mul_le_mul ks (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by norm_num)
        _=_:=by ring
    exact ⟨(grad b).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _)),(grad b).trans (mul_le_mul_of_nonneg_right (bd.trans comp) (norm_nonneg _))⟩
  intro θ
  apply the_radial_integral_of_the_positive_separation_of_two_true_minimal_log_graphs_on_a_full_quadratic_angular_horn_diverges_on_every_fixed_ray_under_sublinear_slope_growth (zero_lt_one.trans_le lp) (mul_nonneg kp.le δp.le) (by norm_num : (5/8:ℝ)<1) f g _ _ θ
  · exact fun z hz=>div_lt_div_of_pos_right (data z hz).2.2.2.2.2.1 rp
  · intro q mem
    rcases Set.mem_insert_iff.mp mem with rfl|one
    · exact field F (Or.inl rfl)
    · obtain rfl:=Set.mem_singleton_iff.mp one
      exact field G (Or.inr rfl)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_positive_primary_gap_leaf_has_two_true_strictly_ordered_exterior_sheets_whose_radial_separation_integral_diverges_to_infinity_on_every_fixed_angular_ray
