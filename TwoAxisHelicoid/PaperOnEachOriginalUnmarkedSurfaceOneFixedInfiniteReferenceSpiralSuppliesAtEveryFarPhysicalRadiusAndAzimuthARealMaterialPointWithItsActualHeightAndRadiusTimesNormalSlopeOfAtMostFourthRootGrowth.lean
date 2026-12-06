import TwoAxisHelicoid.PaperIntegratingThreeQuarterCartesianSlopeDecayOnASingleGenuineRadialMaterialRayGivesAFourthRootBoundForItsActualHeightFromTheTrueInnerHeight
import TwoAxisHelicoid.PaperOnEachActualInfiniteOriginalMaterialSpiralAllFiveInteriorTurnsHaveThreeQuarterPowerAbsoluteCartesianSlopeDecayAndFourthRootGrowthOfTheTrueAngularHeightVelocity
import TwoAxisHelicoid.PaperEveryOriginalUnmarkedEmbeddedMinimalPuncturedTorusHasOneExactFixedPlaneOnWhichItsEntireProperlyEmbeddedOrderedMultiturnSpiralsExtendToInfinityWithAllNormalsAndRadiusWeightedCurvaturesUniformlyFlattening
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace ContDiff
theorem on_every_far_original_vertical_fiber_one_fixed_real_infinite_spiral_supplies_a_material_reference_whose_absolute_physical_height_and_radius_times_physical_normal_slope_grow_by_at_most_the_fourth_root_of_the_unscaled_radius
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let H(p:s.carrier):=inner ℝ (X p) m
    let S(p:s.carrier):=cartesianSlopeFromPhysicalNormal mu (N (X p))
    ∃R₀>0,∃C>0,∀R≥R₀,∀u:unitInterval,∃p:s.carrier,
      P (X p)=R • orientationRay (u.val:OrientationCircle) ∧
      |H p|≤C*Real.exp (Real.log R/4) ∧ R*‖S p‖≤C*Real.exp (Real.log R/4):=by
  intro X P H S
  obtain ⟨W,Wp,absrate⟩:=on_each_actual_ordered_infinite_original_spiral_the_absolute_cartesian_slope_has_three_quarter_power_decay_and_the_canonical_angular_height_has_only_fourth_root_growth_on_all_five_retained_turns
  let k:=2*Real.pi
  have kp:0<k:=by dsimp only [k];positivity
  obtain ⟨n,large⟩:=exists_nat_gt (W/k+4)
  let θ:=(n:ℝ)*k
  let B:=(n:ℝ)+6+W/k
  have wk:(W/k)*k=W:=div_mul_cancel₀ _ kp.ne'
  have bottom:W<θ-2*k:=by dsimp only [θ];nlinarith only [mul_lt_mul_of_pos_right large kp,wk,kp]
  have top:θ+3*k+W<k*B-k:=by dsimp only [θ,B];nlinarith only [wk,kp]
  have b1:1≤B:=by dsimp only [B];linarith only [large,div_nonneg Wp.le kp.le]
  have phase:Complex.exp ((θ:ℂ)*I)=1:=by
    dsimp only [θ,k]
    push_cast
    simpa only [mul_assoc] using Complex.exp_nat_mul_two_pi_mul_I n
  let x₀:=W+1
  let A:=Real.exp x₀
  have xp:W<x₀:=by dsimp only [x₀];linarith
  have xp0:0<x₀:=Wp.trans xp
  have Ap:0<A:=Real.exp_pos _
  have A1:1≤A:=Real.one_le_exp xp0.le
  obtain ⟨η,ηp,spiral⟩:=every_original_surface_with_a_fixed_physically_sampled_limit_plane_has_genuine_properly_embedded_ordered_multiturn_spirals_in_that_same_plane_all_the_way_to_infinity s normal mu fixed B b1
  let ε:=min η (1/16)
  have ep:0<ε:=lt_min ηp (by norm_num)
  have small:ε≤1/16:=min_le_right .. 
  obtain ⟨δ,δp,go⟩:=spiral ε ⟨ep,min_le_left ..⟩ 1 one_pos A A1
  let a:=min 1 δ/2
  have ap:0<a:=div_pos (lt_min one_pos δp) (by norm_num)
  have aδ:a<δ:=by dsimp only [a];linarith only [min_le_right (1:ℝ) δ,δp]
  have a1:a≤1:=by dsimp only [a];linarith only [min_le_left (1:ℝ) δ]
  obtain ⟨F,_,_,geo,ord,far⟩:=go a ⟨ap,aδ⟩
  let Z:=physicalSpiralLogPoint
  let h:=originalInfiniteSpiralLogHeight s F a m
  let p:=materialCartesianSlopeOfLogHeight h 1
  let T:=Icc (0:ℝ) B
  let Y(v:s.carrier):=a • X v
  have marks(r:Ici (1:ℝ))(t:T):P (Y (F (r,t)))=r.val • orientationRay (t.val:OrientationCircle) ∧ (r.val≤A→|inner ℝ (Y (F (r,t))) m|<1) ∧ (‖N (X (F (r,t)))-m‖≤2*ε ∨ ‖N (X (F (r,t)))+m‖≤2*ε):=
    ⟨(geo r t).1,(geo r t).2.2.1,(geo r t).2.2.2.2.2.imp (fun t=>by linarith) (fun t=>by linarith)⟩
  have remote(t:ℝ)(tp:0<t):∃R:ℝ,∀r:Ici (1:ℝ),R<r.val→∀y:T,‖N (X (F (r,y)))-m‖<t ∨ ‖N (X (F (r,y)))+m‖<t:=by
    obtain ⟨R,all⟩:=far t tp
    exact ⟨R,fun r cut y=>(all r cut y).2⟩
  obtain ⟨L,lp,rate⟩:=absrate s normal ap (zero_le_one.trans b1) ep.le small one_pos mu F marks ord remote x₀ θ xp le_rfl bottom top phase
  have law:=every_actual_infinite_original_fixed_frame_spiral_has_one_true_analytic_minimal_log_height_and_its_cartesian_slope_is_read_from_the_physical_normal_throughout_its_whole_open_halfstrip s normal ap (zero_le_one.trans b1) ep.le small mu F (fun r y=>⟨(marks r y).1,(marks r y).2.2⟩)
  let C:=(1+4*L*A+L*A)/a
  have cp:0<C:=by dsimp only [C];positivity
  refine ⟨A/a,div_pos Ap ap,C,cp,?_⟩
  intro R cut u
  have rp:0<R:=(div_pos Ap ap).trans_le cut
  have ra:0<a*R:=mul_pos ap rp
  have cmp:A≤a*R:=by simpa only [mul_comm] using (div_le_iff₀ ap).mp cut
  let y:=Real.log (a*R)-x₀
  have yp:0≤y:=sub_nonneg.mpr (by simpa only [A,Real.log_exp] using Real.log_le_log Ap cmp)
  have yR:y≤Real.log R:=by
    have sub:a*R≤R:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right a1 rp.le
    dsimp only [y];linarith only [Real.log_le_log ra sub,xp0]
  let t:=k*u.val
  have t0:0≤t:=mul_nonneg kp.le u.property.1
  have tk:t≤k:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left u.property.2 kp.le
  have collar:t∈Icc (-2*k) (3*k):=⟨by linarith,by linarith⟩
  have inside(b:ℝ)(bp:0≤b):Z (x₀+b) (θ+t)∈originalInfiniteSpiralLogDomain B:=by
    change 0<(Z (x₀+b) (θ+t)).re ∧ (Z (x₀+b) (θ+t)).im∈Ioo 0 (k*B)
    simp only [Z,physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,Complex.add_im,Complex.mul_I_im,zero_add]
    constructor;linarith only [xp0,bp]
    constructor <;> linarith only [bottom,top,Wp,kp,t0,tk]
  have zRe(b:ℝ):(Z (x₀+b) (θ+t)).re=x₀+b:=by simp [Z,physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply]
  have zIm(b:ℝ):(Z (x₀+b) (θ+t)).im=θ+t:=by simp [Z,physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply]
  have ray(b:ℝ)(bp:0≤b):DifferentiableAt ℝ h (Z (x₀+b) (θ+t)) ∧ ‖p (Z (x₀+b) (θ+t))‖≤L*Real.exp (-(3/4)*b):=⟨(law _ (inside b bp)).1.differentiableAt,(rate b bp t collar).1⟩
  have move:= three_quarter_absolute_cartesian_slope_decay_on_a_true_logarithmic_ray_controls_its_actual_height_displacement_by_four_times_the_true_inner_radius_and_slope_charge_times_the_fourth_root_growth h x₀ (θ+t) L ray yp
  obtain ⟨r₀,u₀,r₀eq,_,start,_⟩:=(law _ (inside 0 le_rfl)).2.2.2.2
  have h0:|h (Z x₀ (θ+t))|≤1:=by
    have rr:r₀.val≤A:=by rw [r₀eq,zRe,add_zero]
    have cl:|inner ℝ (Y (F (r₀,u₀))) m|≤1:=((marks _ _).2.1 rr).le
    change h (Z (x₀+0) (θ+t))=inner ℝ (Y (F (r₀,u₀))) m at start
    rw [add_zero] at start;rwa [start]
  obtain ⟨r,v,rad,ang,read,readSlope⟩:=(law _ (inside y yp)).2.2.2.2
  let q:=F (r,v)
  have rr:r.val=a*R:=by rw [rad,zRe,show x₀+y=Real.log (a*R) by dsimp only [y];ring,Real.exp_log ra]
  have va:v.val=(n:ℝ)+u.val:=by rw [ang,zIm];dsimp only [θ,t,k];field_simp
  have projected:P (X q)=R • orientationRay (u.val:OrientationCircle):=by
    have foot:= (marks r v).1
    change P (a • X q)=r.val • orientationRay (v.val:OrientationCircle) at foot
    have ph:((v.val:ℝ):OrientationCircle)=(u.val:OrientationCircle):=by
      rw [va];simp;exact ⟨(n:ℤ),by simp⟩
    rw [map_smul,rr,ph,←smul_smul] at foot
    simpa only [smul_smul,inv_mul_cancel₀ ap.ne',←mul_assoc,one_mul,one_smul] using congrArg (fun w:ℂ=>a⁻¹ • w) foot
  have sc:h (Z (x₀+y) (θ+t))=a*H q:=by exact read.trans (real_inner_smul_left ..)
  have sl:p (Z (x₀+y) (θ+t))=S q:=readSlope
  have expEq:a*R=A*Real.exp y:=by rw [←Real.exp_add];dsimp only [y];rw [show x₀+(Real.log (a*R)-x₀)=Real.log (a*R) by ring,Real.exp_log ra]
  let E:=Real.exp (y/4)
  have posE:0<E:=Real.exp_pos _
  have e1:1≤E:=Real.one_le_exp (by positivity)
  have eR:E≤Real.exp (Real.log R/4):=Real.exp_le_exp.mpr (by linarith)
  have speed:R*‖S q‖≤(L*A/a)*E:=by
    have st:‖S q‖≤L*Real.exp (-(3/4)*y):=sl ▸ (rate y yp t collar).1
    have scalar:R*(L*Real.exp (-(3/4)*y))=(L*A/a)*E:=by
      apply (mul_right_inj' ap.ne').mp
      calc a*(R*(L*Real.exp (-(3/4)*y)))=(a*R)*L*Real.exp (-(3/4)*y):=by ring
           _=(L*A)*(Real.exp y*Real.exp (-(3/4)*y)):=by rw [expEq];ring
           _=a*((L*A/a)*E):=by rw [←Real.exp_add,show y+ -(3/4)*y=y/4 by ring];dsimp only [E];field_simp
    exact (mul_le_mul_of_nonneg_left st rp.le).trans_eq scalar
  have cap:|H q|≤((1+4*L*A)/a)*E:=by
    have tri:=abs_add_le (h (Z (x₀+y) (θ+t))-h (Z x₀ (θ+t))) (h (Z x₀ (θ+t)))
    rw [sub_add_cancel,sc,abs_mul,abs_of_pos ap] at tri
    have rising:4*L*A≥0:=by positivity
    have bh:a*|H q|≤(1+4*L*A)*E:=by
      change |h (Z (x₀+y) (θ+t))-h (Z x₀ (θ+t))|≤4*L*A*(E-1) at move
      rw [sc] at move
      nlinarith only [tri,h0,move,e1,rising]
    apply (le_div_iff₀ ap).mpr (by linarith only [bh] : |H q| *a≤(1+4*L*A)*E) |>.trans_eq
    ring
  have c1:(1+4*L*A)/a≤C:=by dsimp only [C];apply div_le_div_of_nonneg_right _ ap.le;linarith only [mul_pos lp Ap]
  have c2:L*A/a≤C:=by dsimp only [C];apply div_le_div_of_nonneg_right _ ap.le;nlinarith only [mul_pos lp Ap]
  exact ⟨q,projected,cap.trans (mul_le_mul c1 eR posE.le cp.le),speed.trans (mul_le_mul c2 eR posE.le cp.le)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_far_original_vertical_fiber_one_fixed_real_infinite_spiral_supplies_a_material_reference_whose_absolute_physical_height_and_radius_times_physical_normal_slope_grow_by_at_most_the_fourth_root_of_the_unscaled_radius
