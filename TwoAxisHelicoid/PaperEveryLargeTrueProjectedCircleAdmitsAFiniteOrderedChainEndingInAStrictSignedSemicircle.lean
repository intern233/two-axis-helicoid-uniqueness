import TwoAxisHelicoid.PaperActualFiniteAngularIterationProducesAStrictlyOneSidedHalfTurnBelowTheFixedHeightCutoff
import TwoAxisHelicoid.PaperAStandardOrientedAngularCoordinateRecordsTheTrueHeightReversalAtTheTransverseAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- A single standard oriented true semicircle works at every
sufficiently large physical radius. Its strictly signed initial arc
is attained after finitely many genuine material half turns. -/
theorem every_large_original_projected_circle_has_a_finite_material_chain_with_a_strict_signed_last_half_turn
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let Q:=fun q=>fixedNormalProjection m (X q)
    let H:=fun q=>inner ℝ m (X q)
    ∃(u:E3)(P:E3→L[ℝ]ℂ)(β:C(unitInterval,E3))(f k:s.carrier≃ₜs.carrier),
      ((m=e1 ∧ u=e3) ∨ (m=e3 ∧ u=e1)) ∧ (∀r:ℝ,r • u∈s.image) ∧
      (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧ (∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      β 0=u ∧ β 1= -u ∧ (∀t,‖β t‖=1 ∧ inner ℝ m (β t)=0 ∧ P (β t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)) ∧
      (∀q,Q (f q)= -Q q ∧ H (f q)=H q) ∧ (∀q,P (X (k q))=star (P (X q)) ∧ H (k q)= -H q) ∧
      ∃B>0,∀r≥B,∃o:s.carrier,X o=r • u ∧ ∃n:ℕ,∃g:Fin (n+1)→C(unitInterval,s.carrier),
        g 0 0=o ∧ (∀j:Fin n,g j.succ 0=f (g j.castSucc 1)) ∧
        (∀j t,Q (g j t)=r • β t ∧ |H (g j t)|≤r/2 ∧ inner ℝ m (N (g j t))≠0) ∧
        ((∀t:unitInterval,r/8<H (g (Fin.last n) t)) ∨ (∀t:unitInterval,H (g (Fin.last n) t)< -(r/8))):=by
  intro X Q H
  obtain ⟨u,P,J,k,tag,kh,line,ker,pfix,ju,pj,jm,jr,jc,kp,kfixed⟩:=both_standard_genuine_axes_admit_an_angular_coordinate_reversing_true_height_under_transverse_reflection s horizontal vertical axis
  have um:inner ℝ m u=0:=ju ▸ jm 1
  have pu:P u=1:=ju ▸ pj 1
  have fm:fixedNormalProjection m m=0:=by simp [fixedNormalProjection_apply,projectedTangentVelocity,mu]
  have perp(v:E3):inner ℝ m (fixedNormalProjection m v)=0:=by simp [fixedNormalProjection_apply,projectedTangentVelocity,inner_sub_right,real_inner_smul_right,mu,real_inner_comm v m]
  have separate(v w:E3)(hv:inner ℝ m v=0)(hw:inner ℝ m w=0)(p:P v=P w):v=w:=by
    obtain ⟨t,eq⟩:=(ker (v-w)).mp (by rw [map_sub,p,sub_self])
    change t • m=v-w at eq
    have a:=congrArg (inner ℝ m) eq
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,mu,one_pow,mul_one,inner_sub_right,hv,hw,sub_self] at a
    rw [a,zero_smul] at eq
    exact sub_eq_zero.mp eq.symm
  have iso(v:E3):‖fixedNormalProjection m v‖=‖P v‖:=by rw [separate _ (J (P v)) (perp v) (jm _) ((pfix v).trans (pj _).symm),jr]
  let z:unitInterval→ℂ:=fun t=>Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)
  let β:C(unitInterval,E3):=⟨J ∘ z,jc.comp (by dsimp [z];fun_prop)⟩
  have z0:z 0=1:=by simp [z]
  have z1:z 1= -1:=by simp [z,Complex.exp_pi_mul_I]
  have b0:β 0=u:=by change J (z 0)=_;rw [z0,ju]
  have b1:β 1= -u:=by
    apply separate _ _ (jm _) (by simp [um])
    rw [pj,z1,map_neg,pu]
  have geom(t:unitInterval):‖β t‖=1 ∧ inner ℝ m (β t)=0 ∧ P (β t)=z t:=by
    exact ⟨(jr _).trans (by simp [z,Complex.norm_exp]),jm _,pj _⟩
  have lineM(t:ℝ):t • m∈s.image:=by
    rcases axis with rfl|rfl
    · obtain ⟨q,eq⟩:=horizontal t
      refine ⟨q,?_⟩
      change coordinateToEuclidean (s.position q)=_
      rw [eq];apply PiLp.ext;intro j;fin_cases j <;> simp [e1]
    · obtain ⟨q,eq⟩:=vertical t
      refine ⟨q,?_⟩
      change coordinateToEuclidean (s.position q)=_
      rw [eq];apply PiLp.ext;intro j;fin_cases j <;> simp [e3]
  obtain ⟨f,ax⟩:=the_true_axial_half_turn_reflects_spatial_position_and_reverses_axial_normal s N nc unit orth horizontal vertical axis
  have fq(q):Q (f q)= -Q q ∧ H (f q)=H q:=by
    have law:X (f q)=(2*H q) • m-X q:=(ax q).1
    change fixedNormalProjection m (X (f q))= _ ∧ inner ℝ m (X (f q))=_
    rw [law,map_sub,map_smul,fm,smul_zero,zero_sub,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,mu,one_pow,mul_one]
    change _=_ ∧ 2*H q-H q=H q
    exact ⟨rfl,by ring⟩
  obtain ⟨D,dp,avoid⟩:=a_reflected_true_transverse_ray_lift_cannot_return_to_its_fixed_line_after_a_nonzero_turn s m (norm_ne_zero_iff.mp (mu.trans_ne one_ne_zero)) lineM P P.continuous ker k kp
  obtain ⟨L,lp,make⟩:=every_fixed_projected_equatorial_path_lifts_from_every_material_sheet_with_sublinear_height_error s N nc unit orth mu tilt β
    (fun t=>by rw [real_inner_comm];exact (geom t).2.1) (fun t=>by rw [(geom t).1];norm_num) (1/32:ℝ) (by norm_num)
  obtain ⟨U,up,trans⟩:=distant_comparable_equatorial_cylinders_only_contain_projection_regular_points X N mu tilt
  let B:=max (max L U) D
  have lb:L≤B:=(le_max_left _ _).trans (le_max_left _ _)
  have ub:U≤B:=(le_max_right _ _).trans (le_max_left _ _)
  have db:D≤B:=le_max_right _ _
  refine ⟨u,P,β,f,k,tag,line,iso,ker,b0,b1,geom,fq,fun q=>⟨kp q,kh q⟩,B,lp.trans_le lb,?_⟩
  intro r rb
  have rp:0<r:=lp.trans_le (lb.trans rb)
  obtain ⟨o,ho⟩:=line r
  change X o=r • u at ho
  have oz:H o=0:=by change inner ℝ m (X o)=0;rw [ho,real_inner_smul_right,um,mul_zero]
  have os:Q o=r • β 0:=by
    change fixedNormalProjection m (X o)=_
    rw [ho,map_smul,b0,fixedNormalProjection_apply,projectedTangentVelocity,show inner ℝ u m=0 by rw [real_inner_comm];exact um,zero_smul,sub_zero]
  have reg(q)(t)(atp:Q q=r • β t)(small:|H q|≤r):inner ℝ m (N q)≠0:=by
    have length:‖Q q‖=r:=by rw [atp,norm_smul,(geom t).1,mul_one,Real.norm_eq_abs,abs_of_pos rp]
    exact trans r (ub.trans rb) q (by change r/2≤‖Q q‖;rw [length];linarith) (by change ‖Q q‖≤2*r;rw [length];linarith) small
  refine ⟨o,ho,actual_finite_half_turn_returns_produce_one_strictly_signed_semicircle_at_the_same_radius s N nc unit orth mu β r rp f o os oz ?_ (fun q=>(fq q).2) ?_ ?_ ?_⟩
  · intro q eq
    change Q (f q)=r • β 0
    change Q q=r • β 1 at eq
    rw [(fq q).1,eq,b1,b0,smul_neg,neg_neg]
  · intro q eq b
    exact reg q 0 eq (by linarith only [b,rp])
  · intro q eq b
    obtain ⟨g,g0,lifted⟩:=make r (lb.trans rb) q eq b
    refine ⟨g,g0,?_⟩
    intro t
    obtain ⟨p,err⟩:=lifted t
    rw [inner_sub_right] at err
    change |H (g t)-H q|≤(1/32:ℝ)*r at err
    have e:|H (g t)-H q|≤r/32:=by linarith only [err]
    have ab:|H (g t)|≤r:=by
      have x:=abs_add_le (H (g t)-H q) (H q)
      rw [sub_add_cancel] at x
      linarith only [x,e,b,rp]
    exact ⟨p,e,reg _ t p ab⟩
  · intro g g0 projected bad
    change ∀t,Q (g t)=r • β t at projected
    have phase(t:unitInterval):P (X (g t))=(r:ℂ)*z t:=by rw [←pfix];change P (Q (g t))=_;rw [projected,map_smul,(geom t).2.2];rfl
    have start:k (g 0)=g 0:=by
      rw [g0]
      apply kfixed _ oz
      change (P (X o)).im=0
      rw [ho,map_smul,pu];simp
    have endp:k (g 1)=g 1:=by
      apply kfixed _ bad
      change (P (X (g 1))).im=0
      rw [phase,z1];simp
    let arg:C(unitInterval,ℝ):=⟨fun t=>Real.pi*(t:ℝ),continuous_const.mul continuous_subtype_val⟩
    exact avoid r (db.trans rb) g arg phase start (by simp [arg]) endp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_large_original_projected_circle_has_a_finite_material_chain_with_a_strict_signed_last_half_turn

