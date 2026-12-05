import TwoAxisHelicoid.PaperTheTrueTransverseAxisGivesARealAndReflectionEquivariantComplexCoordinateInTheNormalPlane
import TwoAxisHelicoid.PaperActualLiftsStartingOnTheOtherAxisCannotReturnToItAfterAnyNonzeroAngularDisplacement
import TwoAxisHelicoid.PaperIntegerSheetShiftsOnAnEmbeddedOriginalAngularStripHaveOneStrictOrderAtEveryRadius
import TwoAxisHelicoid.PaperOriginalEquatorialPathLiftsAreJointlyContinuousInTheirInitialRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- Physical angular strips from the true transverse straight ray. There
is no assumed short periodicity, embeddedness of a parametrized section,
sheet ordering, or sign condition at the other end of a half-turn. -/
theorem the_actual_transverse_ray_has_jointly_embedded_angular_strips_with_no_zero_height_at_any_nonzero_half_turn
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(u:E3)(P:E3→L[ℝ]ℂ),(∀r:ℝ,r • u∈s.image) ∧ P u=1 ∧ (∀v,‖fixedNormalProjection m v‖=‖P v‖) ∧ (∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m)) ∧
      ∀θ:ℝ,θ≠0→∀ε>0,∃B:ℝ,0<B ∧ ∃G:C(unitInterval×Ici B,s.carrier),Injective G ∧
        (∀r:Ici B,X (G (0,r))=(r:ℝ) • u) ∧
        (∀t:unitInterval,∀r:Ici B,P (X (G (t,r)))=(r:ℂ)*Complex.exp (((θ*(t:ℝ):ℝ):ℂ)*Complex.I) ∧
          |inner ℝ m (X (G (t,r)))|≤ε*(r:ℝ) ∧ inner ℝ m (N (G (t,r)))≠0) ∧
        (∀t:unitInterval,(t:ℝ)≠0→(Complex.exp (((θ*(t:ℝ):ℝ):ℂ)*Complex.I)).im=0→∀r:Ici B,inner ℝ m (X (G (t,r)))≠0) ∧
        ∀d:ℝ,0<d→d≤1→ Complex.exp (((θ*d:ℝ):ℂ)*Complex.I)=1→
          let H:=fun (t:unitInterval)(r:Ici B)=>inner ℝ m (X (G (t,r)))
          (∀t v:unitInterval,(v:ℝ)=(t:ℝ)+d→∀r:Ici B,H t r<H v r) ∨
          (∀t v:unitInterval,(v:ℝ)=(t:ℝ)+d→∀r:Ici B,H v r<H t r):=by
  intro X
  obtain ⟨u,P,J,F,ul,ker,pfix,ju,pj,jm,jr,jc,conjF,fixed⟩:=both_genuine_axes_admit_reflection_adapted_physical_angular_coordinates s horizontal vertical axis
  have un:‖u‖=1:=by rw [←ju,jr,norm_one]
  have une:u≠0:=norm_ne_zero_iff.mp (un.trans_ne one_ne_zero)
  have mne:m≠0:=norm_ne_zero_iff.mp (mu.trans_ne one_ne_zero)
  have line(t:ℝ):t • m∈s.image:=by
    rcases axis with rfl|rfl
    · obtain ⟨q,eq⟩:=horizontal t
      refine ⟨q,?_⟩
      change coordinateToEuclidean (s.position q)=_
      rw [eq]
      apply PiLp.ext;intro k;fin_cases k <;> simp [e1]
    · obtain ⟨q,eq⟩:=vertical t
      refine ⟨q,?_⟩
      change coordinateToEuclidean (s.position q)=_
      rw [eq]
      apply PiLp.ext;intro k;fin_cases k <;> simp [e3]
  have emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  obtain ⟨ray,ec,rayX⟩:=embedded_straight_line_parameter emb 0 u une (fun t=>by rw [zero_add];exact ul t)
  have along(t:ℝ):X (ray t)=t • u:=by simpa only [zero_add] using rayX t
  have hu:inner ℝ m u=0:=ju ▸ jm 1
  have pu:P u=1:=ju ▸ pj 1
  obtain ⟨D,_,inject⟩:=every_genuine_distant_original_angular_strip_is_injective_above_one_fixed_radius s m mne line P P.continuous ker
  obtain ⟨Q,_,avoid⟩:=a_reflected_true_transverse_ray_lift_cannot_return_to_its_fixed_line_after_a_nonzero_turn s m mne line P P.continuous ker F conjF
  have iso(v:E3):‖fixedNormalProjection m v‖=‖P v‖:=by
    set w:=fixedNormalProjection m v
    have wh:inner ℝ m w=0:=by simp [w,fixedNormalProjection_apply,projectedTangentVelocity,inner_sub_right,real_inner_smul_right,mu,real_inner_comm v m]
    obtain ⟨t,te⟩: w-J (P v)∈range (fun t:ℝ=>t • m):=(ker _).mp (by rw [map_sub,pfix,pj,sub_self])
    have a:=congrArg (inner ℝ m) te
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,mu,one_pow,mul_one,inner_sub_right,wh,jm,sub_self] at a
    change t • m=w-J (P v) at te
    rw [a,zero_smul] at te
    exact (congrArg norm (sub_eq_zero.mp te.symm)).trans (jr _)
  refine ⟨u,P,ul,pu,iso,ker,?_⟩
  intro θ θn ε ep
  let z:unitInterval→ℂ:=fun t=>Complex.exp (((θ*(t:ℝ):ℝ):ℂ)*Complex.I)
  have zu(t:unitInterval):‖z t‖=1:=by simp [z,Complex.norm_exp]
  let β:C(unitInterval,E3):=⟨J ∘ z,jc.comp (by dsimp [z];fun_prop)⟩
  have b0:β 0=u:=by simp [β,z,ju]
  obtain ⟨B₀,bp,fam⟩:=every_continuous_original_family_on_a_ray_extends_to_one_controlled_equatorial_material_strip s N nc unit orth mu tilt β
    (fun t=>by rw [real_inner_comm];exact jm _) (fun t=>by change 1/2≤‖J (z t)‖ ∧ ‖J (z t)‖≤2;rw [jr,zu];norm_num) ε ep
  let B:=max B₀ (max D Q)
  have b₀:B₀≤B:=le_max_left _ _
  have bd:D≤B:=(le_max_left _ _).trans (le_max_right _ _)
  have bq:Q≤B:=(le_max_right _ _).trans (le_max_right _ _)
  let b:C(Ici B₀,s.carrier):=⟨fun r=>ray r,ec.continuous.comp continuous_subtype_val⟩
  have ready(r:Ici B₀):fixedNormalProjection m (X (b r))=(r:ℝ) • β 0 ∧ |inner ℝ m (X (b r))|≤(r:ℝ)/2:=by
    have br:X (b r)=(r:ℝ) • u:=along _
    have rh:inner ℝ ((r:ℝ) • u) m=0:=by rw [real_inner_comm,real_inner_smul_right,hu,mul_zero]
    rw [br,b0,fixedNormalProjection_apply,projectedTangentVelocity,rh,zero_smul,sub_zero,real_inner_smul_right,hu,mul_zero,abs_zero]
    exact ⟨rfl,div_nonneg ((le_of_lt bp).trans r.2) (by norm_num)⟩
  obtain ⟨G₀,root,gr⟩:=fam b ready
  let i:Ici B→Ici B₀:=fun r=>⟨r,b₀.trans r.2⟩
  have ic:Continuous i:=continuous_subtype_val.subtype_mk _
  let G:C(unitInterval×Ici B,s.carrier):=⟨fun w=>G₀ (w.1,i w.2),G₀.continuous.comp (continuous_fst.prodMk (ic.comp continuous_snd))⟩
  have g0(r:Ici B):X (G (0,r))=(r:ℝ) • u:=by change X (G₀ (0,i r))=_;rw [root];exact along _
  have good(t:unitInterval)(r:Ici B):P (X (G (t,r)))=(r:ℂ)*z t ∧ |inner ℝ m (X (G (t,r)))|≤ε*(r:ℝ) ∧ inner ℝ m (N (G (t,r)))≠0:=by
    obtain ⟨cover,small,normal⟩:=gr t (i r)
    change fixedNormalProjection m (X (G (t,r)))=(r:ℝ) • J (z t) at cover
    change |inner ℝ m (X (G (t,r))-X (ray (r:ℝ)))|≤_ at small
    rw [along,inner_sub_right,real_inner_smul_right,hu,mul_zero,sub_zero] at small
    refine ⟨?_,small,normal⟩
    rw [←pfix,cover,map_smul,pj]
    rfl
  have ig:Injective G:=by
    intro a b h
    exact inject B θ θn 1 norm_one G (fun t r=>by simpa only [mul_one] using (good t r).1) (bd.trans a.2.2) (bd.trans b.2.2) h
  refine ⟨B,bp.trans_le b₀,G,ig,g0,good,?_,?_⟩
  · intro t tn zi r h
    let η:C(unitInterval,s.carrier):=⟨fun j=>G (t*j,r),G.continuous.comp ((continuous_const.mul continuous_id).prodMk continuous_const)⟩
    let θ':C(unitInterval,ℝ):=⟨fun j=>θ*((t*j:unitInterval):ℝ),by fun_prop⟩
    have y0:X (η 0)=(r:ℝ) • u:=by change X (G (t*0,r))=_;rw [mul_zero,g0]
    have y1:η 1=G (t,r):=by change G (t*1,r)=_;rw [mul_one]
    have fix0:F (η 0)=η 0:=fixed _ (by change inner ℝ m (X (η 0))=0;rw [y0,real_inner_smul_right,hu,mul_zero]) (by change (P (X (η 0))).im=0;rw [y0,map_smul,pu];simp)
    change (z t).im=0 at zi
    have fix1:F (η 1)=η 1:=fixed _ (y1 ▸ h) (by change (P (X (η 1))).im=0;rw [y1,(good t r).1];simp [Complex.mul_im,zi])
    apply avoid r (bq.trans r.2) η θ' (fun j=>(good (t*j) r).1) fix0 ?_ fix1
    simpa [θ'] using mul_ne_zero θn tn
  · intro d dp du period
    apply original_injective_angular_strips_order_every_pair_of_integer_sheet_translates_consistently s mu P ker G ig d dp du
    intro t v same r
    change P (X (G (t,r)))=P (X (G (v,r)))
    rw [(good t r).1,(good v r).1]
    have zv:z v=z t:=by
      dsimp only [z]
      rw [same, mul_add,Complex.ofReal_add,add_mul,Complex.exp_add,period,mul_one]
    rw [zv]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_transverse_ray_has_jointly_embedded_angular_strips_with_no_zero_height_at_any_nonzero_half_turn
