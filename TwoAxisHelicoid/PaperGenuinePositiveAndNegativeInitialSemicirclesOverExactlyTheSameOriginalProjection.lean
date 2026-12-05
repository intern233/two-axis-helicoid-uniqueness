import TwoAxisHelicoid.PaperEveryLargeTrueProjectedCircleAdmitsAFiniteOrderedChainEndingInAStrictSignedSemicircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace unitInterval

/-- The real angular seed is invariant under reversing the unit interval
and then negating its complex conjugate. -/
theorem the_standard_upper_semicircle_equals_its_reversed_negative_complex_conjugate (t:unitInterval):
    -star (Complex.exp (((Real.pi*((unitInterval.symm t):ℝ):ℝ):ℂ)*Complex.I))=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I):=by
  change -starRingEnd ℂ (Complex.exp _)=_
  rw [←Complex.exp_conj]
  have eq:starRingEnd ℂ (((Real.pi*((unitInterval.symm t):ℝ):ℝ):ℂ)*Complex.I)=
      (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I)-(Real.pi:ℂ)*Complex.I:=by
    change starRingEnd ℂ (((Real.pi*(1-(t:ℝ)):ℝ):ℂ)*Complex.I)=_
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  rw [eq,Complex.exp_sub,Complex.exp_pi_mul_I];ring

/-- Reflecting an entire true initial semicircle simultaneously in the
two actual axes and reversing its parameter changes the sign of every
height while preserving exactly the same projected standard semicircle.
All samples remain projection-regular. -/
theorem an_actual_strict_initial_semicircle_yields_positive_and_negative_material_arcs_over_the_same_projection
    (s:PaperSurface)(N:s.carrier→E3){m:E3}(mu:‖m‖=1)
    (P:E3→L[ℝ]ℂ)(ker:∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m))
    (β:C(unitInterval,E3))(geom:∀t,‖β t‖=1 ∧ inner ℝ m (β t)=0 ∧ P (β t)=Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I))
    (f k:s.carrier≃ₜs.carrier)(g:C(unitInterval,s.carrier)){r:ℝ}:
    let X:=coordinateToEuclidean ∘ s.position
    let Q:=fun q=>fixedNormalProjection m (X q)
    let H:=fun q=>inner ℝ m (X q)
    (∀q,Q (f q)= -Q q ∧ H (f q)=H q)→(∀q,P (X (k q))=star (P (X q)) ∧ H (k q)= -H q)→
    (∀t,Q (g t)=r • β t ∧ |H (g t)|≤r/2)→
    (∀q t,Q q=r • β t→|H q|≤r/2→inner ℝ m (N q)≠0)→
    ((∀t,r/8<H (g t)) ∨ (∀t,H (g t)< -(r/8)))→
    ∃gpos gneg:C(unitInterval,s.carrier),
      ((gpos=g ∧ ∀t,gneg t=f (k (g (unitInterval.symm t)))) ∨
       (gneg=g ∧ ∀t,gpos t=f (k (g (unitInterval.symm t))))) ∧
      ∀t,Q (gpos t)=r • β t ∧ Q (gneg t)=r • β t ∧
        r/8<H (gpos t) ∧ H (gneg t)< -(r/8) ∧
        |H (gpos t)|≤r/2 ∧ |H (gneg t)|≤r/2 ∧ inner ℝ m (N (gpos t))≠0 ∧ inner ℝ m (N (gneg t))≠0:=by
  intro X Q H ff kk vals reg signed
  let v:C(unitInterval,s.carrier):=⟨fun t=>f (k (g (unitInterval.symm t))),f.continuous.comp (k.continuous.comp (g.continuous.comp unitInterval.continuous_symm))⟩
  have vh(t):H (v t)= -H (g (unitInterval.symm t)):=((ff _).2).trans (kk _).2
  have pm:P m=0:=(ker m).mpr ⟨1,one_smul ℝ m⟩
  have collapse(y):P (fixedNormalProjection m y)=P y:=by rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,pm,smul_zero,sub_zero]
  have perp(y:E3):inner ℝ m (fixedNormalProjection m y)=0:=by simp [fixedNormalProjection_apply,projectedTangentVelocity,inner_sub_right,real_inner_smul_right,mu,real_inner_comm y m]
  have pf(q):P (X (f q))= -P (X q):=by rw [←collapse];change P (Q (f q))=_;rw [(ff _).1,map_neg,collapse]
  have pg(t):P (X (g t))=(r:ℂ)*Complex.exp (((Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I):=by rw [←collapse];change P (Q (g t))=_;rw [(vals t).1,map_smul,(geom t).2.2];rfl
  have pos(t):Q (v t)=r • β t:=by
    have p:P (Q (v t))=P (r • β t):=by
      change P (fixedNormalProjection m (X (f (k (g (unitInterval.symm t))))))=_
      rw [collapse,pf,(kk _).1,pg,map_smul,(geom t).2.2]
      change -star ((r:ℂ)*Complex.exp _ )=(r:ℂ)*Complex.exp _
      rw [star_mul',show star (r:ℂ)=(r:ℂ) by simp,←mul_neg,the_standard_upper_semicircle_equals_its_reversed_negative_complex_conjugate]
    obtain ⟨c,e⟩:=(ker (Q (v t)-r • β t)).mp (by rw [map_sub,p,sub_self])
    change c • m=Q (v t)-r • β t at e
    have a:=congrArg (inner ℝ m) e
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,mu,one_pow,mul_one,inner_sub_right,perp,real_inner_smul_right,(geom t).2.1,mul_zero,sub_zero] at a
    rw [a,zero_smul] at e
    exact sub_eq_zero.mp e.symm
  have bound(t):|H (v t)|≤r/2:=by rw [vh,abs_neg];exact (vals _).2
  have tr(t):inner ℝ m (N (v t))≠0:=reg _ t (pos t) (bound t)
  have gr(t):inner ℝ m (N (g t))≠0:=reg _ t (vals t).1 (vals t).2
  rcases signed with higher|lower
  · exact ⟨g,v,Or.inl ⟨rfl,fun _=>rfl⟩,fun t=>⟨(vals t).1,pos t,higher t,by rw [vh];exact neg_lt_neg (higher _),(vals t).2,bound t,gr t,tr t⟩⟩
  · exact ⟨v,g,Or.inr ⟨rfl,fun _=>rfl⟩,fun t=>⟨pos t,(vals t).1,by rw [vh];linarith only [lower (unitInterval.symm t)],lower t,bound t,(vals t).2,tr t,gr t⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_standard_upper_semicircle_equals_its_reversed_negative_complex_conjugate
#print axioms TwoAxisHelicoid.Paper.an_actual_strict_initial_semicircle_yields_positive_and_negative_material_arcs_over_the_same_projection

