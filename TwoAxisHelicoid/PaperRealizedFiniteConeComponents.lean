import TwoAxisHelicoid.PaperFiniteAngularComponents
import TwoAxisHelicoid.PaperConeAnnulusRadialFibers

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- Physical log-polar spirals on a centrally transverse, relatively
closed positive cone form exactly its finitely many connected components. -/
theorem physical_complete_spirals_are_finitely_many_cone_components
    (Λ:Set E3)(P:E3→L[ℝ]ℂ)(T:E3→L[ℝ]ℝ)(split:∀v,‖v‖≤‖P v‖+|T v|)
    (closed:∀v∈closure Λ,0<T v→v∈Λ)(positive:∀v∈Λ,0<T v){d:ℝ}(dp:0<d)
    (localInj:∀y∈Λ,T y=d*‖P y‖→∃W:Set E3,IsOpen W ∧ y∈W ∧ InjOn (fun v:E3=>(T v)⁻¹ • P v) (W∩Λ))
    (lifts:∀y∈Λ,T y=d*‖P y‖→∃(Y:C(ℝ,E3))(g:C(ℝ,ℝ)),Y 0=y ∧ g 0=0 ∧ Topology.IsEmbedding Y ∧
      (∀t:ℝ,Y t∈Λ ∧ T (Y t)=d*‖P (Y t)‖ ∧ P (Y t)=Complex.exp (⟨g t,t⟩:ℂ)*P y) ∧
      ((Tendsto g atTop atTop ∧ Tendsto g atBot atBot) ∨ (Tendsto g atTop atBot ∧ Tendsto g atBot atTop))):
    let M:={v:E3|v∈Λ ∧ T v=d*‖P v‖}
    (range (connectedComponent:M→Set M)).Finite ∧ ∀x:M,
      ∃(Y:C(ℝ,M))(g:C(ℝ,ℝ)),Y 0=x ∧ g 0=0 ∧ Topology.IsEmbedding Y ∧ range Y=connectedComponent x ∧
        (∀t:ℝ,P (Y t:E3)=Complex.exp (⟨g t,t⟩:ℂ)*P (x:E3)) ∧
        ((Tendsto g atTop atTop ∧ Tendsto g atBot atBot) ∨ (Tendsto g atTop atBot ∧ Tendsto g atBot atTop)):=by
  classical
  let M:={v:E3|v∈Λ ∧ T v=d*‖P v‖}
  let p(v:M):=(T (v:E3))⁻¹ • P (v:E3)
  have hp(v:M):0<T (v:E3):=positive v v.2.1
  have np(v:M):0<‖P (v:E3)‖:=pos_of_mul_pos_right ((v.2.2) ▸ hp v : 0<d*‖P (v:E3)‖) dp.le
  have cp:Continuous p:=((T.continuous.comp continuous_subtype_val).inv₀ (fun v=>(hp v).ne')).smul
    (P.continuous.comp continuous_subtype_val)
  have inj:IsLocallyInjective p:=by
    intro v
    obtain ⟨W,op,wv,wi⟩:=localInj v v.2.1 v.2.2
    refine ⟨Subtype.val ⁻¹' W,op.preimage continuous_subtype_val,wv,?_⟩
    intro u hu z hz eq
    exact Subtype.ext (wi ⟨hu,u.2.1⟩ ⟨hz,z.2.1⟩ eq)
  have nrm(v:M):‖p v‖=d⁻¹:=by
    change ‖(T (v:E3))⁻¹ • P (v:E3)‖=_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp v)),v.2.2]
    field_simp [(np v).ne']
  choose Z g Z0 g0 emb spec ends using (fun v:M=>lifts v v.2.1 v.2.2)
  let Y(v:M):C(ℝ,M):=⟨fun t=>⟨Z v t,(spec v t).1,(spec v t).2.1⟩,(Z v).continuous.subtype_mk _⟩
  have base(v:M):Y v 0=v:=Subtype.ext (Z0 v)
  have normP(v:M)(t:ℝ):‖P (Z v t)‖=Real.exp (g v t)*‖P (v:E3)‖:=by rw [(spec v t).2.2,norm_mul,Complex.norm_exp]
  have law(v:M)(t:ℝ):p (Y v t)=Complex.exp ((t:ℂ)*I)*p (Y v 0):=by
    rw [base]
    have h:T (Z v t)=Real.exp (g v t)*T (v:E3):=by rw [(spec v t).2.1,normP,v.2.2];ring
    have ex:Complex.exp (⟨g v t,t⟩:ℂ)=(Real.exp (g v t):ℂ)*Complex.exp ((t:ℂ)*I):=by
      rw [show (⟨g v t,t⟩:ℂ)=(g v t:ℂ)+(t:ℂ)*I by apply Complex.ext <;> simp,Complex.exp_add,Complex.ofReal_exp]
    change (T (Z v t))⁻¹ • P (Z v t)=_ * ((T (v:E3))⁻¹ • P (v:E3))
    rw [h,(spec v t).2.2,ex]
    simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul]
    have en:(Real.exp (g v t):ℂ)≠0:=by exact_mod_cast (Real.exp_pos (g v t)).ne'
    field_simp
  let K:={v:E3|v∈Λ ∧ T v=d*‖P v‖ ∧ 1≤‖P v‖ ∧ ‖P v‖≤1}
  let B:=(Subtype.val:M→E3) ⁻¹' K
  have ck:IsCompact K:=(cone_leaf_compact_annulus_log_bound Λ P T split closed (fun _=>(0:ℂ)) continuousOn_const dp zero_lt_one 1).1
  have subs:K⊆range (Subtype.val:M→E3):=by intro v hv;exact ⟨⟨v,hv.1,hv.2.1⟩,rfl⟩
  have cb:IsCompact B:=Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' ck subs
  have hits(v:M):∃t:ℝ,Y v t∈B:=by
    have onto:Surjective (g v):=by
      rcases ends v with e|e
      · exact (g v).continuous.surjective e.1 e.2
      · exact (g v).continuous.surjective' e.2 e.1
    obtain ⟨t,gt⟩:=onto (-Real.log ‖P (v:E3)‖)
    have n:‖P (Z v t)‖=1:=by rw [normP,gt,Real.exp_neg,Real.exp_log (np v),inv_mul_cancel₀ (np v).ne']
    exact ⟨t,(spec v t).1,(spec v t).2.1,n.ge,n.le⟩
  obtain ⟨fin,cc⟩:=finite_angular_components_of_compact_transversal p cp inj (inv_pos.mpr dp) nrm Y base law B cb hits
  refine ⟨fin,fun x=>⟨Y x,g x,base x,g0 x,?_,cc x,fun t=>(spec x t).2.2,ends x⟩⟩
  exact (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp (emb x)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_complete_spirals_are_finitely_many_cone_components
