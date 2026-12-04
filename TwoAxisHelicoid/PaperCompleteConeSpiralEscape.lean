import TwoAxisHelicoid.PaperConeLogAnnulusCompact
import TwoAxisHelicoid.PaperOppositeSpiralEndLimits

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex
open scoped Topology

/-- A complete angular lift inside a positive cone of the cut leaf
is embedded and has opposite radial ends. The logarithm and compact
cone annuli rule out finite positive radial accumulation without a
curvature or flux estimate on the cone curve. -/
theorem full_cone_angular_spiral_has_opposite_radial_ends
    (Λ:Set E3)(P:E3→L[ℝ]ℂ)(T:E3→L[ℝ]ℝ)(split:∀v,‖v‖≤‖P v‖+|T v|)
    (closed:∀v∈closure Λ,0<T v→v∈Λ)(L:E3→ℂ)
    (cl:ContinuousOn L {v:E3|v∈Λ ∧ P v≠0})(logarithm:∀v∈Λ,P v≠0→Complex.exp (L v)=P v)
    {d:ℝ}(dp:0<d)(Y:C(ℝ,E3))(g:C(ℝ,ℝ))(g0:g 0=0)
    (member:∀t,Y t∈Λ)(cone:∀t,T (Y t)=d*‖P (Y t)‖)(pn:P (Y 0)≠0)
    (proj:∀t:ℝ,P (Y t)=Complex.exp (⟨g t,t⟩:ℂ)*P (Y 0)):
    Topology.IsEmbedding Y ∧ (∀t:ℝ,L (Y t)=(⟨g t,t⟩:ℂ)+L (Y 0)) ∧
      ((Tendsto g atTop atTop ∧ Tendsto g atBot atBot) ∨ (Tendsto g atTop atBot ∧ Tendsto g atBot atTop)):=by
  let U:={v:E3|v∈Λ ∧ P v≠0}
  have ins(t:ℝ):Y t∈U:=⟨member t,proj t ▸ mul_ne_zero (Complex.exp_ne_zero _) pn⟩
  let a:=L (Y 0)
  let f(t:ℝ):ℂ:=(⟨g t,t⟩:ℂ)+a
  have cf:Continuous f:=by
    have eq:f=fun t:ℝ=>(g t:ℂ)+(t:ℂ)*I+a:=by funext t;apply Complex.ext <;> simp [f]
    rw [eq];exact ((continuous_ofReal.comp g.continuous).add (continuous_ofReal.mul continuous_const)).add continuous_const
  have localExp:IsLocallyInjective Complex.exp:=by
    intro x
    let W:={z:ℂ| -Real.pi<(z-x).im ∧ (z-x).im<Real.pi}
    have co:Continuous (fun z:ℂ=>(z-x).im):=continuous_im.comp (continuous_id.sub continuous_const)
    refine ⟨W,(isOpen_lt continuous_const co).inter (isOpen_lt co continuous_const),by simp [W,Real.pi_pos],?_⟩
    intro z hz w hw h
    have e:Complex.exp (z-x)=Complex.exp (w-x):=by simp only [Complex.exp_sub,h]
    exact sub_left_inj.mp (Complex.exp_inj_of_neg_pi_lt_of_le_pi hz.1 hz.2.le hw.1 hw.2.le e)
  have exactL:L ∘ Y=f:=(T2Space.isSeparatedMap Complex.exp).eq_of_comp_eq localExp
    (cl.comp_continuous Y.continuous ins) cf (by
      funext t;change Complex.exp (L (Y t))=Complex.exp ((⟨g t,t⟩:ℂ)+a)
      rw [logarithm _ (member t) (ins t).2,proj t,Complex.exp_add,show Complex.exp a=P (Y 0) from logarithm _ (member 0) pn])
    0 (by simp only [comp_apply,f,a,g0]; change _=(0:ℂ)+_; rw [zero_add])
  have im(t:ℝ):(L (Y t)).im=t+a.im:=by
    have eq:=congrArg Complex.im (congrFun exactL t)
    exact eq
  let F(t:ℝ):U:=⟨Y t,ins t⟩
  let H(v:U):ℝ:=(L v).im-a.im
  have cH:Continuous H:=(continuous_im.comp (continuousOn_iff_continuous_domRestrict.mp cl)).sub continuous_const
  have left:LeftInverse H F:=by intro t;change (L (Y t)).im-a.im=t;rw [im,add_sub_cancel_right]
  have emb:Topology.IsEmbedding Y:=Topology.IsEmbedding.subtypeVal.comp
    (Topology.IsEmbedding.of_leftInverse left cH (Y.continuous.subtype_mk _))
  have normP(t:ℝ):‖P (Y t)‖=Real.exp (g t)*‖P (Y 0)‖:=by rw [proj t,norm_mul,Complex.norm_exp]
  have pr(a₁ b:ℝ):∃K:ℝ,∀t:ℝ,a₁≤g t→g t≤b→|t|≤K:=by
    obtain ⟨_,C,cb⟩:=cone_leaf_compact_annulus_log_bound Λ P T split closed L cl dp
      (mul_pos (Real.exp_pos a₁) (norm_pos_iff.mpr pn)) (Real.exp b*‖P (Y 0)‖)
    refine ⟨C+|a.im|,?_⟩
    intro t lo hi
    have sub(v w:ℝ)(le:v≤w):Real.exp v*‖P (Y 0)‖≤Real.exp w*‖P (Y 0)‖:=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr le) (norm_nonneg _)
    have normL:‖L (Y t)‖≤C:=cb (Y t) ⟨member t,cone t,normP t ▸ sub _ _ lo,normP t ▸ sub _ _ hi⟩
    have eq:t=(L (Y t)).im-a.im:=by rw [im,add_sub_cancel_right]
    calc
      |t|=|(L (Y t)).im-a.im|:=congrArg abs eq
      _≤|(L (Y t)).im|+|a.im|:=abs_sub _ _
      _≤C+|a.im|:=by linarith [(Complex.abs_im_le_norm _).trans normL]
  have pp:0<2*Real.pi:=by positivity
  have nev(t:ℝ):g (t+2*Real.pi)≠g t:=by
    intro eq
    have pe:P (Y (t+2*Real.pi))=P (Y t):=by
      rw [proj (t+2*Real.pi),proj t,eq]
      have sh:(⟨g t,t+2*Real.pi⟩:ℂ)=(⟨g t,t⟩:ℂ)+2*Real.pi*I:=by apply Complex.ext <;> simp
      rw [sh,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
    have he:T (Y (t+2*Real.pi))=T (Y t):=by rw [cone,cone t,pe]
    have bd:=split (Y (t+2*Real.pi)-Y t)
    rw [map_sub,map_sub,pe,he,sub_self,sub_self,norm_zero,abs_zero,add_zero] at bd
    have gone:=emb.injective (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bd (norm_nonneg _))))
    linarith
  exact ⟨emb,congrFun exactL,proper_no_return_coordinate_escapes_opposite_ends g.continuous pp nev pr⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.full_cone_angular_spiral_has_opposite_radial_ends
