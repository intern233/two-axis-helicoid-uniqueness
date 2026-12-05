import TwoAxisHelicoid.PaperAxialHeightStrictlyIncreasesAcrossTheEntireDiskDiameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology InnerProductSpace Metric
open scoped Topology RealInnerProductSpace ComplexConjugate

/-- The true reflected gap disk carries an actual global holomorphic
height, real on its complete material diameter and Schwarz symmetric.
In particular, its derivative never vanishes on that diameter. -/
theorem TrueAxisDiameterParameter.exists_real_symmetric_holomorphic_height
    {D:Set E3}{m:E3}{t:ℝ}{J:Set ℝ}(h:TrueAxisDiameterParameter D m t J)(axis:m=e1 ∨ m=e3)(unit:‖m‖=1):
    ∃H:ℂ→ℂ,AnalyticOnNhd ℂ H complexUnitDisk ∧
      (∀z∈complexUnitDisk,(H z).re=inner ℝ (h.W (h.forward z)) m ∧ H (conj z)=conj (H z)) ∧
      H 0=(t:ℂ) ∧ (fun r:ℝ=>H (r:ℂ)) '' Ioo (-1:ℝ) 1=Complex.ofReal '' J ∧
      ∀r∈Ioo (-1:ℝ) 1,(H (r:ℂ)).im=0 ∧ (deriv H (r:ℂ)).im=0 ∧ 0<(deriv H (r:ℂ)).re:=by
  let β:=fun z:ℂ=>(innerSL ℝ m) (h.W z)
  have hb:HarmonicOnNhd β complexUnitDisk:=fun z hz=>(h.geometry z hz).1.comp_CLM (innerSL ℝ m)
  obtain ⟨F,fa,fr⟩:=hb.exists_analyticOnNhd_ball_re_eq
  let G:=F ∘ h.forward
  have ga:AnalyticOnNhd ℂ G complexUnitDisk:=fun z hz=>(fa _ (h.forward_maps hz)).comp (f:=h.forward) (h.forward_analytic _ hz)
  have gr(z:ℂ)(hz:z∈complexUnitDisk):(G z).re=inner ℝ (h.W (h.forward z)) m:=(fr (h.forward_maps hz)).trans (show inner ℝ m (h.W (h.forward z))=inner ℝ (h.W (h.forward z)) m from real_inner_comm _ _)
  have cc{z:ℂ}(hz:z∈complexUnitDisk):conj z∈complexUnitDisk:=by simpa using hz
  let H:=fun z:ℂ=>(G z+conj (G (conj z)))/2
  have ha:AnalyticOnNhd ℂ H complexUnitDisk:=by
    intro z hz
    have rev:AnalyticAt ℂ (fun w=>conj (G (conj w))) z:=by
      simpa only [Function.comp_def,starRingEnd_self_apply] using reflected_analytic_germ (ga (conj z) (cc hz))
    exact ((ga z hz).add rev).div analyticAt_const (by norm_num)
  have sym(z:ℂ):H (conj z)=conj (H z):=by dsimp only [H];rw [starRingEnd_self_apply,map_div₀,map_add,starRingEnd_self_apply,map_ofNat,add_comm]
  have re(z:ℂ)(hz:z∈complexUnitDisk):(H z).re=inner ℝ (h.W (h.forward z)) m:=by
    let T:=trueMaterialAxisHalfTurn m
    have atM:T m=m:=(true_axis_half_turn_acts_on_positions_and_conormal_cross_products axis).1
    have other:inner ℝ (h.W (h.forward (conj z))) m=inner ℝ (h.W (h.forward z)) m:=by
      rw [←h.reflects _ hz]
      exact ((congrArg (fun n:E3=>inner ℝ (T (h.W (h.forward z))) n) atM).symm.trans (T.inner_map_map _ _))
    dsimp only [H]
    rw [Complex.div_ofNat_re,Complex.add_re,Complex.conj_re,gr z hz,gr _ (cc hz),other]
    ring
  let v:=fun r:ℝ=>inner ℝ (h.W (h.forward (r:ℂ))) m
  obtain ⟨img,_,_,positive⟩:=h.real_height_is_a_positive_regular_parameter unit
  have disk{r:ℝ}(rr:r∈Ioo (-1:ℝ) 1):((r:ℂ)∈complexUnitDisk):=by simpa [complexUnitDisk,abs_lt] using rr
  have value(r:ℝ)(hr:r∈Ioo (-1:ℝ) 1):H (r:ℂ)=(v r:ℂ):=by
    have eq:=congrArg Complex.im (sym (r:ℂ))
    rw [conj_ofReal,conj_im] at eq
    exact Complex.ext (re _ (disk hr)) (by simp;linarith)
  have zz:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have v0:v 0=t:=by change inner ℝ (h.W (h.forward ((0:ℝ):ℂ))) m=t;rw [ofReal_zero,h.at_zero,real_inner_smul_left,real_inner_self_eq_norm_sq,unit];ring
  refine ⟨H,ha,fun z hz=>⟨re z hz,sym z⟩,by simpa only [ofReal_zero,v0] using value 0 zz,?_,?_⟩
  · calc
      _=(fun r:ℝ=>(v r:ℂ)) '' Ioo (-1:ℝ) 1:= image_congr value
      _=Complex.ofReal '' (v '' Ioo (-1:ℝ) 1):=(image_image _ _ _).symm
      _=Complex.ofReal '' J:=by rw [img]
  · intro r hr
    have ct:HasDerivAt (fun b:ℝ=>H (b:ℂ)) (deriv H (r:ℂ)) r:=(ha _ (disk hr)).differentiableAt.hasDerivAt.comp_ofReal
    have vr:DifferentiableAt ℝ v r:=differentiableAt_of_deriv_ne_zero (ne_of_gt (positive r hr).1)
    have ve:HasDerivAt (fun b=>(v b:ℂ)) ((deriv v r:ℝ):ℂ) r:=vr.hasDerivAt.ofReal_comp
    have eq:deriv H (r:ℂ)=((deriv v r:ℝ):ℂ):=ct.unique (ve.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) (fun b hb=>value b hb)))
    rw [value _ hr,eq]
    exact ⟨rfl,rfl,(positive r hr).1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.exists_real_symmetric_holomorphic_height
