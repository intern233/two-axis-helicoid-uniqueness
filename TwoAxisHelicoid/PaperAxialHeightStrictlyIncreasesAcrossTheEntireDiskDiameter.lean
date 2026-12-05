import TwoAxisHelicoid.PaperEveryTrueAxialGapIsTheGlobalRealDiskDiameter
import Mathlib.Analysis.Complex.RealDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- In the reflection parameter, coordinate height on the real diameter
increases strictly from one end of the entire singular-height gap to the
other. It has strictly positive derivative at every interior point. -/
theorem TrueAxisDiameterParameter.real_height_is_a_positive_regular_parameter
    {D:Set E3}{m:E3}{t:ℝ}{J:Set ℝ}(h:TrueAxisDiameterParameter D m t J)(unit:‖m‖=1):
    let Y:=fun r:ℝ=>h.W (h.forward (r:ℂ))
    let v:=fun r=>inner ℝ (Y r) m
    v '' Ioo (-1:ℝ) 1=J ∧ ContinuousOn v (Ioo (-1:ℝ) 1) ∧ StrictMonoOn v (Ioo (-1:ℝ) 1) ∧
      ∀r∈Ioo (-1:ℝ) 1,0<deriv v r ∧ HasDerivAt Y (deriv v r • m) r:=by
  intro Y v
  let I':=Ioo (-1:ℝ) 1
  have hh(q:ℝ):inner ℝ (q • m) m=q:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit];ring
  have disk {r:ℝ}(hr:r∈I'):((r:ℂ)∈complexUnitDisk):=by simpa [complexUnitDisk,abs_lt,I'] using hr
  have line(r:ℝ)(hr:r∈I'):Y r=v r • m:=(h.real_iff_axial _ (disk hr)).2 (by simp)
  have imageY:Y '' I'=(fun q:ℝ=>q • m) '' J:=h.diameter_image
  have imageV:v '' I'=J:=by
    ext q
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨b,hb,eq⟩:=imageY ▸ mem_image_of_mem Y hr
      have e:b=v r:=(hh b).symm.trans (congrArg (fun x:E3=>inner ℝ x m) eq)
      exact e ▸ hb
    · intro qj
      have hit:q • m∈Y '' I':=imageY ▸ mem_image_of_mem (fun b:ℝ=>b • m) qj
      obtain ⟨r,hr,eq⟩:=hit
      exact ⟨r,hr,(congrArg (fun x:E3=>inner ℝ x m) eq).trans (hh q)⟩
  have wi:InjOn h.W complexUnitDisk:=by
    intro b hb c hc eq
    have e:h.disk ⟨b,hb⟩=h.disk ⟨c,hc⟩:=Subtype.ext ((h.chart_agrees ⟨b,hb⟩).trans (eq.trans (h.chart_agrees ⟨c,hc⟩).symm))
    exact congrArg Subtype.val (h.disk.injective e)
  have inj:InjOn v I':=by
    intro b hb c hc eq
    have e:Y b=Y c:=(line b hb).trans ((congrArg (fun q:ℝ=>q • m) eq).trans (line c hc).symm)
    have ep:=wi (h.forward_maps (disk hb)) (h.forward_maps (disk hc)) e
    exact Complex.ofReal_injective (((h.inverse_on _ (disk hb)).1).symm.trans ((congrArg h.backward ep).trans (h.inverse_on _ (disk hc)).1))
  have cd(r:ℝ)(hr:r∈I'):DifferentiableAt ℝ Y r:=by
    have hp:HasDerivAt (fun b:ℝ=>h.forward (b:ℂ)) (deriv h.forward (r:ℂ)) r:=(h.forward_analytic _ (disk hr)).differentiableAt.hasDerivAt.comp_ofReal
    exact (((h.geometry _ (h.forward_maps (disk hr))).1.1.differentiableAt (by norm_num)).comp r hp.differentiableAt)
  have dv(r:ℝ)(hr:r∈I'):DifferentiableAt ℝ v r:=(cd r hr).inner ℝ (differentiableAt_const m)
  have cv:ContinuousOn v I':=fun r hr=>(dv r hr).continuousAt.continuousWithinAt
  have zero:(0:ℝ)∈I':=by norm_num [I']
  obtain ⟨r,hr,b,tb,eq⟩:=h.marked
  have rI:r∈I':=⟨by linarith [hr.1],hr.2⟩
  have mon:StrictMonoOn v I':=by
    rcases cv.strictMonoOn_of_injOn_Ioo (by norm_num) inj with pos|neg
    · exact pos
    · have bad:=neg zero rI hr.1
      have p0:v 0=t:=by change inner ℝ (h.W (h.forward ((0:ℝ):ℂ))) m=t;rw [Complex.ofReal_zero,h.at_zero,hh]
      have p1:v r=b:=by change inner ℝ (h.W (h.forward (r:ℂ))) m=b;rw [eq,hh]
      rw [p0,p1] at bad
      exact (lt_asymm tb bad).elim
  refine ⟨imageV,cv,mon,?_⟩
  intro r hr
  have germ:Y=ᶠ[𝓝 r] fun b=>v b • m:=Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) (fun b hb=>line b hb)
  have yd:HasDerivAt Y (deriv v r • m) r:=((dv r hr).hasDerivAt.smul_const m).congr_of_eventuallyEq germ
  have nonneg:0≤deriv v r:=by
    have eq:=derivWithin_of_mem_nhds (f:=v) (isOpen_Ioo.mem_nhds hr)
    rw [←eq];exact mon.monotoneOn.derivWithin_nonneg
  have pin:deriv h.forward (r:ℂ)≠0:=by
    have idg:h.backward ∘ h.forward=ᶠ[𝓝 (r:ℂ)] id:=Filter.eventually_of_mem (isOpen_ball.mem_nhds (disk hr)) (fun z hz=>(h.inverse_on z hz).1)
    have chain:=((h.backward_analytic _ (h.forward_maps (disk hr))).differentiableAt.hasDerivAt.comp (r:ℂ) (h.forward_analytic _ (disk hr)).differentiableAt.hasDerivAt).unique
      ((hasDerivAt_id (r:ℂ)).congr_of_eventuallyEq idg)
    intro e
    rw [e,mul_zero] at chain
    exact zero_ne_one chain
  have wd:=((h.geometry _ (h.forward_maps (disk hr))).1.1.differentiableAt (by norm_num)).hasFDerivAt
  have pd:HasDerivAt (fun b:ℝ=>h.forward (b:ℂ)) (deriv h.forward (r:ℂ)) r:=(h.forward_analytic _ (disk hr)).differentiableAt.hasDerivAt.comp_ofReal
  have e:((fderiv ℝ h.W (h.forward (r:ℂ))) (deriv h.forward (r:ℂ)))=deriv v r • m:=(wd.comp_hasDerivAt r pd).unique yd
  have nd:deriv v r≠0:=by
    intro zeroD
    rw [zeroD,zero_smul] at e
    exact pin ((h.geometry _ (h.forward_maps (disk hr))).2.2 (e.trans (map_zero _).symm))
  exact ⟨lt_of_le_of_ne nonneg nd.symm,yd⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TrueAxisDiameterParameter.real_height_is_a_positive_regular_parameter
