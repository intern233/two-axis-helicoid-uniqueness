import TwoAxisHelicoid.RegularGraphCoordinates
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Norm

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric
open scoped Topology ContDiff

/-- An ordinary closed coordinate square of positive size fits into any
prescribed neighborhood of a point of the complex plane. -/
theorem complex_square_in_neighborhood (x:ℂ) {U:Set ℂ} (near:U∈𝓝 x):
    ∃ r:ℝ,0<r ∧ ∃ f:C(unitInterval×unitInterval,ℂ),range f⊆U ∧
      ∀t,(f t).re=x.re+(2*(t.1:ℝ)-1)*r ∧ (f t).im=x.im+(2*(t.2:ℝ)-1)*r:=by
  obtain ⟨b,bp,sub⟩:=Metric.mem_nhds_iff.mp near
  let r:=b/3
  have rp:0<r:=div_pos bp (by norm_num)
  let w:=fun t:unitInterval×unitInterval=>(⟨(2*(t.1:ℝ)-1)*r,(2*(t.2:ℝ)-1)*r⟩:ℂ)
  have cw:Continuous w:=by
    let a:=fun t:unitInterval×unitInterval=>(2*(t.1:ℝ)-1)*r
    let b' :=fun t:unitInterval×unitInterval=>(2*(t.2:ℝ)-1)*r
    have ca:Continuous a:=by dsimp [a];fun_prop
    have cb:Continuous b':=by dsimp [b'];fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp (ca.prodMk cb)
  let f:C(unitInterval×unitInterval,ℂ):=⟨fun t=>x+w t,continuous_const.add cw⟩
  have bound(t:unitInterval):|(2*(t:ℝ)-1)*r|≤r:=by
    rw [abs_mul,abs_of_pos rp]
    have a:|2*(t:ℝ)-1|≤1:=abs_le.mpr ⟨by linarith [t.2.1],by linarith [t.2.2]⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right a rp.le
  refine ⟨r,rp,f,?_,fun _=>⟨rfl,rfl⟩⟩
  rintro _ ⟨t,rfl⟩
  apply sub
  change dist (x+w t) x<b
  rw [dist_eq_norm,add_sub_cancel_left]
  apply (norm_le_abs_re_add_abs_im _).trans_lt
  change |(2*(t.1:ℝ)-1)*r|+|(2*(t.2:ℝ)-1)*r|<b
  linarith only [bound t.1,bound t.2,show 2*r<b by dsimp [r];linarith]

/-- A regular planar immersion parametrizes an actual Euclidean square
inside any prescribed parameter neighborhood. Only the limiting parametrization
is differentiated. -/
theorem planar_chart_contains_physical_square {Y:ℂ→Fin 3→ℝ} {z:ℂ} (sm:ContDiffAt ℝ 1 Y z)
    (reg:Injective (fderiv ℝ Y z)) {W:Set ℂ} (near:W∈𝓝 z)
    (plane:∀ᶠ w in 𝓝 z,Y w 2=Y z 2):
    ∃ r:ℝ,0<r ∧ ∃ χ:C(unitInterval×unitInterval,ℂ),range χ⊆W ∧
      ∀p,Y (χ p) 0=Y z 0+(2*(p.1:ℝ)-1)*r ∧ Y (χ p) 1=Y z 1+(2*(p.2:ℝ)-1)*r ∧
        Y (χ p) 2=Y z 2:=by
  let P:=spatialGraphProjection 0 1
  let V:=P ∘ Y
  let D:=fderiv ℝ Y z
  let B:=P.comp D
  have ds:=sm.differentiableAt one_ne_zero
  have dV:HasFDerivAt V B z:=P.hasFDerivAt.comp z ds.hasFDerivAt
  have ht:((ContinuousLinearMap.proj 2 : (Fin 3→ℝ)→L[ℝ]ℝ).comp D)=0:=by
    have d:=((ContinuousLinearMap.proj 2 : (Fin 3→ℝ)→L[ℝ]ℝ).hasFDerivAt.comp z ds.hasFDerivAt).fderiv
    have s:(fun w=>Y w 2)=ᶠ[𝓝 z] fun _=>Y z 2:=plane
    exact d.symm.trans (s.fderiv_eq.trans (hasFDerivAt_const _ _).fderiv)
  have inject:Injective B:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply reg
    rw [map_zero]
    funext i
    fin_cases i
    · exact congrArg re hv
    · exact congrArg im hv
    · exact DFunLike.congr_fun ht v
  let B':=(LinearEquiv.ofBijective B.toLinearMap ⟨inject,LinearMap.injective_iff_surjective.mp inject⟩).toContinuousLinearEquiv
  have db:HasFDerivAt V (B':ℂ→L[ℝ]ℂ) z:=dV
  have sv:ContDiffAt ℝ 1 V z:=P.contDiff.contDiffAt.comp z sm
  let e:=sv.toOpenPartialHomeomorph V db one_ne_zero
  have zs:z∈e.source:=sv.mem_toOpenPartialHomeomorph_source db one_ne_zero
  have ez:e z=V z:=rfl
  have te:Tendsto e.symm (𝓝 (e z)) (𝓝 z):=by
    have h:=(e.symm.continuousAt (e.map_source zs)).tendsto
    rwa [e.left_inv zs] at h
  have U:e.target ∩ e.symm ⁻¹' (W ∩ {w|Y w 2=Y z 2})∈𝓝 (e z):=
    inter_mem (e.open_target.mem_nhds (e.map_source zs)) (te (inter_mem near plane))
  obtain ⟨r,rp,f,into,coords⟩:=complex_square_in_neighborhood (e z) U
  let χ:C(unitInterval×unitInterval,ℂ):=⟨e.symm ∘ f,e.symm.continuousOn.comp_continuous f.continuous (fun t=>(into (mem_range_self t)).1)⟩
  refine ⟨r,rp,χ,?_,?_⟩
  · rintro _ ⟨p,rfl⟩;exact (into (mem_range_self p)).2.1
  · intro p
    have ef:V (χ p)=f p:=e.right_inv (into (mem_range_self p)).1
    exact ⟨(congrArg re ef).trans (coords p).1,(congrArg im ef).trans (coords p).2,(into (mem_range_self p)).2.2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.planar_chart_contains_physical_square

