import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Geometry.Manifold.ChartedSpace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology

theorem spin_punctured_complex_disk_preconnected (a:ℂ) {r:ℝ} (rp:0<r):
    IsPreconnected (ball a r \ {a}) := by
  let U:Set (ℝ×ℝ):=Iio (Real.log r) ×ˢ univ
  let z:=fun (p:ℝ×ℝ)=>(p.1:ℂ)+(p.2:ℂ)*I
  let f:=fun p=>a+Complex.exp (z p)
  have uc:IsPreconnected U:=isPreconnected_Iio.prod isPreconnected_univ
  have cf:Continuous f:=continuous_const.add (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
  have image:f '' U=ball a r \ {a} := by
    ext b
    constructor
    · rintro ⟨p,hp,rfl⟩
      have h:p.1<Real.log r:=hp.1
      have re:(z p).re=p.1:=by simp [z]
      refine ⟨?_,?_⟩
      · change dist (a+Complex.exp (z p)) a<r
        rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_exp,re,←Real.exp_log rp]
        exact Real.exp_lt_exp.mpr h
      · change a+Complex.exp (z p)≠a
        exact fun e=>Complex.exp_ne_zero _ (add_eq_left.mp e)
    · rintro ⟨ball,ne⟩
      have zero:b-a≠0:=sub_ne_zero.mpr ne
      let w:=Complex.log (b-a)
      have small:‖b-a‖<r:=by simpa only [mem_ball,dist_eq_norm] using ball
      have re:w.re<Real.log r:=by rw [show w.re=Real.log ‖b-a‖ from Complex.log_re _];exact Real.log_lt_log (norm_pos_iff.mpr zero) small
      refine ⟨(w.re,w.im),⟨re,mem_univ _⟩,?_⟩
      change a+Complex.exp ((w.re:ℂ)+(w.im:ℂ)*I)=b
      rw [Complex.re_add_im,Complex.exp_log zero];abel
  exact image ▸ uc.image f cf.continuousOn

/-- Every complex-coordinate surface point has a neighborhood inside any
prescribed open set whose punctured neighborhood is connected. -/
theorem spin_punctured_coordinate_patch {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (U:Set Y) (op:IsOpen U) (p:Y) (pu:p∈U):
    ∃ N:Set Y,IsOpen N ∧ p∈N ∧ N⊆U ∧ IsPreconnected (N \ {p}) := by
  let c:=chartAt ℂ p
  have ps:p∈c.source:=mem_chart_source _ _
  have pt:=c.map_source ps
  have near:c.target ∩ c.symm ⁻¹' U∈𝓝 (c p):=inter_mem (c.open_target.mem_nhds pt)
    ((c.continuousAt_symm pt) (op.mem_nhds (by rw [c.left_inv ps];exact pu)))
  obtain ⟨r,rp,rb⟩:=Metric.mem_nhds_iff.mp near
  let D:=ball (c p) r
  let N:=c.symm '' D
  have dt:D⊆c.target:=fun _ d=>(rb d).1
  have opN:IsOpen N:=c.symm.isOpen_image_of_subset_source isOpen_ball dt
  have pn:p∈N:=⟨c p,mem_ball_self rp,c.left_inv ps⟩
  have nu:N⊆U:=by rintro _ ⟨z,zd,rfl⟩;exact (rb zd).2
  refine ⟨N,opN,pn,nu,?_⟩
  have image:c.symm '' (D \ {c p})=N \ {p}:=by
    ext y
    constructor
    · rintro ⟨z,⟨zd,ne⟩,rfl⟩
      refine ⟨⟨z,zd,rfl⟩,?_⟩
      intro h
      exact ne ((c.right_inv (dt zd)).symm.trans (congrArg c h))
    · rintro ⟨⟨z,zd,rfl⟩,ne⟩
      refine ⟨z,⟨zd,?_⟩,rfl⟩
      intro h
      exact ne ((congrArg c.symm h).trans (c.left_inv ps))
  rw [←image]
  exact (spin_punctured_complex_disk_preconnected (c p) rp).image _ (c.symm.continuousOn.mono (fun _ h=>dt h.1))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_punctured_coordinate_patch
