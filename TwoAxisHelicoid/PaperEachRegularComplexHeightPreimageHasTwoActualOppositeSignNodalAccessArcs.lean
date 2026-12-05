import TwoAxisHelicoid.PaperBoundaryPointsAccessibleByArbitraryArcsCanBeJoinedInsideEveryConnectedPlanarNodalDomain
import Mathlib.Topology.IsLocalHomeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology

/-- A local complex coordinate at one material point provides a
genuine one-sided access arc into one signed nodal component. An
arbitrary planar parametrization by a homeomorphism is allowed. -/
theorem each_regular_complex_height_sample_has_genuine_arcs_entering_a_positive_and_a_negative_nodal_component
    (H:Schoenflies.Plane→ℂ)(p:Schoenflies.Plane)(reg:IsLocalHomeomorphOn H {p})
    (σ:ℝ)(unit:|σ|=1):
    let U:={z:Schoenflies.Plane|0<σ*((H z).re-(H p).re)}
    ∃a∈U,∃A:Set Schoenflies.Plane,Schoenflies.IsArcBetween A p a ∧ A\{p}⊆connectedComponentIn U a:=by
  intro U
  obtain ⟨e,ps,eq⟩:=reg p (mem_singleton _)
  have ep:e p=H p:=(congrFun eq p).symm
  obtain ⟨d,dp,near⟩:=Metric.isOpen_iff.mp e.open_target _ (e.map_source ps)
  let t:=d/2
  have tp:0<t:=half_pos dp
  let L:=fun v:ℝ=>e p+((σ*t*v:ℝ):ℂ)
  let g:=fun v:ℝ=>e.symm (L v)
  let A:=g '' Icc (0:ℝ) 1
  have CL:Continuous L:=by dsimp only [L];fun_prop
  have tgt(v:ℝ)(vI:v∈Icc (0:ℝ) 1):L v∈e.target:=by
    apply near
    rw [mem_ball,dist_eq_norm,show L v-e p=((σ*t*v:ℝ):ℂ) from add_sub_cancel_left _ _,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,unit,one_mul,abs_of_pos tp,abs_of_nonneg vI.1]
    exact (mul_le_of_le_one_right tp.le vI.2).trans_lt (half_lt_self dp)
  have cg:ContinuousOn g (Icc (0:ℝ) 1):=e.continuousOn_symm.comp CL.continuousOn tgt
  have value(v:ℝ)(vI:v∈Icc (0:ℝ) 1):H (g v)=L v:=(congrFun eq _).trans (e.right_inv (tgt v vI))
  have sn:σ≠0:=by intro z;rw [z,abs_zero] at unit;norm_num at unit
  have inj:InjOn g (Icc (0:ℝ) 1):=by
    intro v vi u ui same
    have law: L v=L u:=(value v vi).symm.trans ((congrArg H same).trans (value u ui))
    have eqv:σ*t*v=σ*t*u:=Complex.ofReal_injective (add_left_cancel law)
    exact mul_left_cancel₀ (mul_ne_zero sn tp.ne') eqv
  have g0:g 0=p:=by dsimp [g,L];simp [e.left_inv ps]
  have side(v:ℝ)(vi:v∈Ioc (0:ℝ) 1):g v∈U:=by
    change 0<σ*((H (g v)).re-(H p).re)
    rw [value v ⟨vi.1.le,vi.2⟩]
    simp only [L,ep,Complex.add_re,Complex.ofReal_re,add_sub_cancel_left]
    calc 0<σ^2*t*v:=mul_pos (mul_pos (sq_pos_of_ne_zero sn) tp) vi.1
         _=_:=by ring
  have one: (1:ℝ)∈Ioc (0:ℝ) 1:=⟨zero_lt_one,le_rfl⟩
  have cn:IsPreconnected (g '' Ioc (0:ℝ) 1):=isPreconnected_Ioc.image g (cg.mono Ioc_subset_Icc_self)
  have sub:g '' Ioc (0:ℝ) 1⊆U:=by rintro _ ⟨v,vi,rfl⟩;exact side v vi
  have cell:=cn.subset_connectedComponentIn (mem_image_of_mem g one) sub
  refine ⟨g 1,side 1 one,A,⟨g,cg,inj,rfl,g0,rfl⟩,?_⟩
  rintro z ⟨⟨v,vi,rfl⟩,notp⟩
  apply cell
  refine ⟨v,⟨vi.1.lt_of_ne ?_,vi.2⟩,rfl⟩
  intro eqv
  exact notp (eqv ▸ g0)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_regular_complex_height_sample_has_genuine_arcs_entering_a_positive_and_a_negative_nodal_component
