import TwoAxisHelicoid.PaperEachRegularExactComplexHeightPreimageUsesADistinctPairOfSignedPlanarNodalDomains
import TwoAxisHelicoid.PaperAllHeightPowerCharts
import Mathlib.Analysis.Complex.Polynomial.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Metric Function
open scoped Topology

/-- A positive-degree local power chart, including a critical chart of
arbitrarily high order, supplies a concrete simple access arc on either
chosen sign of the real height. -/
theorem a_positive_degree_local_height_power_chart_has_access_arcs_in_both_signed_nodal_domains
    (H:Schoenflies.Plane→ℂ)(p:Schoenflies.Plane)(e:OpenPartialHomeomorph Schoenflies.Plane ℂ)
    (ps:p∈e.source)(ez:e p=0){n:ℕ}(np:0<n)
    (power:∀ᶠ q in 𝓝 p,(H q).re=(H p).re+(e q^n).re)
    (σ:ℝ)(unit:|σ|=1):
    let U:={z:Schoenflies.Plane | 0 < σ*((H z).re-(H p).re)}
    ∃a∈U,∃A:Set Schoenflies.Plane,Schoenflies.IsArcBetween A p a ∧ A\{p}⊆connectedComponentIn U a:=by
  intro U
  obtain ⟨k,root⟩:=IsAlgClosed.exists_pow_nat_eq (σ:ℂ) np
  have sn:σ≠0:=by intro z;rw [z,abs_zero] at unit;norm_num at unit
  have kn:k≠0:=by intro z;rw [z,zero_pow np.ne'] at root;exact sn (Complex.ofReal_injective root.symm)
  let ray:=fun x:ℝ=>(x:ℂ)*k
  have cc:Continuous ray:=Complex.continuous_ofReal.mul continuous_const
  have rz:ray 0=0:=by simp [ray]
  have et:(0:ℂ)∈e.target:=ez ▸ e.map_source ps
  have e0:e.symm 0=p:=by rw [←ez,e.left_inv ps]
  have at0:Tendsto (e.symm ∘ ray) (𝓝 0) (𝓝 p):=by
    simpa only [Function.comp_apply,rz,e0] using ((e.symm.continuousAt et).tendsto.comp (rz ▸ cc.continuousAt.tendsto))
  have ray0:Tendsto ray (𝓝 0) (𝓝 0):=rz ▸ cc.continuousAt.tendsto
  have near0:∀ᶠ v:ℝ in 𝓝 0,ray v∈e.target ∧ (H (e.symm (ray v))).re=(H p).re+(e (e.symm (ray v))^n).re:=by
    filter_upwards [ray0 (e.open_target.mem_nhds et),at0 power] with v vt ve
    exact ⟨vt,ve⟩
  obtain ⟨d,dp,near⟩:=Metric.mem_nhds_iff.mp near0
  let t:=d/2
  have tp:0<t:=half_pos dp
  let L:=fun v:ℝ=>ray (t*v)
  let g:=fun v:ℝ=>e.symm (L v)
  let A:=g '' Icc (0:ℝ) 1
  have ok(v:ℝ)(vi:v∈Icc (0:ℝ) 1):L v∈e.target ∧ (H (g v)).re=(H p).re+(e (g v)^n).re:=by
    apply near
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg tp.le vi.1)]
    exact (mul_le_of_le_one_right tp.le vi.2).trans_lt (half_lt_self dp)
  have ccL:Continuous L:=cc.comp (continuous_const.mul continuous_id)
  have cg:ContinuousOn g (Icc (0:ℝ) 1):=e.continuousOn_symm.comp ccL.continuousOn (fun v hv=>(ok v hv).1)
  have back(v:ℝ)(vI:v∈Icc (0:ℝ) 1):e (g v)=L v:=e.right_inv (ok v vI).1
  have inj:InjOn g (Icc (0:ℝ) 1):=by
    intro v vi u ui same
    have law:L v=L u:=(back v vi).symm.trans ((congrArg e same).trans (back u ui))
    have eql:((t*v:ℝ):ℂ)=((t*u:ℝ):ℂ):=mul_right_cancel₀ kn law
    exact mul_left_cancel₀ tp.ne' (Complex.ofReal_injective eql)
  have g0:g 0=p:=by dsimp [g,L];rw [mul_zero,rz,e0]
  have side(v:ℝ)(vi:v∈Ioc (0:ℝ) 1):g v∈U:=by
    have fi:v∈Icc (0:ℝ) 1:=⟨vi.1.le,vi.2⟩
    change 0<σ*((H (g v)).re-(H p).re)
    rw [(ok v fi).2,back v fi,add_sub_cancel_left]
    change 0<σ*((((t*v:ℝ):ℂ)*k)^n).re
    rw [mul_pow,root,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
    calc 0<σ^2*(t*v)^n:=mul_pos (sq_pos_of_ne_zero sn) (pow_pos (mul_pos tp vi.1) n)
         _=_:=by ring
  have one:(1:ℝ)∈Ioc (0:ℝ) 1:=⟨zero_lt_one,le_rfl⟩
  have cn:=isPreconnected_Ioc.image g (cg.mono Ioc_subset_Icc_self)
  have sub:g '' Ioc (0:ℝ) 1⊆U:=by rintro _ ⟨v,vi,rfl⟩;exact side v vi
  have cell:=cn.subset_connectedComponentIn (mem_image_of_mem g one) sub
  refine ⟨g 1,side 1 one,A,⟨g,cg,inj,rfl,g0,rfl⟩,?_⟩
  rintro z ⟨⟨v,vi,rfl⟩,notp⟩
  apply cell
  refine ⟨v,⟨vi.1.lt_of_ne ?_,vi.2⟩,rfl⟩
  intro eqv
  exact notp (eqv ▸ g0)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_degree_local_height_power_chart_has_access_arcs_in_both_signed_nodal_domains
