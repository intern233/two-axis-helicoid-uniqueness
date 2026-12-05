import TwoAxisHelicoid.PaperTheActualHorizontalProjectionIsALocalChartOnEveryTransverseMaterialSheet
import Mathlib.Analysis.SpecialFunctions.PolarCoord
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex
open scoped Topology RealInnerProductSpace
/-- Recover each nearby original material point by its physical polar
coordinates. Interior points of a polar rectangle therefore lie in the
actual material interior of its image. -/
theorem a_genuine_semicircular_material_section_contains_a_neighborhood_of_each_interior_point
    {M:Type*}[TopologicalSpace M](P:M→ℂ)(cp:Continuous P)(G:ℝ×ℝ→M)(cg:Continuous G)
    {B:ℝ}(bp:0<B)
    (proj:∀r≥B,∀t∈Icc (0:ℝ) 1,P (G (r,t))=(r:ℂ)*Complex.exp (((Real.pi*t:ℝ):ℂ)*Complex.I))
    (inj:∀r≥B,∀t∈Icc (0:ℝ) 1,∃U∈𝓝 (G (r,t)),InjOn P U)
    (T:ℝ)(r:ℝ)(rr:r∈Ioo B T)(t:ℝ)(tt:t∈Ioo (0:ℝ) 1):
    G (r,t)∈interior (G '' (Icc B T ×ˢ Icc 0 1)):=by
  let e:=Complex.polarCoord
  have polar(a u:ℝ):e.symm (a,Real.pi*u)=(a:ℂ)*Complex.exp (((Real.pi*u:ℝ):ℂ)*Complex.I):=by
    rw [Complex.polarCoord_symm_apply,Complex.exp_mul_I]
    push_cast
    rfl
  let p:=G (r,t)
  have target:(r,Real.pi*t)∈e.target:=by
    change 0<r ∧ -Real.pi<Real.pi*t ∧ Real.pi*t<Real.pi
    exact ⟨bp.trans rr.1,by nlinarith only [Real.pi_pos,mul_pos Real.pi_pos tt.1],
      by simpa only [mul_one] using mul_lt_mul_of_pos_left tt.2 Real.pi_pos⟩
  have coord:P p=e.symm (r,Real.pi*t):=(proj _ rr.1.le _ ⟨tt.1.le,tt.2.le⟩).trans (polar _ _).symm
  have src:P p∈e.source:=coord ▸ e.map_target target
  have value:e (P p)=(r,Real.pi*t):=by rw [coord,e.right_inv target]
  let d:=fun q:M=>((e (P q)).1,(e (P q)).2/Real.pi)
  have atP:d p=(r,t):=by simp [d,value,Real.pi_ne_zero]
  have ce:ContinuousAt (fun q=>e (P q)) p:=(e.continuousAt src).comp cp.continuousAt
  have cd:ContinuousAt d p:=ce.fst.prodMk (ce.snd.div_const Real.pi)
  obtain ⟨U,un,inU⟩:=inj r rr.1.le t ⟨tt.1.le,tt.2.le⟩
  have ret:G (d p)=p:=congrArg G atP
  have gnear:∀ᶠ q in 𝓝 p,G (d q)∈U:=(cg.continuousAt.comp cd) (by change U∈𝓝 (G (d p));rw [ret];exact un)
  have dnear:∀ᶠ q in 𝓝 p,d q∈Ioo B T ×ˢ Ioo 0 1:=cd
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (atP.symm ▸ (show (r,t)∈Ioo B T ×ˢ Ioo 0 1 from ⟨rr,tt⟩)))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [un,gnear,dnear,cp.continuousAt (e.open_source.mem_nhds src)] with q qu gu dq qs
  obtain ⟨⟨lo,hi⟩,⟨le0,le1⟩⟩:=dq
  refine ⟨d q,⟨⟨lo.le,hi.le⟩,⟨le0.le,le1.le⟩⟩,inU gu qu ?_⟩
  change P (G ((d q).1,(d q).2))=P q
  rw [proj _ lo.le _ ⟨le0.le,le1.le⟩,←polar]
  have param:((d q).1,Real.pi*(d q).2)=e (P q):=by
    apply Prod.ext
    · rfl
    · change Real.pi*((e (P q)).2/Real.pi)=(e (P q)).2
      field_simp
  rw [param,e.left_inv qs]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_semicircular_material_section_contains_a_neighborhood_of_each_interior_point
