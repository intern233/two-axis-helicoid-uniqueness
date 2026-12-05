import TwoAxisHelicoid.PaperFilledAffinePlanesShareDirection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology RealInnerProductSpace

/-- Translating a point of a closed union of parallel planes within its
own plane preserves membership. It suffices to know plane saturation
only at the original generating points, before closure. -/
theorem closure_of_planes_with_one_normal {D:Set E3} {n:E3} (un:‖n‖=1)
    (planes:∀ x∈D, ∀ y:E3,inner ℝ n y=inner ℝ n x → y∈closure D) :
    ∃ T:Set ℝ, IsClosed T ∧ closure D={x:E3 | inner ℝ n x∈T} := by
  have sat (x:E3) (hx:x∈closure D) (y:E3) (eq:inner ℝ n y=inner ℝ n x) : y∈closure D := by
    let w:=y-x
    let f (q:E3):=q+w
    have cont:Continuous f:=continuous_id.add continuous_const
    have zero:inner ℝ n w=0:=by rw [show w=y-x from rfl,inner_sub_right,eq,sub_self]
    have img:∀q∈D, f q∈closure D:=fun q hq=>planes q hq (f q) (by
      change inner ℝ n (q+w)=_
      rw [inner_add_right,zero,add_zero])
    have mem:f x∈closure D:=closure_minimal img (isClosed_closure.preimage cont) hx
    simpa only [f,w,add_sub_cancel] using mem
  let T:Set ℝ:={t | t • n∈closure D}
  have tc:IsClosed T:=isClosed_closure.preimage (continuous_id.smul continuous_const)
  have nn:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,un,one_pow]
  have normal (t:ℝ):inner ℝ n (t • n)=t:=by rw [real_inner_smul_right,nn,mul_one]
  refine ⟨T,tc,?_⟩
  ext x
  exact ⟨fun hx=>sat x hx _ (normal _), fun h=>sat _ h x (normal _).symm⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closure_of_planes_with_one_normal
