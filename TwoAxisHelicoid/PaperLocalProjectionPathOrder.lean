import TwoAxisHelicoid.PaperMultiplicativeLeafDiskLifts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

/-- Two lifts of the same path to a local projection preserve their
strict initial height order whenever projection and height jointly
separate physical points. -/
theorem same_projection_paths_preserve_height_order {M:Type*}[TopologicalSpace M][T2Space M]
    (P:M→ℂ)(h:M→ℝ)(ch:Continuous h)(U:Set M)(op:IsOpen U)(loc:IsLocalHomeomorphOn P U)
    (separate:∀u v:M,P u=P v → h u=h v → u=v)
    (a b:C(unitInterval,M))(au:∀t,a t∈U)(bu:∀t,b t∈U)(eq:∀t,P (a t)=P (b t))
    (ord:h (a 0) < h (b 0)) : ∀t,h (a t) < h (b t):=by
  let A:unitInterval→U:=fun t=>⟨a t,au t⟩
  let B:unitInterval→U:=fun t=>⟨b t,bu t⟩
  have ca:Continuous A:=a.continuous.subtype_mk _
  have cb:Continuous B:=b.continuous.subtype_mk _
  have apart(t:unitInterval):h (a t)≠h (b t):=by
    intro e
    have same:A=B:=(T2Space.isSeparatedMap (fun v:U=>P v)).eq_of_comp_eq
      (local_homeomorph_on_open_domain op loc).isLocallyInjective ca cb
      (funext fun t=>eq t) t (Subtype.ext (separate _ _ (eq t) e))
    have h0:a 0=b 0:=congrArg Subtype.val (congrFun same 0)
    exact ord.ne (congrArg h h0)
  let d(t:unitInterval):=h (b t)-h (a t)
  have cd:Continuous d:=(ch.comp b.continuous).sub (ch.comp a.continuous)
  intro t
  by_contra! bad
  have zero:(0:ℝ)∈range d:=(isPreconnected_range cd).ordConnected.out
    (mem_range_self t) (mem_range_self 0) ⟨sub_nonpos.mpr bad,sub_nonneg.mpr ord.le⟩
  obtain ⟨r,er⟩:=zero
  exact apart r (sub_eq_zero.mp er).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.same_projection_paths_preserve_height_order
