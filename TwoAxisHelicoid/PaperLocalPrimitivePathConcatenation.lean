import TwoAxisHelicoid.PaperContinuousLocalPrimitivePeriods
import Mathlib.Topology.Path
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology
noncomputable section
namespace LocalComplexPrimitiveSystem
variable {M ι:Type*} [TopologicalSpace M] (A:LocalComplexPrimitiveSystem M ι)

theorem increment_path_of_interval_development {x y:M} (p:Path x y) {f:unitInterval→ℂ}
    (hf:A.Develops p f):A.pathIncrement p.extend 0 1=f 1-f 0:=by
  obtain ⟨g,hg⟩:=A.exists_development p.extend p.extend.continuous 0
  have D:=A.development_comp hg (continuous_subtype_val:Continuous (Subtype.val:unitInterval→ℝ))
  have eq:(p.extend:ℝ→M) ∘ (Subtype.val:unitInterval→ℝ)=p:=funext p.extend_extends'
  rw [eq] at D
  rw [A.increment_of_development _ hg]
  exact A.development_difference D hf 0 1

theorem increment_path_refl (x:M):A.pathIncrement (Path.refl x).extend 0 1=0:=by
  apply (A.increment_path_of_interval_development _ (f:=fun _=>0) ?_).trans (sub_self _)
  intro i u _
  exact Filter.Eventually.of_forall (fun _=>rfl)

theorem increment_path_trans {x y z:M} (p:Path x y) (q:Path y z):
    A.pathIncrement (p.trans q).extend 0 1=A.pathIncrement p.extend 0 1+A.pathIncrement q.extend 0 1:=by
  let h:=(p.trans q).extend
  obtain ⟨f,hf⟩:=A.exists_development h h.continuous 0
  let L:C(unitInterval,ℝ):=⟨fun t=>(t:ℝ)/2,continuous_subtype_val.div_const _⟩
  let R:C(unitInterval,ℝ):=⟨fun t=>((t:ℝ)+1)/2,(continuous_subtype_val.add continuous_const).div_const _⟩
  have leq:(h:ℝ→M) ∘ L=p:=by
    funext t
    change (p.trans q).extend ((t:ℝ)/2)=p t
    rw [Path.extend_trans_of_le_half _ _ (by linarith [t.2.2]),show 2*((t:ℝ)/2)=t by ring]
    exact p.extend_extends' _
  have req:(h:ℝ→M) ∘ R=q:=by
    funext t
    change (p.trans q).extend (((t:ℝ)+1)/2)=q t
    rw [Path.extend_trans_of_half_le _ _ (by linarith [t.2.1]),show 2*(((t:ℝ)+1)/2)-1=t by ring]
    exact q.extend_extends' _
  have ldev:=A.development_comp hf L.continuous
  have rdev:=A.development_comp hf R.continuous
  rw [leq] at ldev
  rw [req] at rdev
  rw [A.increment_of_development h hf,A.increment_path_of_interval_development _ ldev,
    A.increment_path_of_interval_development _ rdev]
  change f 1-f 0=(f ((1:ℝ)/2)-f (0/2))+(f ((1+1)/2)-f ((0+1)/2))
  norm_num

end LocalComplexPrimitiveSystem
end
end TwoAxisHelicoid.Paper
