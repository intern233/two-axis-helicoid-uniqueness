import TwoAxisHelicoid.PaperSpinCylinderDeckDescent
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
local notation "R2" => ℝ × ℝ

theorem spinCollar_uniform_strip {P:R2→Prop} (near:∀x:ℝ,∀ᶠ p in 𝓝 (x,(0:ℝ)),P p)
    (deck:∀(m:ℤ) (p:R2),P p→P (spinCylinderTranslate m p)) :
    ∃a:ℝ,0<a ∧ ∀p:R2,|p.2|<a→P p := by
  let U:=interior {p:R2 | P p}
  have all0:Icc (0:ℝ) 1 ×ˢ ({0}:Set ℝ)⊆U:=by
    rintro ⟨x,s⟩ ⟨_,hs⟩
    obtain rfl:s=0:=hs
    exact mem_interior_iff_mem_nhds.mpr (near x)
  obtain ⟨u,v,_,vo,inc,zero,inside⟩:=generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior all0
  obtain ⟨a,ap,ball⟩:=Metric.mem_nhds_iff.mp (vo.mem_nhds (zero (mem_singleton 0)))
  refine ⟨a,ap,?_⟩
  rintro ⟨x,s⟩ sm
  let n:=⌊x⌋
  let x':=x-(n:ℝ)
  have bx:x'∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr (Int.floor_le x),(Int.fract_lt_one x).le⟩
  have vs:s∈v:=ball (by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using sm)
  have P0:P (x',s):=interior_subset (inside ⟨inc bx,vs⟩)
  have eq:spinCylinderTranslate n (x',s)=(x,s):=Prod.ext (by dsimp [spinCylinderTranslate,x'];ring) rfl
  exact eq ▸ deck n (x',s) P0

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCollar_uniform_strip
