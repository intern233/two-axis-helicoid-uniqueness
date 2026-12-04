import TwoAxisHelicoid.PaperUniformPhysicalPathConcatenation
import TwoAxisHelicoid.PaperStatements
import Mathlib.Topology.Connected.Clopen

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology NNReal

/-- Uniform ambient Lipschitz joining of any two nearby original
samples, throughout a uniformly positive-height part of the actual
image. -/
def UniformPositivePhysicalJoin {M:Type*} (X:ℕ→M→E3)(l:Filter ℕ)(H:E3→ℝ)(x y:E3):Prop:=
  ∃(r δ:ℝ)(K:ℝ≥0),0<r ∧ 0<δ ∧ ∀ᶠ j in l,∀p q:M,dist (X j p) x<r→dist (X j q) y<r→
    ∃γ:unitInterval→E3,LipschitzWith K γ ∧ γ 0=X j p ∧ γ 1=X j q ∧ ∀t,γ t∈range (X j) ∧ δ≤H (γ t)

theorem UniformPositivePhysicalJoin.nearby {M:Type*}{X:ℕ→M→E3}{l:Filter ℕ}{H:E3→ℝ}{x y:E3}
    (j:UniformPositivePhysicalJoin X l H x y):
    ∃r:ℝ,0<r ∧ ∀u v:E3,dist u x<r→dist v y<r→UniformPositivePhysicalJoin X l H u v:=by
  obtain ⟨r,δ,K,rp,dp,ev⟩:=j
  refine ⟨r/2,half_pos rp,?_⟩
  intro u v ux vy
  refine ⟨r/2,δ,K,half_pos rp,dp,?_⟩
  filter_upwards [ev] with k join p q pu qv
  exact join p q ((dist_triangle (X k p) u x).trans_lt (by linarith))
    ((dist_triangle (X k q) v y).trans_lt (by linarith))

theorem UniformPositivePhysicalJoin.trans {M:Type*}{X:ℕ→M→E3}{l:Filter ℕ}{H:E3→ℝ}{x y z:E3}
    (j₁:UniformPositivePhysicalJoin X l H x y)(j₂:UniformPositivePhysicalJoin X l H y z)
    (hit:∀r:ℝ,0<r→∀ᶠ k in l,∃p:M,dist (X k p) y<r):UniformPositivePhysicalJoin X l H x z:=by
  obtain ⟨a,δ,K,ap,dp,ev⟩:=j₁
  obtain ⟨b,ε,J,bp,ep,ev'⟩:=j₂
  have rp:=lt_min ap bp
  refine ⟨min a b,min δ ε,2*(K+J),rp,lt_min dp ep,?_⟩
  filter_upwards [ev,ev',hit _ rp] with k left right mid p q hp hq
  obtain ⟨v,near⟩:=mid
  obtain ⟨f,lf,f0,f1,fi⟩:=left p v (hp.trans_le (min_le_left _ _)) (near.trans_le (min_le_left _ _))
  obtain ⟨g,lg,g0,g1,gi⟩:=right v q (near.trans_le (min_le_right _ _)) (hq.trans_le (min_le_right _ _))
  obtain ⟨h,lh,h0,h1,part⟩:=physical_lipschitz_path_concatenation f g lf lg (f1.trans g0.symm)
  refine ⟨h,lh,h0.trans f0,h1.trans g1,?_⟩
  intro t
  rcases part (mem_range_self t) with ⟨i,eq⟩|⟨i,eq⟩
  · exact eq ▸ ⟨(fi i).1,(min_le_left δ ε).trans (fi i).2⟩
  · exact eq ▸ ⟨(gi i).1,(min_le_right δ ε).trans (gi i).2⟩

/-- On a connected part of the limit, uniform local physical joins
give a uniform positive-height join of any specified two points. The
bound may depend on the two points. -/
theorem connected_uniform_positive_physical_joins {M:Type*}(X:ℕ→M→E3)(l:Filter ℕ)(H:E3→ℝ)
    (U:Set E3)(conn:IsPreconnected U)
    (hits:∀x∈U,∀r:ℝ,0<r→∀ᶠ j in l,∃p:M,dist (X j p) x<r)
    (around:∀x∈U,UniformPositivePhysicalJoin X l H x x):
    ∀x∈U,∀y∈U,UniformPositivePhysicalJoin X l H x y:=by
  intro x hx y hy
  let _ : PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp conn
  let G: Set U:={z|UniformPositivePhysicalJoin X l H x z}
  have op:IsOpen G:=by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r,rp,nb⟩:=(show UniformPositivePhysicalJoin X l H x z from hz).nearby
    exact ⟨r,rp,fun w hw=>nb x w (by simpa only [dist_self] using rp) (mem_ball.mp hw)⟩
  have oc:IsOpen Gᶜ:=by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r,rp,nb⟩:=(around z z.property).nearby
    refine ⟨r,rp,?_⟩
    intro w hw joined
    have wz:=nb w z (mem_ball.mp hw) (by simpa only [dist_self] using rp)
    exact hz ((show UniformPositivePhysicalJoin X l H x w from joined).trans wz (hits w w.property))
  have full:=IsClopen.eq_univ ⟨isOpen_compl_iff.mp oc,op⟩ ⟨⟨x,hx⟩,around x hx⟩
  exact Set.eq_univ_iff_forall.mp full ⟨y,hy⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_uniform_positive_physical_joins
