import TwoAxisHelicoid.PaperSpinLocalPlaneTranslations
import Mathlib.Geometry.Manifold.LocalDiffeomorph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
variable (c:PartialDiffeomorph Rp Rp Y ℂ ∞)
variable (f:ℂ ≃ₘ^∞⟮Rp,Rp⟯ ℂ)

def spinChartAct (x:Y):Y:=open Classical in if x∈c.source then c.symm (f (c x)) else x

omit [T2Space Y] in
theorem spinChartAct_in {x:Y} (hx:x∈c.source):spinChartAct c f x=c.symm (f (c x)):=by simp [spinChartAct,hx]
omit [T2Space Y] in
theorem spinChartAct_out {x:Y} (hx:x∉c.source):spinChartAct c f x=x:=by simp [spinChartAct,hx]

theorem spinDiffeo_inverse_fixed {K:Set ℂ} (fixed:∀ z∉K,f z=z) {z:ℂ} (outside:z∉K):f.symm z=z:=by
  apply f.injective
  exact (f.apply_symm_apply z).trans (fixed z outside).symm

theorem spinDiffeo_maps_target {K U:Set ℂ} (kU:K⊆U) (fixed:∀ z∉K,f z=z) {z:ℂ} (inside:z∈U):f z∈U:=by
  by_contra off
  have nk:f z∉K:=fun h=>off (kU h)
  have eq:f z=z:=f.injective (fixed (f z) nk)
  rw [eq] at off
  exact off inside

theorem spinChartAct_smooth {K:Set ℂ} (compact:IsCompact K) (kt:K⊆c.target)
    (fixed:∀ z∉K,f z=z):ContMDiff Rp Rp ∞ (spinChartAct c f) := by
  let L:=c.symm '' K
  have cl:IsCompact L:=compact.image_of_continuousOn (c.symm.toOpenPartialHomeomorph.continuousOn.mono kt)
  have ls:L⊆c.source:=by rintro _ ⟨z,h,rfl⟩;exact c.map_target (kt h)
  have exterior (x:Y) (off:x∉L):spinChartAct c f x=x:=by
    by_cases h:x∈c.source
    · have nk:c x∉K:=fun k=>off ⟨c x,k,c.left_inv h⟩
      rw [spinChartAct_in c f h,fixed (c x) nk]
      exact c.left_inv h
    · exact spinChartAct_out c f h
  intro x
  by_cases xs:x∈c.source
  · have act:f (c x)∈c.target:=spinDiffeo_maps_target f kt fixed (c.map_source xs)
    have c1:ContMDiffAt Rp Rp ∞ c x:=(c.contMDiffOn_toFun x xs).contMDiffAt (c.open_source.mem_nhds xs)
    have c2:ContMDiffAt Rp Rp ∞ c.symm (f (c x)):=(c.symm.contMDiffOn_toFun _ act).contMDiffAt (c.open_target.mem_nhds act)
    apply (c2.comp x ((f.contMDiff _).comp x c1)).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds xs] with y ys using spinChartAct_in c f ys
  · apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [cl.isClosed.isOpen_compl.mem_nhds (show x∉L from fun h=>xs (ls h))] with y hy using exterior y hy

omit [T2Space Y] in
theorem spinChartAct_inverse {K:Set ℂ} (kt:K⊆c.target) (fixed:∀ z∉K,f z=z) (x:Y):
    spinChartAct c f.symm (spinChartAct c f x)=x:=by
  by_cases h:x∈c.source
  · have act:=spinDiffeo_maps_target f kt fixed (c.map_source h)
    rw [spinChartAct_in c f h]
    calc _=c.symm (f.symm (c (c.symm (f (c x))))) := spinChartAct_in c f.symm (c.map_target act)
         _=c.symm (f.symm (f (c x))) := congrArg (fun z=>c.symm (f.symm z)) (c.right_inv act)
         _=c.symm (c x) := congrArg (fun z=>c.symm z) (f.symm_apply_apply _)
         _=x := c.left_inv h
  · rw [spinChartAct_out c f h,spinChartAct_out c f.symm h]

/-- Extend a compactly supported coordinate diffeomorphism by identity
on the entire surface, with its actual inverse. -/
def spinExtendChartDiffeomorphism {K:Set ℂ} (compact:IsCompact K) (kt:K⊆c.target)
    (fixed:∀ z∉K,f z=z):Y ≃ₘ^∞⟮Rp,Rp⟯ Y where
  toFun:=spinChartAct c f
  invFun:=spinChartAct c f.symm
  left_inv:=spinChartAct_inverse c f kt fixed
  right_inv:=spinChartAct_inverse c f.symm kt (fun _ h=>spinDiffeo_inverse_fixed f fixed h)
  contMDiff_toFun:=spinChartAct_smooth c f compact kt fixed
  contMDiff_invFun:=spinChartAct_smooth c f.symm compact kt (fun _ h=>spinDiffeo_inverse_fixed f fixed h)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinExtendChartDiffeomorphism
