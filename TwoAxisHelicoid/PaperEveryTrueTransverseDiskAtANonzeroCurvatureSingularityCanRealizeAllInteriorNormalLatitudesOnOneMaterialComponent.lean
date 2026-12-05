import TwoAxisHelicoid.PaperEverySelectedOriginalBlowdownCanTrackArbitraryVaryingUnitNormalsAtOneGenuineCurvatureSingularityWithoutRefinement
import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- At every nonzero actual singularity, one transverse disk containing
all sufficiently close original samples simultaneously realizes every
prescribed angular cap. On that same disk every latitude away from the
poles occurs exactly, for every choice of unit axis. -/
theorem one_genuine_transverse_disk_near_any_nonzero_blowdown_singularity_simultaneously_realizes_all_interior_normal_latitudes
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (a:ℕ→ℝ) (ap:∀i,0<a i) (shrink:Tendsto a atTop (𝓝 0))
    (x:E3) (nz:x≠0) (blowup:∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,
      a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (R:ℝ) (rp:0<R) (small:R≤‖x‖/2) (ε:ℝ) (ep:0<ε):
    ∃h>0,∀ᶠ i in atTop,∃t∈Ioo (R/2) R,∃p:s.carrier,
      let Y:=fun q=>a i • s.position q
      let X:=fun q=>a i • coordinateToEuclidean (s.position q)
      let D:=connectedComponentIn (X ⁻¹' ball x t) p
      TransverseDiskCutAt Y x t ∧ X p∈ball x h ∧
        (∀q:s.carrier,X q∈ball x h → q∈D) ∧
        (∀n:E3,‖n‖=1 → ∃q∈D,X q∈ball x h ∧ dist (N (coordinateToEuclidean (s.position q))) n<ε) ∧
        ∀n:E3,‖n‖=1 → ∀u∈Icc (-1+ε) (1-ε),∃q∈D,inner ℝ (N (coordinateToEuclidean (s.position q))) n=u:=by
  obtain ⟨η,hp,_,common⟩:=raw_singular_samples_in_one_original_disk
  let h:=η*R
  have positive:0<h:=mul_pos hp rp
  let X₀:=coordinateToEuclidean ∘ s.position
  have cn:Continuous (N ∘ X₀):=normal.continuous.comp_continuous
    (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous) (fun p=>hs ▸ ⟨p,rfl⟩)
  refine ⟨h,positive,?_⟩
  filter_upwards [common s ap shrink x nz blowup R rp small,
    all_oriented_normal_directions_are_uniformly_represented_in_each_spatial_neighborhood_of_a_true_blowdown_singularity
      s hs normal hS atTop a ap shrink x blowup (ball x h) (ball_mem_nhds _ positive) ε ep] with i disk net
  obtain ⟨t,it,p,geometry,base,capture⟩:=disk
  let X:=fun q=>a i • X₀ q
  let Y:=fun q=>a i • s.position q
  let D:=connectedComponentIn (X ⁻¹' ball x t) p
  have eq:coordinateToEuclidean ∘ Y=X:=funext fun z=>map_smul _ _ _
  change ∀q,(coordinateToEuclidean ∘ Y) q∈ball x h → q∈connectedComponentIn ((coordinateToEuclidean ∘ Y) ⁻¹' ball x t) p at capture
  rw [eq] at capture
  have base':X p∈ball x h:=eq ▸ base
  have get (n:E3)(un:‖n‖=1):∃q∈D,X q∈ball x h ∧ dist (N (X₀ q)) n<ε:=by
    obtain ⟨q,far,angle⟩:=net n un
    exact ⟨q,capture q far,far,angle⟩
  refine ⟨t,it,p,geometry,base',capture,get,?_⟩
  intro n un u hu
  obtain ⟨q,qd,_,near⟩:=get n un
  obtain ⟨w,wd,_,far⟩:=get (-n) (by rw [norm_neg,un])
  let f:=fun p=>inner ℝ (N (X₀ p)) n
  have cf:Continuous f:=cn.inner continuous_const
  have nn:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,un,one_pow]
  have estimate(v m:E3)(hh:dist v m<ε):|inner ℝ v n-inner ℝ m n|<ε:=by
    rw [←inner_sub_left]
    have bound:=abs_real_inner_le_norm (v-m) n
    rw [un,mul_one] at bound
    exact bound.trans_lt (dist_eq_norm v m ▸ hh)
  have above:=abs_lt.mp (estimate _ _ near)
  have below:=abs_lt.mp (estimate _ _ far)
  rw [nn] at above
  rw [inner_neg_left,nn] at below
  have interval:u∈Icc (f w) (f q):=by
    change inner ℝ (N (X₀ w)) n≤u ∧ u ≤ inner ℝ (N (X₀ q)) n
    constructor <;> linarith only [hu.1,hu.2,below.2,above.1]
  exact (show IsPreconnected D from isPreconnected_connectedComponentIn).intermediate_value wd qd cf.continuousOn interval
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_genuine_transverse_disk_near_any_nonzero_blowdown_singularity_simultaneously_realizes_all_interior_normal_latitudes
