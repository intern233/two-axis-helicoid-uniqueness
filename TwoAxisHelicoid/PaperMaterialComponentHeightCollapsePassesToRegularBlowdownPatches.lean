import TwoAxisHelicoid.PaperRealRadialSubpathsOnOriginalLimitPlaques
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace
/-- The positive part of height is locally constant on every genuine
regular limit plaque whenever all original ball components have vanishing
positive-height oscillation. -/
theorem ActualRegularLimitPatch.positive_height_is_constant_on_subdisk
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}(Q:ActualRegularLimitPatch s a l L x)
    (ap:∀i,0<a i)(fine:(l:Filter ℕ)≤atTop)(n:E3):
    let X:=coordinateToEuclidean ∘ s.position
    (∀A ε:ℝ,0<ε→∀ᶠ i:ℕ in atTop,∀p q:s.carrier,let Y:=fun w=>a i • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→
      |max (inner ℝ (Y q) n) 0-max (inner ℝ (Y p) n) 0|<ε)→
    ∃d>0,d<1/4096 ∧ ∀z∈ball (0:ℂ) d,
      max (inner ℝ (coordinateToEuclidean (Q.position z)) n) 0=max (inner ℝ x n) 0:=by
  intro X collapse
  let H:=fun y:E3=>max (inner ℝ y n) 0
  have cH:Continuous H:=(continuous_id.inner continuous_const).max continuous_const
  let Y:=fun i (p:s.carrier)=>a i • X p
  let Z:=fun i (z:ℂ)=>Y i (Q.parameter i z)
  obtain ⟨d,_,dp,db,_,segments⟩:=Q.original_radial_subpaths_in_ball (R:=1) zero_lt_one
  refine ⟨d,dp,db,?_⟩
  intro z hz
  have connected:∀ᶠ i in (l:Filter ℕ),Q.parameter i z∈connectedComponentIn ((Y i) ⁻¹' ball 0 (‖x‖+1)) (Q.parameter i 0):=by
    filter_upwards [segments] with i data
    let path:=fun t:ℝ=>Q.parameter i (t • z)
    have emb:IsEmbedding (Y i):=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isEmbedding.comp
      (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding)
    have cont:ContinuousOn path (Icc (0:ℝ) 1):=fun t ht=>(emb.isInducing.continuousAt_iff.mpr (data z hz t ht).2.1.continuousAt).continuousWithinAt
    have pc:=isPreconnected_Icc.image path cont
    apply pc.subset_connectedComponentIn ⟨0,left_mem_Icc.mpr zero_le_one,by simp only [path,zero_smul]⟩ _ ⟨1,right_mem_Icc.mpr zero_le_one,by simp only [path,one_smul]⟩
    rintro _ ⟨t,ht,rfl⟩
    apply mem_ball_zero_iff.mpr
    have sphere:dist (Y i (path t)) x<1:=(data z hz t ht).1
    have tri:=dist_triangle (Y i (path t)) x 0
    rw [dist_zero_right,dist_zero_right] at tri
    linarith only [sphere,tri]
  have cv(w:ℂ)(hw:w∈ball (0:ℂ) (1/4096)):Tendsto (fun i=>H (Z i w)) (l:Filter ℕ) (𝓝 (H (coordinateToEuclidean (Q.position w)))):=by
    apply cH.continuousAt.tendsto.comp
    convert coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at hw) using 1
    funext i;exact (map_smul coordinateToEuclidean (a i) (s.position (Q.parameter i w))).symm
  have small:Tendsto (fun i=>H (Z i z)-H (Z i 0)) (l:Filter ℕ) (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [connected,fine (collapse (‖x‖+1) ε ep)] with i ins bound
    simpa only [Real.dist_eq,sub_zero] using bound _ _ ins
  have limit: H (coordinateToEuclidean (Q.position z))-H (coordinateToEuclidean (Q.position 0))=0:=
    tendsto_nhds_unique ((cv z (ball_subset_ball db.le hz)).sub (cv 0 (mem_ball_self (by norm_num)))) small
  rw [Q.center] at limit
  exact sub_eq_zero.mp limit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularLimitPatch.positive_height_is_constant_on_subdisk
