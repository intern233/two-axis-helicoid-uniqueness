import TwoAxisHelicoid.PaperAllOriginalSamplesNearNonzeroSingularitiesHaveIntrinsicControlledBlowupPairs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold NNReal

theorem HasShortPhysicalPath.reversed {M:Type*}[TopologicalSpace M]{X:M→E3}{p q:M}{R:ℝ}
    (path:HasShortPhysicalPath X p q R):HasShortPhysicalPath X q p R:=by
  obtain ⟨γ,k,cap,lip⟩:=path
  refine ⟨γ.symm,k,cap,LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  have h:dist (unitInterval.symm u) (unitInterval.symm v)=dist u v:=by
    change |(1-(u:ℝ))-(1-(v:ℝ))|=|(u:ℝ)-v|
    rw [show (1-(u:ℝ))-(1-v) = -((u:ℝ)-v) by ring,abs_neg]
  simpa only [comp_apply,Path.symm_apply,h] using lip.dist_le_mul (unitInterval.symm u) (unitInterval.symm v)

theorem HasShortPhysicalPath.stationary {M:Type*}[TopologicalSpace M](X:M→E3)(p:M){R:ℝ}(r:0≤R):
    HasShortPhysicalPath X p p R:=by
  refine ⟨Path.refl p,0,by simpa only [NNReal.coe_zero] using r,?_⟩
  exact LipschitzWith.const (X p)

/-- Two original near-singular samples separated by genuine surface path length
force two distinct high-curvature cores. Both have uniform relative curvature
control out to any prescribed intrinsic curvature radius, and every pair of
points from the two cores is still uniformly separated in surface length. -/
theorem separated_raw_samples_force_two_genuine_disjoint_controlled_blowup_cores
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun p=>a i • s.position p)
    ∀ε>0,∀D>0,∀H>0,∀K:ℝ,∃h>0,∀ᶠ i in atTop,∀p p':s.carrier,
      X i p∈ball z h → X i p'∈ball z h → ¬HasShortPhysicalPath (X i) p p' D →
      ∃q q':s.carrier,HasShortPhysicalPath (X i) p q ε ∧ HasShortPhysicalPath (X i) p' q' ε ∧
        K<κ i q ∧ K<κ i q' ∧ 0<κ i q ∧ 0<κ i q' ∧
        (∀u:s.carrier,HasShortPhysicalPath (X i) q u (H/κ i q) → κ i u≤2*κ i q) ∧
        (∀v:s.carrier,HasShortPhysicalPath (X i) q' v (H/κ i q') → κ i v≤2*κ i q') ∧
        ∀u v:s.carrier,HasShortPhysicalPath (X i) q u (H/κ i q) →
          HasShortPhysicalPath (X i) q' v (H/κ i q') → ¬HasShortPhysicalPath (X i) u v (D/8):=by
  intro X κ ε ep D dp H hp K
  let τ:=min ε (D/8)
  have tp:0<τ:=lt_min ep (by positivity)
  let B:=max K (H/τ)
  obtain ⟨h,hh,event⟩:=every_genuine_sample_near_a_nonzero_raw_singularity_has_an_intrinsically_controlled_blowup_pair
    s ap shr z nz sing τ tp H hp B
  refine ⟨h,hh,?_⟩
  filter_upwards [event] with i ev
  intro p p' near near' far
  obtain ⟨q,pq,qk,qp,core⟩:=ev p near
  obtain ⟨q',pq',qk',qp',core'⟩:=ev p' near'
  have radius (w:s.carrier)(big:B<κ i w)(pos:0<κ i w):H/κ i w≤D/8:=by
    apply le_trans _ (min_le_right ε (D/8))
    apply (div_le_iff₀ pos).mpr
    have e:=(div_lt_iff₀ tp).mp ((le_max_right K (H/τ)).trans_lt big)
    linarith
  refine ⟨q,q',pq.mono (min_le_left _ _),pq'.mono (min_le_left _ _),
    (le_max_left _ _).trans_lt qk,(le_max_left _ _).trans_lt qk',qp,qp',core,core',?_⟩
  intro u v qu qv uv
  have pu:=(pq.mono (min_le_right _ _)).trans_double (qu.mono (radius q qk qp))
  have pv:=(pq'.mono (min_le_right _ _)).trans_double (qv.mono (radius q' qk' qp'))
  have first:=pu.trans_double (uv.mono (by linarith):HasShortPhysicalPath (X i) u v (2*(D/8)))
  exact far ((first.trans_double (pv.reversed.mono (by linarith))).mono (by linarith))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.HasShortPhysicalPath.reversed
#print axioms TwoAxisHelicoid.Paper.separated_raw_samples_force_two_genuine_disjoint_controlled_blowup_cores

