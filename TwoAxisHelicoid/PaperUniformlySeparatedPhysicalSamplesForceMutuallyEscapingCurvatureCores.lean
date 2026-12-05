import TwoAxisHelicoid.PaperEveryGenuineMaterialSampleProducesACurvatureCoreCapturingAllNearbySheets
import TwoAxisHelicoid.PaperSeparatedOriginalSamplesYieldTwoDisjointControlledIntrinsicBlowupCores
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

/-- If two material samples are uniformly separated in intrinsic path
length at a genuine nonzero singular point, the two cores can be chosen
to escape each other's spatial curvature windows at every fixed factor T.
All original sheets in both windows have bounded curvature and short paths. -/
theorem separated_material_samples_have_cores_diverging_in_each_others_curvature_scales
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∀T>0,∃C>0,∀ε>0,∀D>0,∀K:ℝ,∃h>0,∀ᶠ i in atTop,∀p p':s.carrier,
      X i p∈ball z h → X i p'∈ball z h → ¬HasShortPhysicalPath (X i) p p' D →
      ∃q q':s.carrier,HasShortPhysicalPath (X i) p q ε ∧ HasShortPhysicalPath (X i) p' q' ε ∧
        K<κ i q ∧ K<κ i q' ∧ 0<κ i q ∧ 0<κ i q' ∧
        T≤κ i q*dist (X i q) (X i q') ∧ T≤κ i q'*dist (X i q) (X i q') ∧
        (∀w:s.carrier,dist (X i w) (X i q)<T/κ i q → HasShortPhysicalPath (X i) q w (C/κ i q) ∧ κ i w≤2*κ i q) ∧
        (∀w:s.carrier,dist (X i w) (X i q')<T/κ i q' → HasShortPhysicalPath (X i) q' w (C/κ i q') ∧ κ i w≤2*κ i q'):=by
  intro X κ T tp
  obtain ⟨C,cp,choose⟩:=every_material_sample_near_a_true_singularity_has_a_core_capturing_all_nearby_sheets s ap shr z nz sing T tp
  refine ⟨C,cp,?_⟩
  intro ε ep D dp K
  let τ:=min ε (D/4)
  have tpos:0<τ:=lt_min ep (by positivity)
  let G:=max K (C/τ)
  obtain ⟨h,hp,all⟩:=choose τ tpos G
  refine ⟨h,hp,?_⟩
  filter_upwards [all] with i sample
  intro p p' pn pn' sep
  obtain ⟨q,pq,qk,qp,core⟩:=sample p pn
  obtain ⟨q',pq',qk',qp',core'⟩:=sample p' pn'
  have budget(w:s.carrier)(wk:G<κ i w)(wp:0<κ i w):C/κ i w≤τ:=by
    apply (div_le_iff₀ wp).mpr
    have b:=(div_lt_iff₀ tpos).mp ((le_max_right K (C/τ)).trans_lt wk)
    linarith
  have far:¬HasShortPhysicalPath (X i) q q' τ:=by
    intro close
    have path:=(pq.trans_double close).trans_double (pq'.reversed.mono (by linarith))
    exact sep (path.mono (by linarith [min_le_right ε (D/4)]))
  have far₁:T≤κ i q*dist (X i q) (X i q'):=by
    by_contra! small
    have hit:dist (X i q') (X i q)<T/κ i q:=by rw [dist_comm,lt_div_iff₀ qp,mul_comm];exact small
    exact far ((core q' hit).1.mono (budget q qk qp))
  have far₂:T≤κ i q'*dist (X i q) (X i q'):=by
    by_contra! small
    have hit:dist (X i q) (X i q')<T/κ i q':=by rw [lt_div_iff₀ qp',mul_comm];exact small
    exact far (((core' q hit).1.mono (budget q' qk' qp')).reversed)
  exact ⟨q,q',pq.mono (min_le_left _ _),pq'.mono (min_le_left _ _),(le_max_left _ _).trans_lt qk,
    (le_max_left _ _).trans_lt qk',qp,qp',far₁,far₂,core,core'⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.separated_material_samples_have_cores_diverging_in_each_others_curvature_scales

