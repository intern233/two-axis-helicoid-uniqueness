import TwoAxisHelicoid.PaperNonzeroRawSingularityForcesCurvatureNearEverySampleInIntrinsicPhysicalLength
import TwoAxisHelicoid.PaperIntrinsicPhysicalPointSelection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

theorem curvature_doubling_in_arbitrary_intrinsic_physical_units
    {M:Type*}[TopologicalSpace M](X:M→E3)(proper:IsProperMap X)(K:M→ℝ)(ck:Continuous K)
    (p:M){H:ℝ}(hp:0<H)(kp:0<K p):
    ∃q:M,K p≤K q ∧ HasShortPhysicalPath X p q (2*H/K p) ∧
      ∀y:M,HasShortPhysicalPath X q y (H/K q)→K y≤2*K q:=by
  let C:=32*H
  have cp:0<C:=mul_pos (by norm_num) hp
  let score:=fun q:M=>K q/C
  have id16(q:M)(pos:0<K q):(score q)⁻¹/16=2*H/K q:=by dsimp [score,C];field_simp;ring
  have id32(q:M)(pos:0<K q):(score q)⁻¹/32=H/K q:=by dsimp [score,C];field_simp
  have ct:Continuous score:=ck.div_const C
  have co:=proper.isCompact_preimage (isCompact_closedBall (X p) ((score p)⁻¹/16))
  obtain ⟨B,bd⟩:=co.bddAbove_image ct.continuousOn
  have bounded:∃B:ℝ,∀q:M,dist (X q) (X p)≤(score p)⁻¹/16 → score q≤B:=
    ⟨B,fun q h=>bd (mem_image_of_mem _ (show q∈X ⁻¹' closedBall (X p) ((score p)⁻¹/16) from mem_closedBall.mpr h))⟩
  obtain ⟨q,inc,near,control⟩:=short_physical_path_curvature_selection X score p (div_pos kp cp) bounded
  have grow:K p≤K q:=(div_le_div_iff_of_pos_right cp).mp inc
  have qpos:=kp.trans_le grow
  refine ⟨q,grow,id16 p kp ▸ near,?_⟩
  intro z path
  have k:=control z ((id32 q qpos).symm ▸ path)
  change K z/C≤2*(K q/C) at k
  rw [←mul_div_assoc] at k
  exact (div_le_div_iff_of_pos_right cp).mp k

/-- At the same genuine sample as any marked or axial data, select
a divergent curvature center on an arbitrarily short material path.
Its controlled intrinsic ball has any prescribed number of curvature lengths. -/
theorem every_genuine_sample_near_a_nonzero_raw_singularity_has_an_intrinsically_controlled_blowup_pair
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun p=>a i • s.position p)
    ∀ε>0,∀H>0,∀K:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball z h →
      ∃q:s.carrier,HasShortPhysicalPath (X i) p q ε ∧ K<κ i q ∧ 0<κ i q ∧
        ∀y:s.carrier,HasShortPhysicalPath (X i) q y (H/κ i q)→κ i y≤2*κ i q:=by
  intro X κ ε ep H hp K
  let B:=max K (8*H/ε)
  have bp:0<B:=(div_pos (by positivity) ep).trans_le (le_max_right _ _)
  obtain ⟨h,hp',all⟩:=nonzero_raw_singularities_have_arbitrarily_large_curvature_intrinsically_near_every_true_sample s ap shr z nz sing (ε/4) (by positivity) B
  have pr:IsProperMap (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap
  refine ⟨h,hp',?_⟩
  filter_upwards [all] with i data
  have proper:IsProperMap (X i):=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isProperMap.comp pr
  have eqκ(w:s.carrier):κ i w=surfaceCurvatureScale s.position w/(a i):=by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 w
  have ck:Continuous (κ i):=by simpa only [funext eqκ] using (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const (a i)
  intro p pn
  obtain ⟨v,pv,large⟩:=data p pn
  have vp:0<κ i v:=bp.trans large
  obtain ⟨q,inc,vq,control⟩:=curvature_doubling_in_arbitrary_intrinsic_physical_units (X i) proper (κ i) ck v hp vp
  have cost:2*H/κ i v≤ε/4:=by
    apply (div_le_iff₀ vp).mpr
    have scale:8*H/ε<κ i v:=(le_max_right _ _).trans_lt large
    have big:=(div_lt_iff₀ ep).mp scale
    nlinarith
  have near:=pv.trans_double (vq.mono cost)
  exact ⟨q,near.mono (by linarith),(le_max_left _ _).trans_lt (large.trans_le inc),vp.trans_le inc,control⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.curvature_doubling_in_arbitrary_intrinsic_physical_units
#print axioms TwoAxisHelicoid.Paper.every_genuine_sample_near_a_nonzero_raw_singularity_has_an_intrinsically_controlled_blowup_pair
