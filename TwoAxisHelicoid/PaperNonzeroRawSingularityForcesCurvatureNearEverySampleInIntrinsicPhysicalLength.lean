import TwoAxisHelicoid.PaperScaledOriginalIntrinsicCurvatureControlTrapsTheWholeConnectedSubball
import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

/-- At each nonzero genuine blowdown curvature singularity, every
sufficiently near original sample has unbounded curvature within an
arbitrarily short physical surface path, eventually along the whole
sequence. The center can in particular be the prescribed true axial
point. No intrinsic curvature hypothesis is imposed. -/
theorem nonzero_raw_singularities_have_arbitrarily_large_curvature_intrinsically_near_every_true_sample
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    (z:E3)(nz:z≠0)
    (sing:∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let Y:=fun i (q:s.carrier)=>a i • s.position q
    ∀ ε>0,∀K:ℝ,∃h>0,∀ᶠ i in atTop,∀p:s.carrier,X i p∈ball z h →
      ∃q:s.carrier,HasShortPhysicalPath (X i) p q ε ∧ K<surfaceCurvatureScale (Y i) q:=by
  intro X Y ε ep K
  obtain ⟨δ,dp,_,trap⟩:=scaled_original_intrinsic_curvature_control_traps_a_uniform_small_component
  obtain ⟨η,eta,es,cut⟩:=raw_singular_samples_in_one_original_disk
  let R:=ε/2
  let A:=max (1/R) (max K 1)
  have rp:0<R:=half_pos ep
  have A1:1≤A:=(le_max_right K 1).trans (le_max_right _ _)
  have Apos:0<A:=zero_lt_one.trans_le A1
  have Ak:K≤2*A:=by linarith [(le_max_left K (1:ℝ)).trans (le_max_right (1/R) _),Apos]
  have AR:1≤A*R:=(div_le_iff₀ rp).mp (le_max_left _ _)
  let L:=A⁻¹/4*δ
  have lp:0<L:=by dsimp [L];positivity
  let B:=min (L/4) (‖z‖/2)
  have bp:0<B:=lt_min (by positivity) (half_pos (norm_pos_iff.mpr nz))
  have bL:B≤L/4:=min_le_left _ _
  have bZ:B≤‖z‖/2:=min_le_right _ _
  have hb:η*B≤B:=by nlinarith [mul_le_mul_of_nonneg_right es bp.le]
  refine ⟨η*B,mul_pos eta bp,?_⟩
  filter_upwards [cut s ap shr z nz sing B bp bZ,sing (ball z (η*B)) (ball_mem_nhds _ (mul_pos eta bp)) (2*A)] with i cutting blow
  obtain ⟨t,inter,seed,_,_,full⟩:=cutting
  have eq:coordinateToEuclidean ∘ Y i=X i:=funext fun p=>map_smul _ _ _
  change ∀q:s.carrier,(coordinateToEuclidean ∘ Y i) q∈ball z (η*B) →
    q∈connectedComponentIn ((coordinateToEuclidean ∘ Y i) ⁻¹' ball z t) seed at full
  rw [eq] at full
  obtain ⟨q,qin,high⟩:=blow
  intro p pn
  by_contra! no
  have bounded(w:s.carrier)(path:HasShortPhysicalPath (X i) p w (2*R)):surfaceCurvatureScale (Y i) w≤2*A:=
    (no w (by simpa only [R,mul_div_cancel₀ _ (by norm_num:(2:ℝ)≠0)] using path)).trans Ak
  have sub:(X i) ⁻¹' ball z t ⊆ (X i) ⁻¹' ball (X i p) L:=by
    intro x hx
    have d:dist (X i x) z<t:=hx
    have b:dist (X i p) z<η*B:=pn
    have tri:=dist_triangle (X i x) z (X i p)
    rw [dist_comm z (X i p)] at tri
    change dist (X i x) (X i p)<L
    linarith [inter.2]
  have near:q∈connectedComponentIn ((X i) ⁻¹' ball (X i p) L) p:=by
    have ide:=connectedComponentIn_eq (full p pn)
    have same:q∈connectedComponentIn ((X i) ⁻¹' ball z t) p:=by rw [←ide];exact full q qin
    exact connectedComponentIn_mono p sub same
  exact high.not_ge (trap s p (a i) A R (ap i) Apos rp AR bounded q near).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonzero_raw_singularities_have_arbitrarily_large_curvature_intrinsically_near_every_true_sample
