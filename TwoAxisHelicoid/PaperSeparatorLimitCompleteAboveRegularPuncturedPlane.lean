import TwoAxisHelicoid.PaperRawRadialBallTrappingOverPuncturedPlane
import TwoAxisHelicoid.PaperPositiveTrappingRadialComplete
import TwoAxisHelicoid.PaperAxialSupportComplexProjection
import TwoAxisHelicoid.PaperRawRadialBallPhysicalTrapping
import TwoAxisHelicoid.PaperExhaustingClosedHeightBalls
import TwoAxisHelicoid.FiniteExponentialMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Manifold Topology Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance : LocallyCompactSpace (cm1OpenDisk 1):=(cm1OpenDisk 1).isOpen.locallyCompactSpace
private local instance : SigmaCompactSpace (cm1OpenDisk 1):=by infer_instance
private local instance : PreconnectedSpace (cm1OpenDisk 1):=isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

set_option backward.isDefEq.respectTransparency false in
/-- A genuine pointed limit of the Morrey separators for the raw isolated
single leaf has a complete radial metric. Regular support-plane points
are excluded by the actual rescaled surfaces on the same filter. -/
theorem BlowdownRegularAtlas.pointed_separator_limit_radial_complete_above_regular_punctured_plane
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ y∉S,∃ V∈𝓝 y,∃ B:ℝ,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) q≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (un:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (unit:‖m‖=1)
    (central:∀y∈S,inner ℝ y m=0→y=0)
    (side:∀y∈A.leaf x,0 < inner ℝ y m ∧ ¬HasDoubleNormalSheets s N a l S L y)
    (full:{y:E3|inner ℝ y m=0}⊆closure (A.leaf x))
    (Y:ℕ→PhysicalClosedHeightDisk (innerSL ℝ m)) (p:ℕ→cm1OpenDisk 1)
    {C:Set E3} (kc:IsCompact C) (ci:C⊆{y:E3|0 < inner ℝ y m}) (anchor:∀j,(Y j).X (p j)∈C)
    (avoid:∀ᶠ j in (l:Filter ℕ),∀q∈cm1OpenDisk 1,(Y j).X q∉range (fun w:s.carrier=>a j • coordinateToEuclidean (s.position w)))
    (escape:∀ E:Set E3,IsCompact E→E⊆{v:E3|0 < inner ℝ v m}→∀ᶠ j in (l:Filter ℕ),
      ∀w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1→(Y j).extension w∉E)
    {W:ℂ→E3} (sw:ContDiff ℝ ∞ W) (pos:∀z,0<(innerSL ℝ m) (W z))
    (low:∀z v,(innerSL ℝ m) (W z)*‖v‖≤‖fderiv ℝ W z v‖)
    (jets:∀ n:ℕ,TendstoLocallyUniformly (fun j=>iteratedFDeriv ℝ n
      (fun z=>(Y j).X (framedExpMap (Y j).heightMetric (p j) z : cm1OpenDisk 1))) (iteratedFDeriv ℝ n W) (l:Filter ℕ))
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ) (actual:∀z v w,g.inner z v w=inner ℝ (fderiv ℝ W z v) (fderiv ℝ W z w)):
    ∃ rad:SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ,DifferentialGeometry.RiemannianMetricComplete rad ∧
      ∀z v w,rad.inner z v w=(‖W z‖^2)⁻¹*g.inner z v w:=by
  let T:=innerSL ℝ m
  have coord(v:E3):T v=inner ℝ v m:=real_inner_comm v m
  have op:‖T‖≤1:=by simp only [T,innerSL_apply_norm,unit,le_refl]
  have inside:C⊆{v:E3|0<T v}:=fun v hv=>by change 0<T v; rw [coord]; exact ci hv
  let X:=fun j (q:cm1OpenDisk 1)=>(Y j).X q
  let F:=fun j=>framedExpMap (Y j).heightMetric (p j)
  have sx(j:ℕ):ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ (X j):=euclidean_chart_restriction_smooth _ _ (Y j).smooth
  have center(j:ℕ):F j 0=p j:=by simp only [F,framedExpMap_apply,map_zero,expMap_zero]
  choose r rs using fun j=>(Y j).toPhysicalStableHeightDisk.has_physical_radial_metric
  obtain ⟨P,split⟩:=exists_complex_projection_along_unit_normal unit
  have clipped(R:ℝ≥0):∃ B:Set E3,IsCompact B ∧ B⊆{v:E3|0<T v} ∧
       ∀ᶠ j in (l:Filter ℕ),∀q:cm1OpenDisk 1,riemannianEDistOf (r j) (F j 0) q≤R→X j q∈B:=by
    obtain ⟨k,late⟩:=A.radial_balls_of_avoiding_immersions_trapped_over_regular_punctured_plane finer reg regular hits outside
      N nc un orth m P split (fun y sy h=>central y sy ((coord y).symm.trans h)) (fun y hy=>⟨(coord y).symm ▸ (side y hy).1,(side y hy).2⟩)
      (fun y hy _=>full (show inner ℝ y m=0 from (coord y).symm.trans hy)) X r p (fun j=>(sx j).of_le (by simp)) rs
      kc inside anchor (fun j q=>(Y j).positive q q.2) (avoid.mono (fun j hj q=>hj q q.2)) R
    refine ⟨_,positiveHalfspaceCore_compact m k,fun v hv=>by change 0<T v; rw [coord]; exact positiveHalfspaceCore_inside m k hv,?_⟩
    exact late.mono (fun j hj q hq=>hj q (center j ▸ hq))
  have lc(K:Set ℂ)(hk:IsCompact K):∀ᶠ j in (l:Filter ℕ),∀z∈K,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 (F j) z:=by
    obtain ⟨t,ts⟩:=hk.isBounded.subset_ball (0:ℂ)
    let R:=max t 1
    have rp:0<R:=zero_lt_one.trans_le (le_max_right ..)
    have esc:=exhausting_closed_disks_have_compact_height_balls (l:Filter ℕ) op Y
      (fun E he he'=>(escape E he (fun y hy=>by change 0 < inner ℝ y m; rw [←coord]; exact he' hy))) p kc ⟨_,anchor 0⟩ inside anchor rp.le
    filter_upwards [esc] with j hj z hz
    exact (contMDiffAt_framedExpMap _ _ (framed_exp_domain_of_compact_distance_ball _ _ hj
      (ball_subset_ball (le_max_left ..) (ts hz)))).of_le (by simp)
  have nz(z:ℂ):W z≠0:=fun eq=>by have hp:=pos z;rw [eq,map_zero] at hp;exact lt_irrefl _ hp
  have dg(z v:ℂ):mvfderiv 𝓘(ℝ,ℂ) W z v=fderiv ℝ W z v:=by rw [mvfderiv_eq_fderiv];rfl
  obtain ⟨rad,form,ds⟩:=actual_physical_immersion_has_radial_metric W sw.contMDiff nz g
    (fun z v w=>by rw [dg,dg];exact actual z v w)
  have speed(z v:ℂ):Real.sqrt (rad.inner z v v)=‖fderiv ℝ W z v‖/‖W z‖:=by rw [ds,dg]
  refine ⟨rad,complete_physical_radial_metric_from_trapped_intrinsic_balls T pos low rad speed ?_,form⟩
  exact smooth_physical_limit_radial_balls_remain_in_positive_compacts (l:Filter ℕ) T X F sx r rs lc clipped
    sw pos low (fun K k n=>tendstoLocallyUniformly_iff_forall_isCompact.mp (jets n) K k) rad speed

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.pointed_separator_limit_radial_complete_above_regular_punctured_plane

