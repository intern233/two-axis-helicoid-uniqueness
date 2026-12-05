import TwoAxisHelicoid.PaperGenuineSecondaryCurvatureConcentrationAtTheLimitOfARemoteMarkedSequenceIsAlwaysRealizedByStrongCoresWithinVanishingNormalizedTrueMaterialPathLengthOfThoseMarks
import TwoAxisHelicoid.PaperEveryTrueIntrinsicBallOutsideTheFixedPhysicalGenusCoreHasInjectiveExponentialCoordinatesAndControlledCurvatureWheneverItsTotalCurvatureIsBounded
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem uniform_asymptotic_nonpositive_height_on_every_fixed_own_intrinsic_window_at_a_remote_original_mark_gives_one_expanding_true_normal_exponential_disk_with_vanishing_normalized_ceiling
    (s:PaperSurface)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop){a c:ℕ→ℝ}(p:ℕ→s.carrier){w n:E3}(nz:w≠0)
    (ap:∀i,0<a i)(az:Tendsto a (l:Filter ℕ) (𝓝 0))(grow:Tendsto c (l:Filter ℕ) atTop):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let o:=fun i=>X i (p i)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    Tendsto o (l:Filter ℕ) (𝓝 w)→
    (∀M>0,∀ε>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (M/c i)→inner ℝ (Z i u) n<ε)→
    ∃G:ℕ→ℝ,(∀i,0<G i) ∧ Tendsto G (l:Filter ℕ) atTop ∧ Tendsto (fun i=>G i/c i) (l:Filter ℕ) (𝓝 0) ∧
    ∀ᶠ i in (l:Filter ℕ),IsNormalIntrinsicBall s.physicalInducedMetric (p i) ((G i/c i)/a i) ∧
      (∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (G i/c i)→inner ℝ (Z i u) n<(G i)⁻¹) ∧
      ∀u:s.carrier,riemannianEDistOf s.physicalInducedMetric (p i) u<ENNReal.ofReal ((G i/c i)/a i)→inner ℝ (Z i u) n<(G i)⁻¹ := by
  intro X o Z pw bounds
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let d:=fun k:ℕ=>(k:ℝ)+1
  have dp(k:ℕ):0<d k:=by dsimp only [d];positivity
  let P:=fun k i=>d k*d k≤c i ∧ ∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (d k/c i)→inner ℝ (Z i u) n<(d k)⁻¹
  have each(k:ℕ):∀ᶠ i in (l:Filter ℕ),P k i:=(grow.eventually_ge_atTop _).and (bounds (d k) (dp k) (d k)⁻¹ (inv_pos.mpr (dp k)))
  obtain ⟨j,jg,ok⟩:=diverging_diagonal_of_eventually_each finer P each
  let G:=fun i=>d (j i)
  have gp(i:ℕ):0<G i:=dp _
  have gg:Tendsto G (l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono (fun i=>(show (j i:ℝ)≤G i by dsimp only [G,d];linarith))
    exact tendsto_natCast_atTop_atTop.comp jg
  have rz:Tendsto (fun i=>G i/c i) (l:Filter ℕ) (𝓝 0):=by
    apply squeeze_zero' ((grow.eventually_gt_atTop 0).mono (fun i ci=>div_nonneg (gp i).le ci.le)) _ (tendsto_inv_atTop_zero.comp gg)
    filter_upwards [ok,grow.eventually_gt_atTop 0] with i data ci
    change G i/c i≤(G i)⁻¹
    rw [div_le_iff₀ ci,←div_eq_inv_mul,le_div_iff₀ (gp i)]
    exact data.1
  obtain ⟨B,_,normal⟩:=every_original_ball_up_to_the_ambient_distance_from_the_fixed_genus_core_is_a_normal_intrinsic_ball s
  have sum:Tendsto (fun i=>a i*B+G i/c i) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul,zero_add] using (az.mul_const B).add rz
  have mid:0<‖w‖/2:=half_pos (norm_pos_iff.mpr nz)
  refine ⟨G,gp,gg,rz,?_⟩
  filter_upwards [ok,grow.eventually_gt_atTop 0,sum.eventually_lt_const mid,pw.norm.eventually_const_lt (half_lt_self (norm_pos_iff.mpr nz))] with i data ci small location
  let r:=(G i/c i)/a i
  have rp:0<r:=div_pos (div_pos (gp i) ci) (ap i)
  have far:B+r≤‖coordinateToEuclidean (s.position (p i))‖:=by
    have h:=small.trans location
    change a i*B+G i/c i<‖a i • coordinateToEuclidean (s.position (p i))‖ at h
    rw [norm_smul,Real.norm_of_nonneg (ap i).le] at h
    apply (mul_le_mul_iff_right₀ (ap i)).mp
    dsimp only [r];rw [mul_add,mul_div_cancel₀ _ (ap i).ne'];exact h.le
  refine ⟨normal _ r rp far,data.2,?_⟩
  intro u near
  let X₀:=coordinateToEuclidean ∘ s.position
  have raw:=has_short_physical_path_of_intrinsic_distance s.physicalInducedMetric X₀ s.physical_position_smooth_immersion.1 (fun _ _=>rfl) (p i) u rp near
  have scale(v z:s.carrier):dist (X i v) (X i z)=a i*dist (X₀ v) (X₀ z):=by dsimp only [X,X₀,comp_apply];rw [dist_smul₀,Real.norm_of_nonneg (ap i).le]
  apply data.2
  convert raw.of_dist_scale (ap i) scale using 1
  dsimp only [r,G];field_simp [(ap i).ne']
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_asymptotic_nonpositive_height_on_every_fixed_own_intrinsic_window_at_a_remote_original_mark_gives_one_expanding_true_normal_exponential_disk_with_vanishing_normalized_ceiling
