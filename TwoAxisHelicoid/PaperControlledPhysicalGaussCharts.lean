import TwoAxisHelicoid.PaperActualPhysicalGaussPatchJets
import TwoAxisHelicoid.PaperCompactSmoothJetComposition

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology ContDiff

theorem PhysicalGaussPatch.smooth {a:ℝ} (P:PhysicalGaussPatch a) :
    ContDiffOn ℝ ∞ P.W (ball 0 (1/4096)) := by
  rw [contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨fun z hz=>(P.derivative z hz).differentiableAt.differentiableWithinAt,?_⟩
  have hi:ContDiffOn ℝ ∞ (fun z=>finiteGaussTriple (P.G z) 1) (ball 0 (1/4096)):=
    fun z hz=>((show ContDiffAt ℂ ∞ _ z from (P.weierstrass_analytic z hz).contDiffAt).restrict_scalars ℝ).contDiffWithinAt
  exact ((physicalNullCoefficient a).contDiff.comp_contDiffOn hi).congr (fun z hz=>(P.derivative z hz).fderiv)

theorem controlled_physical_gauss_subdisk {a c:ℝ} (ap:0<a) (cp:0<c)
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) :
    ∃ δ:ℝ,0<δ ∧ δ<1/8192 ∧ ∀ (P:PhysicalGaussPatch a),c≤T (P.W 0) → ∀ z∈closedBall (0:ℂ) δ,
      dist (P.W z) (P.W 0)≤c/2 ∧ c/2≤T (P.W z) := by
  obtain ⟨r,rp,_,bi⟩:=physical_gauss_patches_have_common_bilipschitz_subdisk
  let δ:=min r (min (1/16384) (c*a/40))
  have dp:0<δ:=lt_min rp (lt_min (by norm_num) (by positivity))
  have small:δ≤1/16384:=(min_le_right ..).trans (min_le_left ..)
  have rr:δ≤r:=min_le_left ..
  have size:δ≤c*a/40:=(min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,dp,small.trans_lt (by norm_num),?_⟩
  intro P low z hz
  have close:dist z 0≤δ:=hz
  have bound:dist (P.W z) (P.W 0)≤c/2:=by
    have est:=(bi ap P z (closedBall_subset_closedBall rr hz) 0 (mem_closedBall_self rp.le)).2
    apply est.trans
    calc
      _≤(20*a⁻¹)*(c*a/40):=mul_le_mul_of_nonneg_left (close.trans size) (by positivity)
      _=c/2:=by field_simp;ring
  have diff:|T (P.W 0)-T (P.W z)|≤c/2:=by
    rw [←map_sub]
    have op:=T.le_opNorm (P.W 0-P.W z)
    have hh:‖T‖*‖P.W 0-P.W z‖≤‖P.W 0-P.W z‖:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right unit (norm_nonneg (P.W 0-P.W z))
    exact (op.trans hh).trans (by rwa [←dist_eq_norm,dist_comm] )
  exact ⟨bound,by linarith only [low,(abs_le.mp diff).2]⟩

private theorem norm_multilinear_product_upper {E F G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n:ℕ}
    (f:ContinuousMultilinearMap ℝ (fun _:Fin n=>E) F) (g:ContinuousMultilinearMap ℝ (fun _:Fin n=>E) G) :
    ‖f.prod g‖≤ max ‖f‖ ‖g‖:=by
  apply ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg f).trans (le_max_left ..))
  intro u
  change max ‖f u‖ ‖g u‖≤_
  exact max_le ((f.le_opNorm u).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
    ((g.le_opNorm u).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))

/-- Bounds for the simultaneous physical-position and Gauss vector jets
at positive orders. No extrinsic upper bound on absolute position is
needed in these positive-order estimates. -/
theorem physical_gauss_patches_uniform_joint_positive_jets {a:ℝ} (n:ℕ) :
    ∃ D:ℝ,∀ (P:PhysicalGaussPatch a) z,z∈closedBall (0:ℂ) ((1/4096)/2) →
      ‖iteratedFDeriv ℝ (n+1) (fun w=>(P.G w,P.W w)) z‖≤D := by
  let S:ℝ:=(n+1).factorial*6/((1/4096)/4)^(n+1)
  let K:ℝ:=‖physicalNullCoefficient a‖*(n.factorial*37/((1/4096)/4)^n)
  refine ⟨max S K,?_⟩
  intro P z hz
  have zi:=closedBall_subset_ball (by norm_num : ((1:ℝ)/4096)/2<1/4096) hz
  have sG:ContDiffAt ℝ ∞ P.G z:=(show ContDiffAt ℂ ∞ P.G z from (P.analytic z zi).contDiffAt).restrict_scalars ℝ
  have sW:=P.smooth.contDiffAt (isOpen_ball.mem_nhds zi)
  rw [iteratedFDeriv_prodMk sG sW (by simp)]
  exact (norm_multilinear_product_upper _ _).trans (max_le_max (P.gauss_real_jets _ hz) (P.actual_real_jets _ hz))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.controlled_physical_gauss_subdisk
#print axioms TwoAxisHelicoid.Paper.physical_gauss_patches_uniform_joint_positive_jets
