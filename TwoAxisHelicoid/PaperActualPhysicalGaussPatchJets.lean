import TwoAxisHelicoid.PaperPhysicalWeierstrassRealJets
import TwoAxisHelicoid.PaperUniformBoundedGaussBilipschitz

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology ContDiff Manifold

/-- Bounded Gauss chart of a physical immersion, written directly in
original Euclidean units. Its scale is shared by all centers in a region. -/
structure PhysicalGaussPatch (a:ℝ) where
  W:ℂ→E3
  G:ℂ→ℂ
  analytic:AnalyticOnNhd ℂ G (ball 0 (1/4096))
  bounded:∀ z∈ball (0:ℂ) (1/4096),‖G z‖≤6
  derivative:∀ z∈ball (0:ℂ) (1/4096),HasFDerivAt W (physicalNullCoefficient a (finiteGaussTriple (G z) 1)) z

theorem HasUniformPhysicalGaussCoordinate.actual_patch {T:E3→L[ℝ]ℝ} {Y:PhysicalStableHeightDisk T}
    {p:cm1OpenDisk 1} {a:ℝ} (coord:HasUniformPhysicalGaussCoordinate Y p a) (ap:0<a) :
    ∃ (F:ℂ→cm1OpenDisk 1) (P:PhysicalGaussPatch a),F 0=p ∧
      (∀ z∈ball (0:ℂ) (1/4096),IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) ∧ P.W=fun z=>Y.X (F z) := by
  obtain ⟨F,G,center,loc,analytic,data⟩:=coord
  exact ⟨F,⟨_,G,analytic,fun z hz=>(data z hz).1,fun z hz=>actual_physical_derivative_from_scaled_weierstrass_form Y p ap (data z hz).2⟩,
    center,loc,rfl⟩

theorem PhysicalGaussPatch.weierstrass_analytic {a:ℝ} (P:PhysicalGaussPatch a) :
    AnalyticOnNhd ℂ (fun z=>finiteGaussTriple (P.G z) 1) (ball 0 (1/4096)) := by
  intro z hz
  apply AnalyticAt.pi
  intro i
  have ag:=P.analytic z hz
  fin_cases i
  · exact ((analyticAt_const.sub (ag.pow 2)).mul analyticAt_const).div_const
  · exact ((analyticAt_const.mul (analyticAt_const.add (ag.pow 2))).mul analyticAt_const).div_const
  · exact ag.mul analyticAt_const

private theorem bounded_finite_gauss_triple {g:ℂ} (b:‖g‖≤6):‖finiteGaussTriple g 1‖≤37:=by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤37)).mpr
  intro i
  have sq:‖g‖^2≤36:=by nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0≤6+‖g‖ by positivity)]
  fin_cases i
  · change ‖(1-g^2)*1/2‖≤37
    rw [mul_one,norm_div]
    have v:=norm_sub_le (1:ℂ) (g^2)
    rw [norm_one,norm_pow] at v
    norm_num;linarith
  · change ‖I*(1+g^2)*1/2‖≤37
    rw [mul_one,norm_div,norm_mul,norm_I,one_mul]
    have v:=norm_add_le (1:ℂ) (g^2)
    rw [norm_one,norm_pow] at v
    norm_num;linarith
  · change ‖g*1‖≤37
    rw [mul_one];linarith

/-- All positive-order real jets of the original physical map, uniformly
throughout the central half of the coordinate disk. -/
theorem PhysicalGaussPatch.actual_real_jets {a:ℝ} (P:PhysicalGaussPatch a) (n:ℕ)
    {z:ℂ} (hz:z∈closedBall 0 ((1/4096)/2)) :
    ‖iteratedFDeriv ℝ (n+1) P.W z‖≤‖physicalNullCoefficient a‖*(n.factorial*37/((1/4096)/4)^n):=
  actual_real_jet_bounds_of_bounded_holomorphic_differential _ (by norm_num) P.weierstrass_analytic
    (fun z h=>bounded_finite_gauss_triple (P.bounded z h)) P.derivative n z hz

theorem PhysicalGaussPatch.gauss_real_jets {a:ℝ} (P:PhysicalGaussPatch a) (n:ℕ)
    {z:ℂ} (hz:z∈closedBall 0 ((1/4096)/2)) :
    ‖iteratedFDeriv ℝ n P.G z‖≤n.factorial*6/((1/4096)/4)^n:=
  bounded_holomorphic_disk_real_jets (by norm_num) P.analytic P.bounded n z hz

theorem PhysicalGaussPatch.physical_speed {a:ℝ} (P:PhysicalGaussPatch a) (ap:0<a) {z:ℂ}
    (hz:z∈ball 0 (1/4096)) (v:ℂ) :
    ‖fderiv ℝ P.W z v‖=a⁻¹*((1+normSq (P.G z))/2)*‖v‖:=by
  rw [(P.derivative z hz).fderiv]
  change ‖a⁻¹ • coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (P.G z) 1) v)‖=_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap),finite_gauss_differential_speed,mul_assoc]

theorem physical_gauss_patches_have_common_bilipschitz_subdisk :
    ∃ δ:ℝ,0<δ ∧ δ<1/4096 ∧ ∀ {a:ℝ},0<a → ∀ P:PhysicalGaussPatch a,∀ u∈closedBall (0:ℂ) δ,∀ v∈closedBall 0 δ,
      (a⁻¹/4)*dist u v≤dist (P.W u) (P.W v) ∧ dist (P.W u) (P.W v)≤(20*a⁻¹)*dist u v:=by
  obtain ⟨δ,dp,small,all⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  exact ⟨δ,dp,small,fun ap P=>all P.G P.W _ (inv_pos.mpr ap) P.analytic P.bounded P.derivative⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalGaussPatch.actual_real_jets
#print axioms TwoAxisHelicoid.Paper.PhysicalGaussPatch.physical_speed
#print axioms TwoAxisHelicoid.Paper.physical_gauss_patches_have_common_bilipschitz_subdisk
