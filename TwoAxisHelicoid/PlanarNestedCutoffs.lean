import TwoAxisHelicoid.PlanarDirichletOrthogonalSum

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set MeasureTheory Function Metric Filter
open scoped ContDiff Topology

/-- A concrete smooth square cutoff, equal to one in the closed unit
square after scaling and supported in the square of twice that size. -/
noncomputable def planarSquareCutoff (R : ℝ) (p : ℝ × ℝ) : ℝ :=
  (default : ContDiffBump (0:ℝ)) (p.1/R)*(default : ContDiffBump (0:ℝ)) (p.2/R)

theorem planarSquareCutoff_regular {R : ℝ} (positive : 0<R) :
    ContDiff ℝ ∞ (planarSquareCutoff R) ∧ HasCompactSupport (planarSquareCutoff R) := by
  let χ : ContDiffBump (0:ℝ) := default
  obtain ⟨smooth,compact⟩ := smooth_compact_dilate χ.contDiff χ.hasCompactSupport positive
  exact smooth_compact_tensor smooth smooth compact compact

theorem planarSquareCutoff_bounds (R : ℝ) (p : ℝ × ℝ) :
    0≤planarSquareCutoff R p ∧ planarSquareCutoff R p≤1 := by
  let χ : ContDiffBump (0:ℝ) := default
  have first := χ.nonneg' (p.1/R)
  have second := χ.nonneg' (p.2/R)
  change 0≤χ (p.1/R)*χ (p.2/R) ∧ χ (p.1/R)*χ (p.2/R)≤1
  exact ⟨mul_nonneg first second,by
    simpa only [mul_one] using
      mul_le_mul χ.le_one (show χ (p.2/R)≤1 from χ.le_one) second zero_le_one⟩

theorem planarSquareCutoff_one {R : ℝ} (positive : 0<R) {p : ℝ × ℝ}
    (small : ‖p‖≤R) : planarSquareCutoff R p=1 := by
  let χ : ContDiffBump (0:ℝ) := default
  have coord (x : ℝ) (bound : |x|≤R) : χ (x/R)=1 := by
    apply χ.one_of_mem_closedBall
    change dist (x/R) 0≤1
    rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos positive]
    exact (div_le_one positive).mpr bound
  have first : |p.1|≤R := (norm_fst_le p).trans small
  have second : |p.2|≤R := (norm_snd_le p).trans small
  change χ (p.1/R)*χ (p.2/R)=1
  rw [coord p.1 first,coord p.2 second,mul_one]

theorem planarSquareCutoff_support {R : ℝ} (positive : 0<R) :
    tsupport (planarSquareCutoff R)⊆closedBall 0 (2*R) := by
  let χ : ContDiffBump (0:ℝ) := default
  apply closure_minimal _ isClosed_closedBall
  intro p hp
  have nonzero : χ (p.1/R)*χ (p.2/R)≠0 := hp
  have coord (x : ℝ) (nonzero : χ (x/R)≠0) : |x|<2*R := by
    have inside : x/R∈ball (0:ℝ) 2 := by
      have member : x/R∈support χ := nonzero
      simpa only [χ.support_eq,show χ.rOut=2 from rfl] using member
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos positive] at inside
    exact (div_lt_iff₀ positive).mp inside
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (coord p.1 (mul_ne_zero_iff.mp nonzero).1).le
    (coord p.2 (mul_ne_zero_iff.mp nonzero).2).le

theorem planarSquareCutoff_derivative_zero {R : ℝ} (positive : 0<R) {p : ℝ × ℝ}
    (small : ‖p‖<R) : fderiv ℝ (planarSquareCutoff R) p=0 := by
  have germ : planarSquareCutoff R =ᶠ[𝓝 p] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr small)] with q hq
    exact planarSquareCutoff_one positive (mem_ball_zero_iff.mp hq).le
  exact germ.fderiv_eq.trans (by simp)

/-- The two-dimensional Dirichlet energy is unchanged by dilation.
This identity is proved from the one-dimensional change of variables. -/
theorem planarSquareCutoff_energy {R : ℝ} (positive : 0<R) :
    planarQuadraticEnergy (fun _ => 0) (planarSquareCutoff R)=
      2*lineDirichletEnergy (default : ContDiffBump (0:ℝ))*
        lineMass (default : ContDiffBump (0:ℝ)) := by
  let χ : ContDiffBump (0:ℝ) := default
  let f := fun x : ℝ => χ (x/R)
  have smoothχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨smooth,compact⟩ := smooth_compact_dilate χ.contDiff χ.hasCompactSupport positive
  have regular := planarSquareCutoff_regular positive
  rw [planarQuadraticEnergy_eq_schrodinger (regular.1.differentiable (by simp)) (fun _ => 0)]
  change planarSchrodingerEnergy (fun _ => 0) (fun p => f p.1*f p.2)=_
  rw [planarSchrodingerEnergy_tensor continuous_const smooth smooth compact compact]
  have zeroEnergy : lineSchrodingerEnergy (fun _ => 0) f=lineDirichletEnergy f := by
    simp only [lineSchrodingerEnergy,lineDirichletEnergy,zero_mul,sub_zero]
  rw [zeroEnergy,lineDirichletEnergy_dilate (smoothχ.differentiable (by simp)) positive,
    lineMass_dilate χ positive]
  field_simp
  ring

/-- Different powers of four have disjoint derivative supports, even
though the cutoff functions themselves have nested supports. -/
theorem planarSquareCutoff_dyadic_orthogonal (p w : ℝ × ℝ) :
    Pairwise (fun i j : ℕ =>
      fderiv ℝ (planarSquareCutoff (4^i)) p w*
        fderiv ℝ (planarSquareCutoff (4^j)) p w=0) := by
  have ordered (i j : ℕ) (lt : i<j) :
      fderiv ℝ (planarSquareCutoff (4^i)) p w*
        fderiv ℝ (planarSquareCutoff (4^j)) p w=0 := by
    by_cases zero : fderiv ℝ (planarSquareCutoff (4^i)) p w=0
    · rw [zero,zero_mul]
    · have member : p∈tsupport (planarSquareCutoff (4^i)) :=
        tsupport_fderiv_apply_subset ℝ w (subset_closure zero)
      have bound : ‖p‖≤2*(4:ℝ)^i := by
        simpa only [mem_closedBall,dist_zero_right] using
          planarSquareCutoff_support (by positivity : 0<(4:ℝ)^i) member
      have grows : (4:ℝ)^(i+1)≤4^j :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt lt)
      rw [pow_succ] at grows
      have small : ‖p‖<(4:ℝ)^j := by nlinarith [pow_pos (by norm_num : (0:ℝ)<4) i]
      rw [planarSquareCutoff_derivative_zero (by positivity) small,_root_.zero_apply,mul_zero]
  intro i j different
  rcases lt_or_gt_of_ne different with lt | gt
  · exact ordered i j lt
  · rw [mul_comm]
    exact ordered j i gt

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planarSquareCutoff_energy
#print axioms TwoAxisHelicoid.planarSquareCutoff_dyadic_orthogonal
