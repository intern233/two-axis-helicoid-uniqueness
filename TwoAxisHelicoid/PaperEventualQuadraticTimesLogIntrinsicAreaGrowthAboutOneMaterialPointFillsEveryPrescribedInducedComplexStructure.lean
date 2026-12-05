import TwoAxisHelicoid.PaperDivergenceOfIntrinsicShellResistancesForOneMaterialCenterFillsTheEndInItsPrescribedComplexStructure
import Mathlib.Analysis.PSeries
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

/-- An eventual quadratic-times-logarithmic bound for the area of the
true intrinsic balls about one fixed material point suffices for Construction 2.9(2), for the given
normal and induced complex structure. -/
theorem paper_construction_2_9_part_2_of_quadratic_logarithmic_intrinsic_ball_area
    (s:PaperSurface) (o:s.carrier) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) {C:ℝ} (cp:0<C)
    (growth:∀ᶠ R:ℝ in atTop,s.physicalRiemannianArea.real
      {q|riemannianEDistOf s.physicalInducedMetric o q < ENNReal.ofReal R} ≤ C*R^2*(1+Real.log R)):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  apply paper_construction_2_9_part_2_of_divergent_intrinsic_shell_resistances s o hs normal hS
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier := s.topologicalType.symm.pathConnectedSpace
  let _ := intrinsicSurfaceMetric s.physicalInducedMetric
  intro H hp
  obtain ⟨G,area⟩:=eventually_atTop.1 growth
  let K:=max H (max 1 G)
  have hK:H≤K:=le_max_left _ _
  have kp:0<K:=hp.trans_le hK
  have k1:1≤K:=(le_max_left 1 G).trans (le_max_right _ _)
  have kG:G≤K:=(le_max_right 1 G).trans (le_max_right _ _)
  let r(i:ℕ):=K*(4:ℝ)^i
  have rp(i:ℕ):0<r i:=mul_pos kp (by positivity)
  have kr(i:ℕ):K≤r i:=le_mul_of_one_le_right kp.le (one_le_pow₀ (by norm_num))
  have ord(i j:ℕ)(lt:i<j):2*r i<r j:=by
    have p:(4:ℝ)^(i+1)≤4^j:=pow_le_pow_right₀ (by norm_num) lt
    have e:4*r i=r (i+1):=by dsimp [r];rw [pow_succ];ring
    have mono:r (i+1)≤r j:=mul_le_mul_of_nonneg_left p kp.le
    linarith [rp i]
  refine ⟨r,fun i=>2*r i,fun i=>⟨hK.trans (kr i),by linarith [rp i]⟩,?_,?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne ne with ij|ji
    · exact (ord i j ij).not_ge (hj.1.trans hi.2)
    · exact (ord j i ji).not_ge (hi.1.trans hj.2)
  let b:=1+Real.log (3*K)+Real.log 4
  have lg:0≤Real.log (3*K):=Real.log_nonneg (by linarith)
  have l4:0≤Real.log 4:=Real.log_nonneg (by norm_num)
  have bp:0<b:=by dsimp [b];linarith
  let D:=9*C*b
  have dp:0<D:=by dsimp [D];positivity
  let μ:=s.physicalRiemannianArea
  let _ : MeasurableSpace s.carrier := borel s.carrier
  let _ : BorelSpace s.carrier := ⟨rfl⟩
  let _ := s.physical_sigmaCompactSpace
  let _ : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  let E(i:ℕ):={q:s.carrier|(riemannianEDistOf s.physicalInducedMetric o q).toReal∈Icc (r i) (2*r i)}
  have bound(i:ℕ):μ (E i)≤ENNReal.ofReal (D*(i+1)*(r i)^2):=by
    let V := {q:s.carrier | riemannianEDistOf s.physicalInducedMetric o q < ENNReal.ofReal (3*r i)}
    let W := {q:s.carrier | riemannianEDistOf s.physicalInducedMetric o q ≤ ENNReal.ofReal (3*r i)}
    have sb : E i ⊆ V := by
      intro q h
      have close := h.2
      change (riemannianEDistOf s.physicalInducedMetric o q).toReal ≤ 2*r i at close
      rw [←intrinsicSurfaceMetric_edist,edist_dist,ENNReal.toReal_ofReal dist_nonneg] at close
      change riemannianEDistOf s.physicalInducedMetric o q < _
      rw [←intrinsicSurfaceMetric_edist,edist_dist,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
      linarith [rp i]
    have finite : μ V ≠ ⊤ := ((measure_mono (show V⊆W from fun q h=>(show riemannianEDistOf s.physicalInducedMetric o q < ENNReal.ofReal (3*r i) from h).le)).trans_lt
      (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s o (by positivity:0≤3*r i)).measure_lt_top).ne
    apply (measure_mono sb).trans
    rw [←ENNReal.ofReal_toReal finite]
    apply ENNReal.ofReal_le_ofReal
    change μ.real V ≤ _
    apply (area (3*r i) (by linarith [kr i,rp i])).trans
    have eq:Real.log (3*r i)=Real.log (3*K)+(i:ℝ)*Real.log 4:=by
      rw [show 3*r i=(3*K)*4^i by dsimp [r];ring,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have log:1+Real.log (3*r i)≤b*(i+1):=by
      rw [eq];dsimp [b]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) lg]
    calc
      _ ≤ C*(3*r i)^2*(b*(i+1)):=mul_le_mul_of_nonneg_left log (by positivity)
      _ = _:=by dsimp [D];ring
  let f(i:ℕ):ℝ:=1/(D*(i+1))
  have lower(i:ℕ):ENNReal.ofReal (f i)≤(ENNReal.ofReal (2*r i-r i))^2/μ (E i):=by
    have id:2*r i-r i=r i:=by ring
    rw [id,←ENNReal.ofReal_pow (rp i).le]
    apply le_trans _ (ENNReal.div_le_div_left (bound i) _)
    rw [←ENNReal.ofReal_div_of_pos (mul_pos (mul_pos dp (by positivity)) (sq_pos_of_pos (rp i)))]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    dsimp [f]
    field_simp [(rp i).ne']
  change (∑'i,(ENNReal.ofReal (2*r i-r i))^2/μ (E i))=⊤
  by_contra finite
  have fin:(∑'i,ENNReal.ofReal (f i))<⊤:=(ENNReal.tsum_le_tsum lower).trans_lt (lt_top_iff_ne_top.mpr finite)
  have summ:Summable f:=by
    have h:=ENNReal.summable_toReal fin.ne
    exact h.congr fun i=>ENNReal.toReal_ofReal (show 0≤f i by dsimp [f];positivity)
  have shifted:Summable (fun i:ℕ=>1/((i:ℝ)+1)):=by
    apply (summ.mul_left D).congr
    intro i
    dsimp [f]
    field_simp [dp.ne']
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add,Nat.cast_one] using shifted
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_quadratic_logarithmic_intrinsic_ball_area

