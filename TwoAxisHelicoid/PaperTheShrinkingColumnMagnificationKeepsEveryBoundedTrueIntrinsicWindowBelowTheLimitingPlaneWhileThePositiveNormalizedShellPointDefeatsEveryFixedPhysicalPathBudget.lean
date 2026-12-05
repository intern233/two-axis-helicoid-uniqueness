import TwoAxisHelicoid.PaperOnTheSameFilterAnExpandingOneSidedTrueIntrinsicWindowWithOppositeSignedFiveRadiusColumnDisksYieldsAShrinkingSecondaryScaleAndActualNormalizedUnitShellMaterialBeyondEveryFiniteIntrinsicBudget
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology RealInnerProductSpace ENNReal
theorem every_bounded_intrinsic_window_of_the_shrinking_secondary_column_scale_stays_below_a_vanishing_height_and_the_positive_shell_witness_fails_every_fixed_normalized_physical_path_budget
    (s:PaperSurface){a r S:ℕ→ℝ}(ap:∀i,0<a i)(rp:∀i,0<r i){l:Filter ℕ}(sh:Tendsto r l (𝓝 0))(grow:Tendsto S l atTop)
    (cv:Tendsto (fun i=>(S i)⁻¹/r i) l (𝓝 0))(p q:ℕ→s.carrier){w n:E3}(wl:inner ℝ w n=0):
    let X:=fun i (v:s.carrier)=>a i • coordinateToEuclidean (s.position v)
    let Z:=fun i (x:s.carrier)=>(r i)⁻¹ • (X i x-w)
    (∀ᶠ i in l,∀x:s.carrier,(HasShortPhysicalPath (X i) (p i) x (S i) ∨ riemannianEDistOf s.physicalInducedMetric (p i) x<ENNReal.ofReal (S i/a i)) → inner ℝ (X i x) n<(S i)⁻¹) →
    (∀ᶠ i in l,otherHalfLemmaBHMax 1/8 < inner ℝ (Z i (q i)) n) →
    ∀L>0,∀ε>0,∀ᶠ i in l,¬HasShortPhysicalPath (Z i) (p i) (q i) L ∧
      ∀x:s.carrier,(HasShortPhysicalPath (Z i) (p i) x L ∨ riemannianEDistOf s.physicalInducedMetric (p i) x<ENNReal.ofReal (L*r i/a i)) → inner ℝ (Z i x) n<ε:=by
  intro X Z top high L _Lp ε ep
  have small:Tendsto (fun i=>r i*L) l (𝓝 0):=by simpa only [zero_mul] using sh.mul_const L
  have cap:0<otherHalfLemmaBHMax 1/8:=div_pos (otherHalfLemmaBHMax_pos zero_lt_one) (by norm_num)
  filter_upwards [top,high,small.eventually_lt_const zero_lt_one,grow.eventually_gt_atTop 1,cv.eventually_lt_const (lt_min ep cap)] with i ceiling large little above tiny
  have scale(x y:s.carrier):dist (X i x) (X i y)=r i*dist (Z i x) (Z i y):=by
    have pull:dist (Z i x) (Z i y)=(r i)⁻¹*dist (X i x) (X i y):=by
      change dist ((r i)⁻¹ • (X i x-w)) ((r i)⁻¹ • (X i y-w))=_
      rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr (rp i)).le,dist_sub_right]
    rw [pull,←mul_assoc,mul_inv_cancel₀ (rp i).ne',one_mul]
  have phys(x:s.carrier)(h:HasShortPhysicalPath (Z i) (p i) x L):HasShortPhysicalPath (X i) (p i) x (S i):=
    (h.of_dist_scale (rp i) scale).mono (little.trans above).le
  have thin(x:s.carrier)(h:inner ℝ (X i x) n<(S i)⁻¹):inner ℝ (Z i x) n < min ε (otherHalfLemmaBHMax 1/8):=by
    change inner ℝ ((r i)⁻¹ • (X i x-w)) n<_
    rw [real_inner_smul_left,inner_sub_left,wl,sub_zero,←div_eq_inv_mul]
    exact (div_lt_div_of_pos_right h (rp i)).trans tiny
  constructor
  · intro h;exact ((thin _ (ceiling _ (Or.inl (phys _ h)))).trans_le (min_le_right _ _)).not_gt large
  · intro x h
    refine LT.lt.trans_le ?_ (min_le_left ε (otherHalfLemmaBHMax 1/8))
    rcases h with path|path
    · exact thin _ (ceiling _ (Or.inl (phys _ path)))
    · have le:L*r i≤S i:=by rw [mul_comm];exact (little.trans above).le
      exact thin _ (ceiling _ (Or.inr (path.trans_le (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right le (ap i).le)))))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_bounded_intrinsic_window_of_the_shrinking_secondary_column_scale_stays_below_a_vanishing_height_and_the_positive_shell_witness_fails_every_fixed_normalized_physical_path_budget
