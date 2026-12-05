import TwoAxisHelicoid.PaperFlatUnorientedNormalsAnnihilateTheOriginalConjugateHeightDifferential
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The orientation sign of a genuine physical normal relative to a fixed
unit vector, away from the orthogonal great circle. -/
def originalPoleOrientationSign (m n:E3):ℝ:=if 0 < inner ℝ n m then 1 else -1

theorem original_pole_orientation_is_locally_constant_where_its_dot_product_is_nonzero
    {X:Type*}[TopologicalSpace X]{F:X→E3}{x:X}(cf:ContinuousAt F x)(m:E3)
    (nz:inner ℝ (F x) m≠0):∀ᶠ y in 𝓝 x,originalPoleOrientationSign m (F y)=originalPoleOrientationSign m (F x):=by
  have h:ContinuousAt (fun y=>inner ℝ (F y) m) x:=cf.inner continuousAt_const
  rcases lt_or_gt_of_ne nz with n|p
  · filter_upwards [h.eventually (gt_mem_nhds n)] with y below
    simp [originalPoleOrientationSign,not_lt_of_gt n,not_lt_of_gt below]
  · filter_upwards [h.eventually (lt_mem_nhds p)] with y above
    simp [originalPoleOrientationSign,p,above]

theorem the_signed_normal_error_vanishes_jointly_at_every_unoriented_pole_limit
    {ι:Type*}{l:Filter ι}(n:ι→E3)(m:E3)(unit:‖m‖=1)
    (near:∀ε>0,∀ᶠ k in l,dist (n k) m<ε ∨ dist (n k) (-m)<ε):
    (∀ᶠ k in l,inner ℝ (n k) m≠0) ∧
    Tendsto (fun k=>n k-originalPoleOrientationSign m (n k) • m) l (𝓝 0):=by
  have plus(w:E3)(close:dist w m<1/2):0 < inner ℝ w m:=by
    have h:=abs_real_inner_le_norm (w-m) m
    rw [inner_sub_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,←dist_eq_norm] at h
    linarith only [h,close,neg_le_abs (inner ℝ w m-1)]
  have minus(w:E3)(close:dist w (-m)<1/2):inner ℝ w m<0:=by
    have h:=abs_real_inner_le_norm (w-(-m)) m
    rw [inner_sub_left,inner_neg_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,←dist_eq_norm] at h
    linarith only [h,close,le_abs_self (inner ℝ w m- -1)]
  constructor
  · filter_upwards [near (1/2) (by norm_num)] with k h
    exact h.elim (fun close=>(plus _ close).ne') (fun close=>(minus _ close).ne)
  · apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [near (min ε (1/2)) (lt_min ep (by norm_num))] with k angle
    rcases angle with p|p
    · rw [originalPoleOrientationSign,ite_eq_left (plus _ (p.trans_le (min_le_right _ _))),one_smul,dist_zero_right,←dist_eq_norm]
      exact p.trans_le (min_le_left _ _)
    · rw [originalPoleOrientationSign,ite_eq_right (not_lt_of_gt (minus _ (p.trans_le (min_le_right _ _)))),neg_smul,one_smul,
        dist_zero_right,←dist_eq_norm]
      exact p.trans_le (min_le_left _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_pole_orientation_is_locally_constant_where_its_dot_product_is_nonzero
#print axioms TwoAxisHelicoid.Paper.the_signed_normal_error_vanishes_jointly_at_every_unoriented_pole_limit

