import TwoAxisHelicoid.PaperOnAPhysicalSpiralTheComplexAngularGaussMomentApproximatesTheGaussCoordinateOfAnyMarkWheneverTheWholeCircleIsNearlyFlat
import TwoAxisHelicoid.PaperActualSublinearRadialHorizontalDerivativeDifferencesOnAPhysicalGraphGiveAFiniteUniformCostForTheLogarithmicGaussMomentAcrossAnArbitrarilyLongRectangle
import TwoAxisHelicoid.PaperTheLogarithmicHorizontalGaussFormOnATruePhysicalRectangleSatisfiesTheAngularRadialStokesIdentityFromTheUndividedGaussWedge
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex MeasureTheory
open scoped Interval ContDiff
/-- Compare two actual marked normals. The physical parametrization can be
nonconformal. All bounds on the right are independent of the rectangle length. -/
theorem the_two_marked_gauss_coordinates_on_a_finite_physical_spiral_stay_close_in_terms_of_the_actual_full_turn_slope_and_horizontal_errors
    (G W Q:ℂ→ℂ){T k R M η δ L E:ℝ}(tp:0≤T)(kp:0<k)(rp:0<R)(mp:0≤M)(ep:0≤η)(es:η≤1/2)(lp:0≤L)(cp:0≤E)
    (g₀ g₁:ℂ)(m₀:‖g₀‖≤M)(m₁:‖g₁‖≤M):
    let Z:=fun (x θ:ℝ)=>Complex.equivRealProdCLM.symm (x,θ)
    let J:=Icc (0:ℝ) T
    let K:=Icc (0:ℝ) k
    (∀x∈J,∀θ∈K,let z:=Z x θ
      ContDiffAt ℝ 1 G z ∧ ContDiffAt ℝ 2 W z ∧
      fderiv ℝ G z 1*fderiv ℝ W z I=fderiv ℝ G z I*fderiv ℝ W z 1) →
    (∀x∈J,∀θ∈K,let z:=Z x θ;let r:=R*Real.exp x
      ‖Q z‖=r ∧ ‖W z-Q z‖≤η*r ∧ ‖fderiv ℝ W z I-I*Q z‖≤η*r ∧ ‖fderiv ℝ W z 1‖≤2*r) →
    Q (Z 0 k)=Q (Z 0 0) →
    (∀θ∈K,‖G (Z 0 θ)-g₀‖≤δ ∧ ‖G (Z T θ)-g₁‖≤δ) →
    (∀x∈J,‖G (Z x 0)‖≤M ∧ ‖G (Z x k)-G (Z x 0)‖≤L*Real.exp (-(3/4)*x) ∧
      ‖fderiv ℝ W (Z x k) 1-fderiv ℝ W (Z x 0) 1‖≤E*R*Real.exp (x/4)) →
    ‖g₁-g₀‖≤2*(4*δ+10*M*η)+(4*L+M*(2*E+8*(2*η+4*E)))/(3/4)/k:=by
  intro Z J K smooth fields peri circ seam
  have h₀:(0:ℝ)∈J:=⟨le_rfl,tp⟩
  have hT:T∈J:=⟨tp,le_rfl⟩
  have h₀k:(0:ℝ)∈K:=⟨le_rfl,kp.le⟩
  have hk:k∈K:=⟨kp.le,le_rfl⟩
  let V(v:ℂ)(x θ:ℝ):=fderiv ℝ W (Z x θ) v
  let A(x:ℝ):=∫t in 0..k,G (Z x t)/W (Z x t)*V I x t
  have rpos(x:ℝ):0<R*Real.exp x:=mul_pos rp (Real.exp_pos _)
  have low(x:ℝ)(hx:x∈J)(t:ℝ)(ht:t∈K):R*Real.exp x/2≤‖W (Z x t)‖:=by
    obtain ⟨r,d,-,-⟩:=fields x hx t ht
    have j:=norm_sub_norm_le (Q (Z x t)) (W (Z x t))
    rw [r,norm_sub_rev] at j
    linarith only [j,d,mul_le_mul_of_nonneg_right es (rpos x).le]
  have nz(x:ℝ)(hx:x∈J)(t:ℝ)(ht:t∈K):W (Z x t)≠0:=norm_pos_iff.mp ((half_pos (rpos x)).trans_le (low x hx t ht))
  have rz(x t:ℝ):HasDerivAt (fun s=>Z s t) 1 x:=by
    simpa only [Z,Complex.equivRealProdCLM_symm_apply,Complex.ofRealCLM_apply,Complex.ofReal_one] using (Complex.ofRealCLM.hasDerivAt (x:=x)).add_const ((t:ℂ)*I)
  have tz(x:ℝ):Continuous (Z x):=by dsimp [Z];fun_prop
  have cv(x:ℝ)(hx:x∈J)(t:ℝ)(ht:t∈K)(v:ℂ):ContinuousAt (fun z:ℂ=>fderiv ℝ W z v) (Z x t):=
    (ContinuousLinearMap.apply ℝ ℂ v).continuous.continuousAt.comp (((smooth x hx t ht).2.1.fderiv_right (m:=1) (by norm_num)).continuousAt)
  have int(x:ℝ)(hx:x∈J):IntervalIntegrable (fun t=>G (Z x t)/W (Z x t)*V I x t) volume 0 k:=by
    apply ContinuousOn.intervalIntegrable_of_Icc kp.le
    intro t ht
    exact ((((smooth x hx t ht).1.continuousAt.div (smooth x hx t ht).2.1.continuousAt (nz x hx t ht)).mul (cv x hx t ht I)).comp (tz x).continuousAt).continuousWithinAt
  have get(x:ℝ)(hx:x∈J)(g:ℂ)(mg:‖g‖≤M)(flat:∀t∈K,‖G (Z x t)-g‖≤δ):‖A x-(k:ℂ)*I*g‖≤k*(4*δ+10*M*η):=by
    apply the_complex_angular_moment_on_a_nearly_flat_physical_circle_recovers_its_marked_gauss_coordinate_up_to_the_normal_and_horizontal_errors kp (rpos x) es mp (fun t=>W (Z x t)) (V I x) (fun t=>G (Z x t)) (fun t=>Q (Z x t)) g mg _ (int x hx)
    exact fun t ht=>⟨(fields x hx t ht).1,(fields x hx t ht).2.1,(fields x hx t ht).2.2.1,flat t ht⟩
  have start:=get 0 h₀ g₀ m₀ (fun t ht=>(circ t ht).1)
  have finish:=get T hT g₁ m₁ (fun t ht=>(circ t ht).2)
  let a:ℝ×ℝ:=(0,0)
  let b:ℝ×ℝ:=(T,k)
  have st:=the_change_between_angular_gauss_moments_of_the_true_logarithmic_horizontal_differential_equals_the_difference_of_its_radial_integrals G W a b ⟨tp,kp.le⟩
    (fun p hp=>(smooth p.1 ⟨hp.1.1,hp.2.1⟩ p.2 ⟨hp.1.2,hp.2.2⟩).1)
    (fun p hp=>(smooth p.1 ⟨hp.1.1,hp.2.1⟩ p.2 ⟨hp.1.2,hp.2.2⟩).2.1)
    (fun p hp=>nz p.1 ⟨hp.1.1,hp.2.1⟩ p.2 ⟨hp.1.2,hp.2.2⟩)
    (fun p hp=>(smooth p.1 ⟨hp.1.1,hp.2.1⟩ p.2 ⟨hp.1.2,hp.2.2⟩).2.2)
  have der(x:ℝ)(hx:x∈J)(t:ℝ)(ht:t∈K):HasDerivAt (fun s=>W (Z s t)) (V 1 x t) x:=((smooth x hx t ht).2.1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x (rz x t)
  have edge(t:ℝ)(ht:t∈K):
      ContinuousOn (fun x=>G (Z x t)) J ∧ ContinuousOn (fun x=>W (Z x t)) J ∧ ContinuousOn (fun x=>V 1 x t) J:=by
    exact ⟨fun x hx=>((smooth x hx t ht).1.continuousAt.comp (f:=fun s=>Z s t) (rz x t).continuousAt).continuousWithinAt,
      fun x hx=>(der x hx t ht).continuousAt.continuousWithinAt,fun x hx=>((cv x hx t ht 1).comp (f:=fun s=>Z s t) (rz x t).continuousAt).continuousWithinAt⟩
  have zeroL:=edge 0 h₀k
  have zeroU:=edge k hk
  have initial:‖W (Z 0 k)-W (Z 0 0)‖≤2*η*R:=by
    have r:=(fields 0 h₀ k hk).2.1
    have l:=(fields 0 h₀ 0 h₀k).2.1
    rw [peri] at r
    have j:=dist_triangle (W (Z 0 k)) (Q (Z 0 0)) (W (Z 0 0))
    simp only [dist_eq_norm] at j
    rw [norm_sub_rev (Q (Z 0 0))] at j
    simp only [Real.exp_zero,mul_one] at l r
    linarith only [j,l,r]
  have total:=sublinear_differences_of_the_true_radial_horizontal_derivatives_and_decaying_full_turn_gauss_difference_imply_a_length_independent_total_radial_seam_cost tp rp mp lp cp (show 0≤2*η by positivity)
    (fun x=>G (Z x 0)) (fun x=>G (Z x k)) (fun x=>W (Z x 0)) (fun x=>W (Z x k)) (fun x=>V 1 x 0) (fun x=>V 1 x k) (A 0) (A T)
    (fun x hx=>⟨der x hx 0 h₀k,der x hx k hk⟩) (by
      intro u hu
      simp only [mem_insert_iff,mem_singleton_iff] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
      exacts [zeroL.1,zeroU.1,zeroL.2.1,zeroU.2.1,zeroL.2.2,zeroU.2.2]) initial
    (fun x hx=>⟨(seam x hx).1,low x hx 0 h₀k,low x hx k hk,(fields x hx 0 h₀k).2.2.2,(fields x hx k hk).2.2.2,(seam x hx).2⟩) st
  simpa only [two_mul] using gauss_marks_at_two_physical_radii_stay_close_if_their_true_angular_moments_are_near_and_their_radial_seam_has_small_cost kp start finish total
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_two_marked_gauss_coordinates_on_a_finite_physical_spiral_stay_close_in_terms_of_the_actual_full_turn_slope_and_horizontal_errors
