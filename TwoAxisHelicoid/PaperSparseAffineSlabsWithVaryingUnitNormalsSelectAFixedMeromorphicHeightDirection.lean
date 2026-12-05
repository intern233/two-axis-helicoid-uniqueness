import TwoAxisHelicoid.PaperOneAffineRealSlabOnAnInnerHolomorphicCircleBoundsTheWeightedDerivativeThroughoutItsOuterAnnulus
import TwoAxisHelicoid.PaperRawEssentialGauss
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function Matrix
open scoped Topology Matrix

/-- The normals and offsets of the sparse slabs may both vary. Compactness of
the unit sphere and the annular derivative bound select a single genuine unit
direction of inverse-square differential growth throughout the puncture. -/
theorem moving_sparse_affine_slabs_select_one_fixed_inverse_square_direction
    (P : Fin 3 → ℂ → ℂ) {R C : ℝ} (rp : 0<R) (cp : 0<C)
    (hol : ∀ j z, 0<‖z‖ → ‖z‖<R → AnalyticAt ℂ (P j) z)
    (slab : ∀ ε>0, ∃ r∈Ioo (0:ℝ) ε, ∃ a:E3, ‖a‖=1 ∧ ∃ c:ℝ, ∀ z:ℂ, ‖z‖=r →
      |((fun j => (a j:ℂ)) ⬝ᵥ (fun j => P j z)).re-c|≤C/r) :
    ∃ a : E3, ‖a‖=1 ∧ ∃ B : ℝ, 0≤B ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      ‖z‖^2*‖(fun j => (a j:ℂ)) ⬝ᵥ (fun j => deriv (P j) z)‖≤B := by
  let F := fun (a : E3) z => (fun j => (a j:ℂ)) ⬝ᵥ (fun j => P j z)
  let D := fun (a : E3) z => (fun j => (a j:ℂ)) ⬝ᵥ (fun j => deriv (P j) z)
  have aF (a : E3) (z : ℂ) (p : 0<‖z‖) (s : ‖z‖<R) : AnalyticAt ℂ (F a) z := by
    simpa only [F,vec3_dotProduct] using! (((analyticAt_const.mul (hol 0 z p s)).add
      (analyticAt_const.mul (hol 1 z p s))).add (analyticAt_const.mul (hol 2 z p s)) :
      AnalyticAt ℂ (fun v => (a 0:ℂ)*P 0 v+(a 1:ℂ)*P 1 v+(a 2:ℂ)*P 2 v) z)
  have dF (a : E3) (z : ℂ) (p : 0<‖z‖) (s : ‖z‖<R) : HasDerivAt (F a) (D a z) z := by
    simpa only [F,D,vec3_dotProduct] using! ((((hol 0 z p s).differentiableAt.hasDerivAt.const_mul (a 0:ℂ)).add
      ((hol 1 z p s).differentiableAt.hasDerivAt.const_mul (a 1:ℂ))).add
      ((hol 2 z p s).differentiableAt.hasDerivAt.const_mul (a 2:ℂ)) : HasDerivAt
        (fun v => (a 0:ℂ)*P 0 v+(a 1:ℂ)*P 1 v+(a 2:ℂ)*P 2 v) _ z)
  let b := R/2
  have bp : 0<b := half_pos rp
  have bR : b<R := half_lt_self rp
  let K := sphere (0:E3) 1 ×ˢ sphere (0:ℂ) b
  let measure := fun x : E3 × ℂ => |(F x.1 x.2).re|+‖x.2‖^2*‖D x.1 x.2‖
  have compact : IsCompact K := (isCompact_sphere (0:E3) 1).prod (isCompact_sphere (0:ℂ) b)
  have cont : ContinuousOn measure K := by
    intro x hx
    have size : ‖x.2‖=b := mem_sphere_zero_iff_norm.mp hx.2
    have ea (j : Fin 3) : ContinuousAt (fun x : E3 × ℂ => (x.1 j:ℂ)) x :=
      (Complex.continuous_ofReal.comp ((_root_.PiLp.continuous_apply 2 _ j).comp continuous_fst)).continuousAt
    have ev (j : Fin 3) := (hol j x.2 (size ▸ bp) (size ▸ bR)).continuousAt.comp continuous_snd.continuousAt
    have ed (j : Fin 3) := (hol j x.2 (size ▸ bp) (size ▸ bR)).deriv.continuousAt.comp continuous_snd.continuousAt
    have H : ContinuousAt (fun x : E3 × ℂ => F x.1 x.2) x := by
      simpa only [F,vec3_dotProduct] using! (((ea 0).mul (ev 0)).add ((ea 1).mul (ev 1))).add ((ea 2).mul (ev 2))
    have W : ContinuousAt (fun x : E3 × ℂ => D x.1 x.2) x := by
      simpa only [D,vec3_dotProduct] using! (((ea 0).mul (ed 0)).add ((ea 1).mul (ed 1))).add ((ea 2).mul (ed 2))
    exact ((Complex.continuous_re.continuousAt.comp H).abs.add
      ((continuous_snd.continuousAt.norm.pow 2).mul W.norm)).continuousWithinAt
  obtain ⟨B,outer⟩ := compact.exists_bound_of_continuousOn cont
  have cap (a : E3) (unit : ‖a‖=1) (z : ℂ) (sz : ‖z‖=b) :
      |(F a z).re|≤|B| ∧ ‖z‖^2*‖deriv (F a) z‖≤|B| := by
    have major := (le_abs_self (measure (a,z))).trans ((show |measure (a,z)|≤B from
      outer (a,z) ⟨mem_sphere_zero_iff_norm.mpr unit,mem_sphere_zero_iff_norm.mpr sz⟩).trans (le_abs_self B))
    change |(F a z).re|+‖z‖^2*‖D a z‖≤|B| at major
    rw [(dF a z (sz ▸ bp) (sz ▸ bR)).deriv]
    exact ⟨by linarith [mul_nonneg (sq_nonneg ‖z‖) (norm_nonneg (D a z))],by linarith [abs_nonneg (F a z).re]⟩
  choose r rr a unit c thin using fun n : ℕ=>slab (1/((n:ℝ)+1)) (by positivity)
  have limR : Tendsto r atTop (𝓝 0) := squeeze_zero (fun n=>(rr n).1.le) (fun n=>(rr n).2.le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨v,vv,k,inc,cv⟩ := (isCompact_sphere (0:E3) 1).tendsto_subseq
    (fun n=>mem_sphere_zero_iff_norm.mpr (unit n))
  refine ⟨v,mem_sphere_zero_iff_norm.mp vv,32*(|B|+2*C),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) bp)] with z nz sm
  have zp : 0<‖z‖ := norm_pos_iff.mpr nz
  have zb := mem_ball_zero_iff.mp sm
  have bd : ∀ᶠ n in atTop, ‖z‖^2*‖D (a (k n)) z‖≤32*(|B|+2*C) := by
    have lr := limR.comp inc.tendsto_atTop
    filter_upwards [lr.eventually_lt_const zero_lt_one,lr.eventually_lt_const (by linarith : 0<b/4),
      lr.eventually_lt_const (half_pos zp)] with n one four small
    change r (k n)<1 at one
    change r (k n)<b/4 at four
    change r (k n)<‖z‖/2 at small
    have good := one_inner_affine_height_slab_gives_an_inverse_square_derivative_bound_on_the_outer_annulus
      (rr (k n)).1 one.le (by linarith : 4*r (k n)<b) bR (abs_nonneg B) cp (aF (a (k n))) (cap _ (unit _)) (thin (k n)) z (by linarith) zb.le
    rwa [(dF _ z zp (zb.trans bR)).deriv] at good
  have cd : Continuous (fun v : E3 => D v z) := by
    simp only [D,vec3_dotProduct]
    fun_prop
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul ((cd.continuousAt.tendsto.comp cv).norm))
    tendsto_const_nhds bd

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.moving_sparse_affine_slabs_select_one_fixed_inverse_square_direction
