import TwoAxisHelicoid.PaperAtAGenuineMeromorphicPoleAnArbitrarilySmallRelativePunctureMotionHasArbitrarilySmallRelativeHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- The radius and the admissible relative parameter motion are uniform
for all samples, so the conclusion can be used for the entire image
of one actual continuous material path. -/
theorem each_true_meromorphic_pole_has_a_uniform_relative_modulus_on_the_punctured_disk
    {F:ℂ→ℂ}(mer:MeromorphicAt F 0){n:ℕ}(ord:meromorphicOrderAt F 0=((-(n:ℤ):ℤ):WithTop ℤ)):
    ∀ε>0,∃δ>0,∃r>0,∀p q:ℂ,p≠0→‖p‖<r→‖q-p‖<δ*‖p‖→‖F q-F p‖<ε*‖F p‖:=by
  intro ε ep
  by_contra! bad
  let u:=fun i:ℕ=>1/((i:ℝ)+1)
  have pos(i:ℕ):0<u i:=by dsimp [u];positivity
  have zero:Tendsto u atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  choose p q pn cut slope fail using fun i:ℕ=>bad (u i) (pos i) (u i) (pos i)
  have psmall:Tendsto p atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) (fun i=>(cut i).le) zero)
  have p0:Tendsto p atTop (𝓝[≠](0:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨psmall,.of_forall pn⟩
  have ratio(i:ℕ):‖q i/p i-1‖<u i:=by
    rw [show q i/p i-1=(q i-p i)/p i by field_simp [pn i],norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr (pn i))).mpr (slope i)
  have close:Tendsto (fun i=>q i/p i) atTop (𝓝 1):=tendsto_iff_dist_tendsto_zero.mpr (by
    simpa only [dist_eq_norm] using squeeze_zero (fun i=>norm_nonneg (q i/p i-1)) (fun i=>(ratio i).le) zero)
  have out:=(relative_perturbations_of_an_actual_pole_preserve_its_complex_value_to_relative_error mer ord p0 close).2
  have near:∀ᶠ i in atTop,‖F (q i)/F (p i)-1‖<ε:=by simpa only [Metric.mem_ball,dist_eq_norm] using out.eventually (ball_mem_nhds (1:ℂ) ep)
  obtain ⟨v,av,nv,form⟩:=(meromorphicOrderAt_eq_int_iff mer).mp ord
  have fa:∀ᶠ i in atTop,F (p i)≠0:=by
    filter_upwards [p0.eventually form,(av.continuousAt.tendsto.comp psmall).eventually_ne nv] with i eq nz
    rw [eq,sub_zero,smul_eq_mul];exact mul_ne_zero (zpow_ne_zero _ (pn i)) nz
  obtain ⟨i,nn,fn⟩:=(near.and fa).exists
  rw [show F (q i)/F (p i)-1=(F (q i)-F (p i))/F (p i) by field_simp [fn],norm_div,div_lt_iff₀ (norm_pos_iff.mpr fn)] at nn
  exact (fail i).not_gt nn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_true_meromorphic_pole_has_a_uniform_relative_modulus_on_the_punctured_disk
