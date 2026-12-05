import TwoAxisHelicoid.PaperVelocitiesOfAllOriginalChartArcsNearAChosenPointOfTheActualPointedPlaneConvergeInEachPhysicalDirectionWithItsTrueLimitingSpeed
import TwoAxisHelicoid.PaperVanishingCurvatureInOnePointedMaterialWindowForcesAConstantTangentPlaneOnAnActualOpenMinimalDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- A bound for the true original curvature in one spatial neighborhood bounds
the directional speed of the limiting signed Gauss map by the same constant times
the exact physical tangent speed of the limiting minimal chart. -/
theorem CenteredOriginalLimitDisk.limiting_signed_normal_speed_le_original_curvature_bound_times_true_physical_speed
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}
    (Q:CenteredOriginalLimitDisk s q b l)(bp:∀i,0<b i){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {G:ℂ→E3}(label:∀z∈ball (0:ℂ) Q.radius,
      Tendsto (fun i=>N (coordinateToEuclidean (s.position (Q.parameter i z)))) (l:Filter ℕ) (𝓝 (G z)))
    {R C:ℝ}(rp:0<R)(cp:0≤C)
    (control:∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) w)) (coordinateToEuclidean (Q.position 0))<R →
      surfaceCurvatureScale (fun t=>b i • s.position t) w≤C)
    (v:ℂ){g:E3}(der:HasDerivAt (fun t:ℝ=>G (t • v)) g 0):
    ‖g‖≤C*‖coordinateToEuclidean (fderiv ℝ Q.position 0 v)‖:=by
  let V:=coordinateToEuclidean (fderiv ℝ Q.position 0 v)
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i) ∘ Q.parameter i
  let Z:=fun i=>coordinateToEuclidean ∘ Y i
  obtain ⟨r,_,pos,small,_,paths⟩:=Q.recentered_original_radial_subpaths_in_ball rp
  have estimate(ε:ℝ)(ep:0<ε):‖g‖≤C*(‖V‖+ε):=by
    obtain ⟨d,dp,dr,speeds⟩:=Q.sharp_original_physical_speed_near_the_chart_center v ep
    have lim:Tendsto (fun t:ℝ=>t • v) (𝓝 0) (𝓝 (0:ℂ)):=by
      have c:Continuous (fun t:ℝ=>t • v):=continuous_id.smul continuous_const
      simpa only [zero_smul] using (c.continuousAt (x:=0)).tendsto
    have nearby:=lim (ball_mem_nhds (0:ℂ) (lt_min pos dp))
    have mod:∀ᶠ t in 𝓝 (0:ℝ),‖G (t • v)-G 0‖≤C*(‖V‖+ε)*|t|:=by
      filter_upwards [nearby] with t tz
      let z:=t • v
      have zr:z∈ball (0:ℂ) r:=ball_subset_ball (min_le_left _ _) tz
      have zd:z∈ball (0:ℂ) d:=ball_subset_ball (min_le_right _ _) tz
      have zero:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
      apply le_of_tendsto_of_tendsto (((label z (ball_subset_ball small.le zr)).sub (label 0 zero)).norm) tendsto_const_nhds
      filter_upwards [paths,control,speeds] with i arc bound velocity
      let γ:=fun u:ℝ=>Q.parameter i (u • z)
      have deriv(u:ℝ)(hu:u∈Icc (0:ℝ) 1):= ((arc z zr u hu).2.1.add_const (b i • X (q i)))
      have vel(u:ℝ)(hu:u∈Icc (0:ℝ) 1):‖fderiv ℝ (Z i) (u • z) z‖ ≤ |t| * (‖V‖+ε):=by
        have ud:u • z∈ball (0:ℂ) d:=by
          rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hu.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt (mem_ball_zero_iff.mp zd)
        have dF:fderiv ℝ (Z i) (u • z)=coordinateToEuclidean.comp (fderiv ℝ (Y i) (u • z)):=
          (coordinateToEuclidean.hasFDerivAt.comp _ (Q.differentiable i _ (ball_subset_ball dr.le ud)).hasFDerivAt).fderiv
        rw [dF,ContinuousLinearMap.comp_apply,show z=t • v from rfl,map_smul,map_smul,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (velocity (u • z) ud).le (abs_nonneg _)
      have h:=original_scaled_curve_normal_variation s normal (bp i) (γ:=γ) cp (fun u hu=>by
        simpa only [X,γ,Y,Z,centeredCurvatureDilation,comp_apply,comp_def,map_smul,map_sub,smul_sub,sub_add_cancel] using deriv u hu)
        (fun u hu=>bound _ (arc z zr u hu).1) vel
      change ‖N (X (Q.parameter i ((1:ℝ) • z)))-N (X (Q.parameter i ((0:ℝ) • z)))‖≤C*(|t| * (‖V‖+ε)) at h
      rw [one_smul,zero_smul] at h
      exact h.trans_eq (by ring)
    apply le_of_tendsto_of_tendsto der.tendsto_slope.norm tendsto_const_nhds
    filter_upwards [mod.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with t upper ne
    have nz:t≠0:=ne
    have bnd:=mul_le_mul_of_nonneg_left upper (inv_nonneg.mpr (abs_nonneg t))
    simp only [slope_def_module,sub_zero,zero_smul,norm_smul,Real.norm_eq_abs,abs_inv]
    calc |t|⁻¹*‖G (t • v)-G 0‖ ≤ |t|⁻¹*(C*(‖V‖+ε)*|t|):=bnd
         _=C*(‖V‖+ε):=by field_simp [abs_ne_zero.mpr nz]
  have converge:Tendsto (fun ε:ℝ=>C*(‖V‖+ε)) (𝓝[>] 0) (𝓝 (C*‖V‖)):=by
    have c:Continuous (fun ε:ℝ=>C*(‖V‖+ε)):=continuous_const.mul (continuous_const.add continuous_id)
    have all:=(c.continuousAt (x:=(0:ℝ))).tendsto
    simpa only [add_zero] using (all.mono_left nhdsWithin_le_nhds : Tendsto (fun ε:ℝ=>C*(‖V‖+ε)) (𝓝[>] 0) (𝓝 (C*(‖V‖+0))))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds converge (eventually_of_mem self_mem_nhdsWithin (fun ε h=>estimate ε h))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.limiting_signed_normal_speed_le_original_curvature_bound_times_true_physical_speed

