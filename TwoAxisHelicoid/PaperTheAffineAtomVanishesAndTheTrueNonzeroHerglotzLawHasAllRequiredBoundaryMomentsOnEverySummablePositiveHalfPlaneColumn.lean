import TwoAxisHelicoid.PaperSummablePositivePoissonSamplesForceAnActualFiniteFirstBoundaryMomentEverywhereAndFiniteQuadraticBoundaryMassOnTheEntireUpperRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ENNReal BigOperators
/-- A finite measure with finite quadratic mass above one cut has finite quadratic mass above every finite cut. -/
theorem integrable_quadratic_boundary_mass_on_every_upper_ray_of_one_upper_ray (ν:Measure ℝ)[IsFiniteMeasure ν]{a:ℝ}
    (bound:IntegrableOn (fun s:ℝ=>1+s^2) (Ici a) ν)(l:ℝ):IntegrableOn (fun s:ℝ=>1+s^2) (Ici l) ν:=by
  have compact:IntegrableOn (fun s:ℝ=>1+s^2) (Icc l a) ν:=
    (continuous_const.add (continuous_id.pow 2)).continuousOn.integrableOn_compact isCompact_Icc
  exact (compact.union bound).mono_set (fun s hs=>by by_cases h:a≤s; exact Or.inr h;exact Or.inl ⟨hs,le_of_not_ge h⟩)
/-- Summability forces disappearance of the affine atom. The same nonzero measure then has the actual finite drift moment everywhere and finite quadratic mass above each finite cut. -/
theorem a_positive_holomorphic_right_halfplane_function_with_summable_real_column_values_has_zero_affine_atom_and_one_nonzero_real_herglotz_law_with_all_the_required_moments
    (G:ℂ→ℂ)(an:AnalyticOnNhd ℂ G {w|0<w.re})(pos:∀w,0<w.re→0<(G w).re)
    (w:ℕ→ℂ){e M B:ℝ}(ep:0<e)(bp:0<B)(wall:∀k,e≤(w k).re ∧ (w k).re≤M)
    (step:∀k,(w (k+1)).im≤(w k).im+B)(rise:Tendsto (fun k=>(w k).im) atTop atTop)
    (reach:∀k,|(w k).im|≤B*(k+1))(sum:Summable fun k=>(G (w k)).re):
    ∃ν:Measure ℝ,IsFiniteMeasure ν ∧ ν≠0 ∧ Integrable (fun s:ℝ=>|s|) ν ∧ (∀l:ℝ,IntegrableOn (fun s:ℝ=>1+s^2) (Ici l) ν) ∧
      ∀z,0<z.re→Integrable (normalizedRightCauchy z) ν ∧ G z=((G 1).im:ℂ)*I+((G 1).re:ℂ)*(∫s,normalizedRightCauchy z s ∂ν):=by
  obtain ⟨b,ν,nb,mf,rep⟩:=every_positive_holomorphic_right_halfplane_function_has_a_genuine_finite_real_boundary_measure_and_a_nonnegative_affine_atom_giving_its_normalized_cauchy_integrals G an pos
  let _:=mf
  let p(k:ℕ)(s:ℝ):ℝ:=columnNormalizedPoisson (w k).re (w k).im s
  have nn(k:ℕ)(s:ℝ):0≤p k s:=columnNormalizedPoisson_nonneg (ep.trans_le (wall k).1) _ _
  have vals(k:ℕ):p k = fun s=>(normalizedRightCauchy (w k) s).re:=funext fun s=>(normalizedRightCauchy_re _ s).symm
  have pi(k:ℕ):Integrable (p k) ν:=by rw [vals];exact (rep _ (ep.trans_le (wall k).1)).1.re
  have realrep(k:ℕ):(G (w k)).re=(G 1).re*(b*(w k).re+∫s,p k s ∂ν):=by
    have v:=congrArg Complex.re (rep _ (ep.trans_le (wall k).1)).2
    have ix:(∫s,p k s ∂ν)=(∫s,normalizedRightCauchy (w k) s ∂ν).re:=by rw [vals];exact integral_re (rep _ (ep.trans_le (wall k).1)).1
    rw [ix]
    simpa [Complex.mul_re] using v
  have cpos:0<(G 1).re:=pos 1 (by simp)
  have minor(k:ℕ):(G 1).re*(b*e)≤(G (w k)).re:=by
    rw [realrep]
    apply mul_le_mul_of_nonneg_left _ cpos.le
    have non:0≤∫s,p k s ∂ν:=integral_nonneg (nn k)
    linarith [mul_le_mul_of_nonneg_left (wall k).1 nb]
  have vanish:b=0:=by
    have leq:=le_of_tendsto_of_tendsto' (tendsto_const_nhds (x:=(G 1).re*(b*e))) sum.tendsto_atTop_zero minor
    by_contra h
    exact (not_lt_of_ge leq) (mul_pos cpos (mul_pos (lt_of_le_of_ne nb (Ne.symm h)) ep))
  have ps:Summable fun k=>∫s,p k s ∂ν:=by
    apply Summable.of_nonneg_of_le (fun k=>integral_nonneg (nn k)) _ (sum.mul_left (G 1).re⁻¹)
    intro k
    simp only [realrep,vanish,zero_mul,zero_add,←mul_assoc,inv_mul_cancel₀ cpos.ne',one_mul,le_refl]
  obtain ⟨first,quadratic⟩:=summable_integrals_of_true_normalized_right_poisson_samples_force_integrable_first_moment_and_finite_upper_quadratic_boundary_mass ν _ _ ep bp wall step rise reach pi ps
  have data(z:ℂ)(hp:0<z.re):Integrable (normalizedRightCauchy z) ν ∧ G z=((G 1).im:ℂ)*I+((G 1).re:ℂ)*(∫s,normalizedRightCauchy z s ∂ν):=by
    simpa only [vanish,Complex.ofReal_zero,zero_mul,zero_add] using rep z hp
  refine ⟨ν,mf,?_,first,integrable_quadratic_boundary_mass_on_every_upper_ray_of_one_upper_ray ν quadratic,data⟩
  intro nv
  have h:=congrArg Complex.re (data 1 (by simp)).2
  simp [nv,Complex.mul_re] at h
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_holomorphic_right_halfplane_function_with_summable_real_column_values_has_zero_affine_atom_and_one_nonzero_real_herglotz_law_with_all_the_required_moments
