import TwoAxisHelicoid.PaperAnyHarmonicConformalDiskInAnyBoundedSpatialSlabHasBothTranslatedInteriorAndProperExteriorLogarithmicBarriers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace ContDiff BigOperators

/-- Product distance to finitely many prescribed spatial poles is a
continuous exhaustion, with zero set precisely those poles. -/
theorem the_product_distance_to_a_nonempty_finite_spatial_set_is_a_continuous_proper_radius
    (P:Finset E3)(ne:P.Nonempty):
    let r:=fun x:E3=>∏p∈P,‖x-p‖
    Continuous r ∧ (∀x:E3,r x=0 ↔ x∈P) ∧
      (∀K:ℝ,∃B:ℝ,∀x:E3,B<‖x‖→K<r x) ∧
      ∀B:ℝ,∃K:ℝ,∀x:E3,‖x‖≤B → r x≤K:=by
  classical
  intro r
  have c:Continuous r:=continuous_finsetProd _ (fun p _=>(continuous_id.sub continuous_const).norm)
  refine ⟨c,?_,?_,?_⟩
  · intro x
    simp [r,Finset.prod_eq_zero_iff,sub_eq_zero]
  · intro K
    obtain ⟨M,bd⟩:=P.finite_toSet.isCompact.bddAbove_image (f:=fun x:E3=>‖x‖) continuous_norm.continuousOn
    obtain ⟨p,hp⟩:=ne
    refine ⟨M+max 1 K,?_⟩
    intro x hx
    have cmp(q:E3)(hq:q∈P):max 1 K<‖x-q‖:=by
      have tri:‖x‖≤‖x-q‖+‖q‖:=by simpa only [sub_add_cancel] using norm_add_le (x-q) q
      have bq:‖q‖≤M:=bd ⟨q,hq,rfl⟩
      linarith
    have rest:1≤∏q∈P.erase p,‖x-q‖:=Finset.one_le_prod₀ (fun q hq=>(le_max_left (1:ℝ) K).trans (cmp q (Finset.mem_of_mem_erase hq)).le)
    calc K<‖x-p‖:=(le_max_right _ _).trans_lt (cmp p hp)
         _≤‖x-p‖*(∏q∈P.erase p,‖x-q‖):=le_mul_of_one_le_right (norm_nonneg _) rest
         _=r x:=Finset.mul_prod_erase P (fun q=>‖x-q‖) hp
  · intro B
    obtain ⟨K,bk⟩:=(isCompact_closedBall (0:E3) B).bddAbove_image c.continuousOn
    exact ⟨K,fun x hx=>bk ⟨x,by simpa only [mem_closedBall,dist_zero_right] using hx,rfl⟩⟩

/-- The logarithm of this product is analytic and subharmonic wherever
the actual harmonic conformal disk avoids the poles. -/
theorem the_logarithm_of_the_product_distance_to_finitely_many_omitted_poles_is_subharmonic
    {Z:ℂ→E3}(P:Finset E3)
    (geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖))
    (off:∀z∈complexUnitDisk,∀p∈P,Z z≠p){z:ℂ}(zd:z∈complexUnitDisk):
    let f:=fun w=>Real.log (∏p∈P,‖Z w-p‖)
    AnalyticAt ℝ f z ∧ 0≤(Δ f) z:=by
  classical
  intro f
  let G:=fun (B:Finset E3) w=>∑p∈B,Real.log ‖Z w-p‖
  have sub(B:Finset E3)(inc:B⊆P):AnalyticAt ℝ (G B) z ∧ 0≤(Δ (G B)) z:=by
    induction B using Finset.induction_on with
    | empty => simp [G,analyticAt_const]
    | @insert p B pb ih =>
      have b:=ih (fun q hq=>inc (Finset.mem_insert_of_mem hq))
      have a:=a_translated_logarithmic_radius_is_analytic_subharmonic_on_every_physical_conformal_disk
        (geo z zd).1 (geo z zd).2 p (off z zd p (inc (Finset.mem_insert_self p B)))
      have eq:G (insert p B)=(fun w=>Real.log ‖Z w-p‖)+G B:=funext fun w=>by simp only [G,Finset.sum_insert pb,Pi.add_apply]
      rw [eq]
      exact ⟨a.1.add b.1,(a.1.contDiffAt.laplacian_add b.1.contDiffAt) ▸ add_nonneg a.2 b.2⟩
  have eq:f=ᶠ[𝓝 z] G P:=Filter.eventually_of_mem (isOpen_ball.mem_nhds zd) (fun w hw=>Real.log_prod (fun p hp=>norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off w hw p hp))))
  have g:=sub P (by rfl)
  refine ⟨g.1.congr eq.symm,?_⟩
  rw [(laplacian_congr_nhds eq).self_of_nhds]
  exact g.2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_product_distance_to_a_nonempty_finite_spatial_set_is_a_continuous_proper_radius
#print axioms TwoAxisHelicoid.Paper.the_logarithm_of_the_product_distance_to_finitely_many_omitted_poles_is_subharmonic
