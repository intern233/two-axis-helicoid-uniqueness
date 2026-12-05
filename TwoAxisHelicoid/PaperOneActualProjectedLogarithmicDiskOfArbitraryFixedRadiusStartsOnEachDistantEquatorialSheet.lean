import TwoAxisHelicoid.PaperCompactFamiliesOfNonvanishingProjectedPathsLiftJointlyFromAnyDistantLowMaterialSeed
import TwoAxisHelicoid.PaperUniformTrueEquatorialProjectionChartsLiftEverySmallComplexDisplacementAtEveryDistantMaterialRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
/-- A connected lift of a constant projected value lies at one material
point throughout the open region of local invertibility. -/
theorem a_continuous_constant_projection_path_stays_at_its_own_starting_point
    {M Z:Type*}[TopologicalSpace M][TopologicalSpace Z][T1Space Z]{U:Set M}{P:M→Z}(loc:IsLocalHomeomorphOn P U)
    (γ:C(unitInterval,M))(inside:∀t,γ t∈U)(same:∀t,P (γ t)=P (γ 0))(t:unitInterval):γ t=γ 0:=by
  have sub:range γ⊆U:=by rintro _ ⟨w,rfl⟩;exact inside w
  have fin:(P '' range γ).Finite:=by
    apply (finite_singleton (P (γ 0))).subset
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩;exact same w
  have discrete: IsDiscrete (range γ):=(loc.mono sub).isDiscrete_of_image fin.isDiscrete
  exact (isPreconnected_range γ.continuous).isDiscrete_iff_subsingleton.mp discrete (mem_range_self t) (mem_range_self 0)
/-- The true projected log disk covers any fixed parameter radius from
every sufficiently distant low material seed. Its entire height stays
at most the minimum projected radius of this disk. -/
theorem every_large_low_actual_seed_carries_a_whole_fixed_radius_logarithmic_projection_disk
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε)
    (D:ℝ)(dp:0<D):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu ∘ X
    ∃B>0,∀p:s.carrier,B≤‖P p‖→|inner ℝ m (X p)|≤(Real.exp (-D)/4)*‖P p‖→
      ∃G:C(closedBall (0:ℂ) D,s.carrier),G ⟨0,mem_closedBall_self dp.le⟩=p ∧
        ∀w:closedBall (0:ℂ) D,P (G w)=exp w.val*P p ∧
          |inner ℝ m (X (G w))|≤Real.exp (-D)*‖P p‖:=by
  intro X P
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let K:=closedBall (0:ℂ) D
  let U:Set s.carrier:={q|inner ℝ m (N q)≠0}
  obtain ⟨uo,loc,reg,disks⟩:=distant_low_physical_seeds_have_uniform_complex_projection_disks_with_arbitrarily_small_height_error s N nc unit orth mu tilt
  let β:C(unitInterval×K,ℂ):=⟨fun z=>exp ((z.1:ℝ) • (z.2:ℂ)),continuous_exp.comp ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))⟩
  have init(w:K):β (0,w)=1:=by simp [β]
  have size(t:unitInterval)(w:K):Real.exp (-D)≤‖β (t,w)‖:=by
    rw [show β (t,w)=exp ((t:ℝ) • (w:ℂ)) from rfl,Complex.norm_exp,Complex.smul_re,smul_eq_mul]
    apply Real.exp_le_exp.mpr
    have lower:=neg_abs_le (w:ℂ).re
    have bd:|(w:ℂ).re|≤D:=(Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.mp w.property)
    have mult:=mul_le_mul_of_nonneg_left (show -D≤(w:ℂ).re by linarith) t.property.1
    linarith only [mult,mul_le_mul_of_nonneg_right t.property.2 dp.le,show (t:ℝ)*(-D)= -((t:ℝ)*D) by ring,one_mul D]
  obtain ⟨B,bp,all⟩:=compact_projected_path_families_lift_jointly_from_each_low_distant_material_point P (fun q=>inner ℝ m (X q)) uo loc reg disks β (Real.exp_pos _) init size
  refine ⟨B,bp,?_⟩
  intro p far low
  obtain ⟨G,start,props⟩:=all p far low
  let o:K:=⟨0,mem_closedBall_self dp.le⟩
  let γ:C(unitInterval,s.carrier):=⟨fun t=>G (t,o),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have fixed(t:unitInterval):P (γ t)=P p:=by simpa only [γ,ContinuousMap.coe_mk,β,o,smul_zero,Complex.exp_zero,one_mul] using (props t o).1
  have at0:=a_continuous_constant_projection_path_stays_at_its_own_starting_point loc γ (fun t=>(props t o).2.2) (fun t=>(fixed t).trans (fixed 0).symm) 1
  refine ⟨⟨fun w=>G (1,w),G.continuous.comp (continuous_const.prodMk continuous_id)⟩,at0.trans (start o),?_⟩
  intro w
  refine ⟨?_,(props 1 w).2.1⟩
  change P (G (1,w))=exp w.val*P p
  calc
    _ = exp (((1:unitInterval):ℝ) • w.val)*P p := (props 1 w).1
    _ = _ := by change exp ((1:ℝ) • w.val)*P p=_;rw [one_smul]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_large_low_actual_seed_carries_a_whole_fixed_radius_logarithmic_projection_disk
