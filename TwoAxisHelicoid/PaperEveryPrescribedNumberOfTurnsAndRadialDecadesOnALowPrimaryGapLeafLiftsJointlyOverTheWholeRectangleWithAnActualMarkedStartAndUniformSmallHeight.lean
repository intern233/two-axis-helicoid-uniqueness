import TwoAxisHelicoid.PaperEveryEquicontinuousFamilyOfNormalizedExteriorPathsProducesOneContinuousFamilyOfTrueLiftsOnTheSameLowPrimaryLeafWithUniformHeightControlAtAllFarRadii
import TwoAxisHelicoid.PlaneOrientationRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- In coordinates of the horizontal logarithmic covering, one actual
sheet extends through every angle and logarithmic radius in the rectangle. -/
theorem every_large_primary_cylinder_admits_a_whole_prescribed_finite_angular_and_radial_rectangle_on_the_same_leaf_through_each_low_seed_with_uniform_height_control
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|){c:ℝ}(cp:0<c)
    (gap:∀h∈Ioo (0:ℝ) c,¬IsFlatBlowdownPlane D.atlas n h){W V:ℝ}(wp:0≤W)(vp:0≤V):
    ∃B>0,∃A≥(1:ℝ),∃d>0,∀y∈D.L\D.P,B<‖P y‖ → inner ℝ y n∈Ioo (0:ℝ) d →
    ∃F:C(Icc (0:ℝ) W×Icc (0:ℝ) V,E3),F (⟨0,le_rfl,wp⟩,⟨0,le_rfl,vp⟩)=y ∧
      ∀z,F z∈D.atlas.leaf y ∧ P (F z)=(Real.exp z.1.val:ℂ)*orientationRay (z.2.val:OrientationCircle)*P y ∧ inner ℝ (F z) n≤A*inner ℝ y n := by
  let T:=Icc (0:ℝ) W×Icc (0:ℝ) V
  let b:=fun u:unitInterval×T=>(Real.exp (u.1.val*u.2.1.val):ℂ)*orientationRay ((u.1.val*u.2.2.val:ℝ):OrientationCircle)
  have bc:Continuous b:=by
    have t:Continuous (fun u:unitInterval×T=>u.1.val):=continuous_subtype_val.comp continuous_fst
    have x:Continuous (fun u:unitInterval×T=>u.2.1.val):=continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have v:Continuous (fun u:unitInterval×T=>u.2.2.val):=continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (t.mul x))).mul (orientationRay_continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp (t.mul v)))
  let β:C(unitInterval×T,ℂ):=⟨b,bc⟩
  have unit:orientationRay 0=1:=by simp [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply]
  have base(z:T):β (0,z)=1:=by simp [β,b,unit]
  have ext(t:unitInterval)(z:T):1≤‖β (t,z)‖:=by
    change 1≤‖(_ :ℂ)*orientationRay _‖
    rw [norm_mul,orientationRay_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.one_le_exp_iff]
    exact mul_nonneg t.property.1 z.1.property.1
  obtain ⟨B,bp,ρ,rp,all⟩:=every_time_equicontinuous_family_of_normalized_exterior_paths_has_one_jointly_continuous_family_of_actual_lifts_on_the_same_primary_gap_leaf_at_all_far_physical_radii (T:=T) D flat normal P pn split cp gap
  obtain ⟨τ,τp,uniform⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous bc) ρ rp
  obtain ⟨A,a1,d,dp,lift⟩:=all τ τp
  refine ⟨B,bp,A,a1,d,dp,?_⟩
  intro y yr far low
  obtain ⟨G,_,still,along⟩:=lift β base ext (fun z t u near=>uniform (by simpa only [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0≤dist t u)] using near : dist (t,z) (u,z)<τ)) y yr far low
  let F:C(T,E3):=⟨fun z=>G (1,z),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨F,still _ (fun t=>by simp [β,b,unit]) 1,?_⟩
  intro z
  obtain ⟨leaf,proj,upper⟩:=along 1 z
  exact ⟨leaf,by simpa [β,b,F] using proj,upper⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_large_primary_cylinder_admits_a_whole_prescribed_finite_angular_and_radial_rectangle_on_the_same_leaf_through_each_low_seed_with_uniform_height_control
