import TwoAxisHelicoid.PaperAllMaterialSamplesNearTheStartOfARegularCentralPathToANonzeroSingularityBelongToOneActualComponentInsideAnyPrescribedOpenCorridorContainingThatPath
import TwoAxisHelicoid.PaperTheCentralSingularitiesOfAnyFirstMergerWithAClosestUnitContactAreConfinedToTheTwoExteriorRaysOfOneActualDiameterAndAvoidTheWholePerpendicularOpenStrip
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The segment on the negative ray before its first singular endpoint is regular.
The resulting material connections stay in a bounded open half-space corridor. -/
theorem a_genuine_singularity_beyond_the_negative_unit_direction_connects_all_samples_near_that_direction_in_a_bounded_strictly_negative_corridor
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0){w:E3}(wl:inner ℝ w m=0)(wu:‖w‖=1)
    {T:ℝ}(big:1<T)(last:(-T) • w∈D.P):
    let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let O:={z:E3|inner ℝ z w< -(1/2:ℝ) ∧ ‖z‖<T+1}
    ∃h>0,∀ᶠ i in (D.l:Filter ℕ),∀p q:s.carrier,Y i p∈ball (-w) h→Y i q∈ball (-w) h→
      JoinedIn ((Y i) ⁻¹' O) p q := by
  intro Y O
  let k:=fun u:unitInterval=>1+(u:ℝ)*(T-1)
  let β:C(unitInterval,E3):=⟨fun u=>(-k u) • w,((continuous_const.add (continuous_subtype_val.mul continuous_const)).neg).smul continuous_const⟩
  have norm(u:unitInterval):‖β u‖=k u:=by
    change ‖(-k u) • w‖=k u
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by dsimp only [k];linarith only [mul_nonneg u.property.1 (sub_nonneg.mpr big.le)]),wu,mul_one]
  have dot(u:unitInterval):inner ℝ (β u) w= -k u:=by
    change inner ℝ ((-k u) • w) w= -k u
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,wu,one_pow,mul_one]
  have lo(u:unitInterval):1≤k u:=by dsimp only [k];linarith only [mul_nonneg u.property.1 (sub_nonneg.mpr big.le)]
  have hi(u:unitInterval):k u≤T:=by dsimp only [k];nlinarith only [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr big.le)]
  have E:β 1=(-T) • w:=by
    change (-(1+(1:ℝ)*(T-1))) • w=(-T) • w
    congr 1
    ring
  have S:β 0= -w:=by simp [β,k]
  have pl(u:unitInterval):inner ℝ (β u) m=0:=by change inner ℝ ((-k u) • w) m=0;rw [real_inner_smul_left,wl,mul_zero]
  have op:IsOpen O:=by
    change IsOpen ({z:E3|inner ℝ z w< -(1/2:ℝ)} ∩ {z:E3|‖z‖<T+1})
    apply IsOpen.inter
    · exact isOpen_lt (continuous_id.inner continuous_const) continuous_const
    · exact isOpen_lt continuous_norm continuous_const
  have stay(u:unitInterval):β u∈O:=⟨by rw [dot];linarith only [lo u],by rw [norm];linarith only [hi u]⟩
  have reg(u:unitInterval)(ne:u≠1):β u∉D.P:=by
    intro su
    have less:(u:ℝ)<1:=lt_of_le_of_ne u.property.2 (fun eq=>ne (Subtype.ext eq))
    have d:k u<k 1:=by dsimp only [k];change 1+(u:ℝ)*(T-1)<1+1*(T-1);nlinarith only [mul_pos (sub_pos.mpr less) (sub_pos.mpr big)]
    have neq:β u≠β 1:=fun q=>d.ne ((norm u).symm.trans ((congrArg (fun x:E3=>‖x‖) q).trans (norm 1)))
    obtain ⟨A,B,ap,bp,ab,eq⟩:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat su (E ▸ last) (pl u) (pl 1) neq
    have h:=congrArg (fun x:E3=>inner ℝ x w) eq
    change inner ℝ (A • β u+B • β 1) w=inner ℝ 0 w at h
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,dot,dot,inner_zero_left] at h
    nlinarith only [h,ab,mul_nonneg ap (sub_nonneg.mpr (lo u)),mul_nonneg bp (sub_nonneg.mpr (lo 1))]
  have nz:β 1≠0:=norm_ne_zero_iff.mp (by rw [norm];linarith only [lo 1])
  simpa only [S] using every_regular_central_path_ending_at_a_nonzero_genuine_singularity_joins_all_material_samples_near_its_initial_point_within_the_same_prescribed_open_observation_region D flat op β stay pl reg (E ▸ last) nz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_singularity_beyond_the_negative_unit_direction_connects_all_samples_near_that_direction_in_a_bounded_strictly_negative_corridor
