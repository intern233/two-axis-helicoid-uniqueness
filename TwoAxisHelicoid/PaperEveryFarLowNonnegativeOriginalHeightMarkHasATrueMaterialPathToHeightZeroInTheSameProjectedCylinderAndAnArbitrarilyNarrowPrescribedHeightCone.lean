import TwoAxisHelicoid.PaperFiniteSequencesOfGenuineSignedMaterialTurnsConfinedToOneActualPhysicalCylinderCarryAnyLowFiberSeedMonotonicallyToATurnThatBracketsAnyOtherPrescribedLowerSeed
import TwoAxisHelicoid.PaperOppositeOrientationsOfTheActualFixedSpiralPlaneGiveTheSamePhysicalCylindersAndOneCommonCompactCoreControlsEntireRemoteOriginalComponentsOnBothSidesOfAnyHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- Complete material turns and their final bracket are concatenated in
the actual surface. The resulting path never leaves the one specified
projection cylinder or the prescribed vertical cone. -/
theorem each_far_nonnegative_original_mark_in_a_sufficiently_thin_equatorial_cone_joins_height_zero_on_its_own_fixed_projection_cylinder_inside_any_prescribed_larger_cone
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    {ε:ℝ}(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let r:=fun p:s.carrier=>‖P (X p)‖
    let h:=fun p:s.carrier=>inner ℝ (X p) m
    ∃R>0,∃η>0,∀p:s.carrier,R≤r p→0≤h p→h p≤η*r p→
      ∃q:s.carrier,h q=0 ∧ JoinedIn {v:s.carrier|r v=r p ∧ |h v|<ε*r p} p q:=by
  intro X P r h
  obtain ⟨b,bp,δ,dp,run⟩:=on_every_far_true_original_central_cylinder_a_finite_chain_of_genuine_monotone_full_material_turns_from_any_low_seed_reaches_a_true_turn_bracketing_any_lower_fiber_height s normal mu fixed ep
  let η:=min b ε /2
  have ηp:0<η:=half_pos (lt_min bp ep)
  have ηb:η<b:=(half_lt_self (lt_min bp ep)).trans_le (min_le_left _ _)
  have ηe:η<ε:=(half_lt_self (lt_min bp ep)).trans_le (min_le_right _ _)
  refine ⟨2/δ,by positivity,η,ηp,?_⟩
  intro p far pos low
  let a:=(r p)⁻¹
  have rp:0<r p:=(by positivity:0<2/δ).trans_le far
  have ap:0<a:=inv_pos.mpr rp
  have ab:a∈Ioo (0:ℝ) δ:=⟨ap,by change (r p)⁻¹<δ;rw [inv_lt_iff_one_lt_mul₀ rp];linarith only [(div_le_iff₀ dp).mp far,show δ*r p=r p*δ from mul_comm ..]⟩
  have factor(v:s.carrier):‖P (a • X v)‖=a*r v:=by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ap]
  have one:a*r p=1:=inv_mul_cancel₀ rp.ne'
  have sz:‖P (a • X p)‖=1:=(factor p).trans one
  have notzero:P (a • X p)≠0:=norm_ne_zero_iff.mp (sz ▸ one_ne_zero)
  let θ:=planeOrientationDirection (P (a • X p))
  have foot:P (a • X p)=orientationRay θ:=by
    have eq:=planeOrientationDirection_reconstruct notzero
    rwa [sz,one_smul,eq_comm] at eq
  let H:=fun q:s.carrier=>inner ℝ (a • X q) m
  have hs(v:s.carrier):H v=a*h v:=real_inner_smul_left ..
  have posp:0≤H p:=(hs p) ▸ mul_nonneg ap.le pos
  have small:|H p|<b:=by
    rw [abs_of_nonneg posp,hs]
    have t:=mul_le_mul_of_nonneg_left low ap.le
    have red:a*(η*r p)=η:=by rw [mul_left_comm,one,mul_one]
    exact (t.trans_eq red).trans_lt ηb
  let D:={v:s.carrier|r v=r p ∧ |h v|<ε*r p}
  have orig:p∈D:=⟨rfl,(abs_of_nonneg pos ▸ low).trans_lt (mul_lt_mul_of_pos_right ηe rp)⟩
  have path(u v:s.carrier)(turn:IsOriginalCentralMaterialUnitTurn s mu a ε θ u v):JoinedIn D u v:=by
    obtain ⟨sign,_,γ,source,target,data⟩:=turn
    refine ⟨⟨γ,source,target⟩,?_⟩
    intro t
    obtain ⟨ray,cap⟩:=data t
    have unit:‖P (a • X (γ t))‖=1:=(congrArg norm ray).trans (orientationRay_norm _)
    have radi:r (γ t)=r p:=mul_left_cancel₀ ap.ne' ((factor _).symm.trans (unit.trans one.symm))
    change |H (γ t)|<ε at cap
    rw [hs,abs_mul,abs_of_pos ap] at cap
    have paid:a*(ε*r p)=ε:=by rw [mul_left_comm,one,mul_one]
    exact ⟨radi,(mul_lt_mul_iff_right₀ ap).mp (cap.trans_eq paid.symm)⟩
  obtain ⟨_,_,go⟩:=run a ab
  obtain ⟨x,y,_,_,walk,_,last,_,below⟩:=go θ p 0 (by rwa [abs_zero]) small foot posp
  have travel {E:s.carrier→s.carrier→Prop}(each:∀z w,E z w→JoinedIn D z w){w:s.carrier}(chain:Relation.ReflTransGen E p w):JoinedIn D p w:=by
    induction chain with
    | refl => exact JoinedIn.refl orig
    | tail _ edge ih => exact ih.trans (each _ _ edge)
  have chain:JoinedIn D p x:=travel (fun z w edge=>path z w edge.2.2.2.2.2) walk
  have endPath:JoinedIn D p y:=chain.trans (path _ _ last)
  have hc:Continuous h:=(surfaceCartesianEquiv.symm.continuous.comp s.closedEmbedding.continuous).inner continuous_const
  have below':h y≤0:=by
    change H y≤0 at below
    rw [hs] at below
    exact nonpos_of_mul_nonpos_right below ap
  exact (isPathConnected_pathComponentIn orig).isConnected.isPreconnected.intermediate_value (show y∈pathComponentIn D p from endPath) (mem_pathComponentIn_self orig) hc.continuousOn (show 0∈Icc (h y) (h p) from ⟨below',pos⟩) |> fun ⟨q,joined,zero⟩=>⟨q,zero,joined⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_far_nonnegative_original_mark_in_a_sufficiently_thin_equatorial_cone_joins_height_zero_on_its_own_fixed_projection_cylinder_inside_any_prescribed_larger_cone
