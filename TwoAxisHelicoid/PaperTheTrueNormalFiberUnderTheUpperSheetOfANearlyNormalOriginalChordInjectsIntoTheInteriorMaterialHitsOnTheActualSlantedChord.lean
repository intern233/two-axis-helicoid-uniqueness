import TwoAxisHelicoid.PaperTheEntireFiberRankOfATransverseOriginalMaterialStripInjectsIntoAllInteriorHitsOnAnyContinuousSlantedCrossingBetweenItsTwoActualBoundaryTracks
import TwoAxisHelicoid.PaperARegularTrueNormalLiftOfAStraightProjectedIntervalChangesMaterialHeightByAtMostFourTimesTheOriginalProjectedLengthOnAnySubsegment
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval Manifold ContDiff
theorem between_two_transverse_original_sheets_a_nearly_normal_physical_chord_bounds_the_complete_true_normal_fiber_rank_below_its_upper_sheet
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {n:E3}(unit:‖n‖=1){x y:E3}(same:inner ℝ x n=inner ℝ y n)(u v:C(unitInterval,ℝ)):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let A:=fun t:unitInterval=>x+t.val • (y-x)
    (∀t,A t+u t • n∈range X) → (∀t,A t+v t • n∈range X) →
    (∀t b,b∈uIcc (u t) (v t) → ∀p,X p=A t+b • n → 1/2≤ |inner ℝ n (N (coordinateToEuclidean (s.position p)))|) →
    8*dist x y<v 1-u 0 →
    (∀t,u t<v t) ∧ Nonempty ({b:ℝ|u 0<b ∧ b<v 0 ∧ x+b • n∈range X} ↪
      {t:unitInterval|0<t ∧ t<1 ∧ x+u 0 • n+t.val • ((y+v 1 • n)-(x+u 0 • n))∈range X}):=by
  intro X A hu hv bounds separation
  let X₀:=fun z:ℂ=>x+z.re • (y-x)
  let γ:C(unitInterval,ℂ):=⟨fun t=>(t.val:ℂ),Complex.continuous_ofReal.comp continuous_subtype_val⟩
  let c:C(unitInterval,ℝ):=⟨fun t=>u 0+t.val*(v 1-u 0),continuous_const.add (continuous_subtype_val.mul continuous_const)⟩
  have c0:c 0=u 0:=by change u 0+0*_=u 0;ring
  have c1:c 1=v 1:=by change u 0+1*_=v 1;ring
  have us:=every_original_transverse_material_height_track_above_a_straight_interval_in_a_true_normal_plane_changes_height_by_at_most_four_times_the_projected_length s normal ap unit same u hu (fun t p eq=>bounds t _ left_mem_uIcc p eq)
  have vs:=every_original_transverse_material_height_track_above_a_straight_interval_in_a_true_normal_plane_changes_height_by_at_most_four_times_the_projected_length s normal ap unit same v hv (fun t p eq=>bounds t _ right_mem_uIcc p eq)
  have sub(t k:unitInterval):dist t k≤1:=by
    change |t.val-k.val|≤1
    exact abs_le.mpr ⟨by linarith only [t.property.1,k.property.2],by linarith only [t.property.2,k.property.1]⟩
  have w(t k:unitInterval):4*dist x y*dist t k≤4*dist x y:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub t k) (show 0≤4*dist x y by positivity)
  have ord(t:unitInterval):u t<v t:=by
    have ulo:=(abs_le.mp ((us t 0).trans (w t 0))).2
    have vhi:=(abs_le.mp ((vs 1 t).trans (w 1 t))).2
    linarith only [ulo,vhi,separation]
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  obtain ⟨nc,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have smooth:ContDiff ℝ ∞ X₀:=contDiff_const.add (Complex.reCLM.contDiff.smul contDiff_const)
  obtain ⟨j⟩:=the_full_open_fiber_between_two_transverse_original_material_tracks_injects_into_the_actual_interior_intersections_of_any_continuous_crossing_from_its_lower_to_its_upper_edge (Ω:=univ) isOpen_univ X₀ (fun _=>n) X _ emb smooth.contDiffOn contDiffOn_const nc
    (scaled_original_surface_smooth_normal_chart s orth ap) γ (fun _=>mem_univ _) u v c ord c0 c1 hu hv (by
      intro t b band p eq
      have hb:=bounds t b ((uIcc_of_le (ord t).le) ▸ band) p eq.symm
      exact abs_pos.mp ((by norm_num : 0<(1/2:ℝ)).trans_le hb))
  have base:X₀ (γ 0)=x:=by change x+(0:ℝ) • (y-x)=x;simp
  have chord(t:unitInterval):X₀ (γ t)+c t • n=x+u 0 • n+t.val • ((y+v 1 • n)-(x+u 0 • n)):=by
    change x+t.val • (y-x)+(u 0+t.val*(v 1-u 0)) • n=_
    module
  let trueF:={b:ℝ|u 0<b ∧ b<v 0 ∧ x+b • n∈range X}
  let startF:={b:ℝ|u 0<b ∧ b<v 0 ∧ X₀ (γ 0)+b • n∈range X}
  let old:={t:unitInterval|0<t ∧ t<1 ∧ X₀ (γ t)+c t • n∈range X}
  let cut:={t:unitInterval|0<t ∧ t<1 ∧ x+u 0 • n+t.val • ((y+v 1 • n)-(x+u 0 • n))∈range X}
  let access:trueF↪startF:=⟨fun b=>⟨b.val,b.property.1,b.property.2.1,by rw [base];exact b.property.2.2⟩,fun _ _ eq=>Subtype.ext (congrArg (fun z:startF=>z.val) eq)⟩
  let convert:old↪cut:=⟨fun t=>⟨t.val,t.property.1,t.property.2.1,by rw [←chord];exact t.property.2.2⟩,fun _ _ eq=>Subtype.ext (congrArg (fun z:cut=>z.val) eq)⟩
  exact ⟨ord,⟨(access.trans j).trans convert⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.between_two_transverse_original_sheets_a_nearly_normal_physical_chord_bounds_the_complete_true_normal_fiber_rank_below_its_upper_sheet
