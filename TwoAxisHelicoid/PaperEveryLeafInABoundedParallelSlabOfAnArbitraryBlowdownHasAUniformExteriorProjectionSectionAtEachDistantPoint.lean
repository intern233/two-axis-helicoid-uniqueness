import TwoAxisHelicoid.PaperEveryExteriorEquatorialRegularPointHasASameLeafGaussDiskWithProportionalLowerChordsAndCenterSpeed
import TwoAxisHelicoid.PaperQuadraticLowGraphSections
import TwoAxisHelicoid.PaperNormalPlaneProjectionEstimates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Every distant point of a bounded-height leaf admits a physical horizontal
projection chart on a disk of radius proportional to its projected radius.
All sections lie in the starting leaf, including leaves in a singular gap. -/
theorem every_bounded_height_leaf_of_an_arbitrary_original_blowdown_has_large_centered_horizontal_projection_sections_at_all_of_its_exterior_points
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃(n:E3)(P:E3→L[ℝ]ℂ)(ρ:ℝ),IsFlatBlowdownPlane A n 0 ∧ (∀u,‖P u‖≤‖u‖) ∧
      (∀u,‖u‖≤‖P u‖+|inner ℝ u n|) ∧ 0<ρ ∧ ∀H>0,∃R>0,∀y∈L \ S,R<‖P y‖ →
        (∀z∈A.leaf y,|inner ℝ z n|≤H) →
        ∃f:ball (P y) (ρ*‖y‖)→E3,Continuous f ∧
          (∀w:ball (P y) (ρ*‖y‖),(w:ℂ)=P y → f w=y) ∧
          ∀w:ball (P y) (ρ*‖y‖),f w∈A.leaf y ∧ P (f w)=w := by
  obtain ⟨n,_,_,B,η,flat,_,bp,ep,ctl⟩:=every_unmarked_blowdown_has_an_exterior_equatorial_cone_on_which_all_original_material_satisfies_a_scale_invariant_curvature_bound s finer sh A blow regular hits outside
  obtain ⟨d,a₁,dp,domain,ap,disks⟩:=proportional_curvature_windows_give_same_leaf_gauss_disks_with_both_uniform_lower_chords_and_center_speed s finer A blow hits outside η 48 ep
  obtain ⟨P,pnorm,split,_⟩:=complex_projection_normal_plane_estimates n flat.1
  let r:=d/4
  have rp:0<r:=by dsimp [r];positivity
  refine ⟨n,P,(a₁/2)*r,flat,pnorm,split,by positivity,?_⟩
  intro H hp
  let R:=max B (max (H/η) (128*(2*H+1)/(a₁*d)))
  have rp':0<R:=bp.trans_le (le_max_left _ _)
  refine ⟨R,rp',?_⟩
  intro y yr far band
  have yg:R<‖y‖:=far.trans_le (pnorm _)
  have yp:0<‖y‖:=rp'.trans yg
  have bdy:=band y (A.mem_leaf_self y)
  have high:B<‖y‖:=(le_max_left _ _).trans_lt yg
  have cone:|inner ℝ y n|<η*‖y‖:=by
    have step:H/η<‖y‖:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt yg
    exact bdy.trans_lt (by simpa only [mul_comm η] using (div_lt_iff₀ ep).mp step)
  obtain ⟨Q,contained,chord,_⟩:=disks y yr (norm_pos_iff.mp yp) (ctl _ high cone).2
  let c:=a₁*‖y‖
  let k:=c/2
  have kp:0<k:=half_pos (mul_pos ap yp)
  have radius:(a₁/2*r)*‖y‖=k*r:=by dsimp [k,c];ring
  rw [radius]
  let Y:=coordinateToEuclidean ∘ Q.position
  let F:=P ∘ Y
  let T:=innerSL ℝ n
  have act(z:E3):T z=inner ℝ z n:=by change inner ℝ n z=inner ℝ z n;exact real_inner_comm z n
  let h:=fun z:ℂ=>T (Y z)+(H+1)
  have center:Y 0=y:=Q.center
  have f0:F 0=P y:=congrArg P center
  have sub:closedBall (0:ℂ) r⊆closedBall 0 d:=closedBall_subset_closedBall (by dsimp [r];linarith)
  have inside:closedBall (0:ℂ) r⊆ball 0 (1/4096):=sub.trans (closedBall_subset_ball domain)
  have cf(z:ℂ)(hz:z∈closedBall 0 r):ContDiffAt ℝ 1 F z:=
    P.contDiff.contDiffAt.comp z (coordinateToEuclidean.contDiff.contDiffAt.comp z (Q.analytic z (inside hz)).contDiffAt)
  have hh:h 0=inner ℝ y n+(H+1):=by change T (Y 0)+(H+1)=_;rw [center,act]
  have harm:HarmonicOnNhd h (ball 0 d):=fun z hz=>
    (((Q.harmonic z (ball_subset_ball domain.le hz)).comp_CLM coordinateToEuclidean).comp_CLM T).add (harmonicAt_const _)
  obtain ⟨_,hslope⟩:=positive_harmonic_disk_quarter_height_chords dp harm (fun z hz=>by
    have lo: -H≤ inner ℝ (Y z) n:=(abs_le.mp (band _ (contained z (ball_subset_closedBall hz)))).1
    change 0<T (Y z)+(H+1);rw [act];linarith only [lo])
  have tiny:64*h 0/d≤k:=by
    rw [hh]
    have high':128*(2*H+1)/(a₁*d)<‖y‖:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt yg
    have big:128*(2*H+1)<‖y‖*(a₁*d):=(div_lt_iff₀ (mul_pos ap dp)).mp high'
    apply (div_le_iff₀ dp).mpr
    dsimp [k,c]
    nlinarith only [big,(abs_le.mp bdy).2]
  have lower(u:ℂ)(hu:u∈closedBall 0 r)(v:ℂ)(hv:v∈closedBall 0 r):k*dist u v≤dist (F u) (F v):=by
    have ch:c*dist u v≤dist (Y u) (Y v):=chord u (sub hu) v (sub hv)
    have eq:h u-h v=T (Y u-Y v):=by dsimp only [h];rw [map_sub];ring
    have parts:dist (Y u) (Y v)≤dist (F u) (F v)+|h u-h v|:=by
      rw [eq,act];simpa only [dist_eq_norm,map_sub,F,comp_apply] using split (Y u-Y v)
    have dh:|h u-h v|≤k*dist u v:=(hslope v hv u hu).trans (mul_le_mul_of_nonneg_right tiny dist_nonneg)
    dsimp [k] at dh ⊢
    nlinarith only [ch,parts,dh]
  obtain ⟨J,cj,jprop,_⟩:=planar_chart_inverse_from_lower_chords rp kp
    (fun z hz=>(cf z hz).continuousAt.continuousWithinAt) (fun z hz=>cf z (ball_subset_closedBall hz)) lower
  rw [←f0]
  have cy:ContinuousOn Y (ball 0 r):=coordinateToEuclidean.continuous.comp_continuousOn
    (Q.analytic.continuousOn.mono (ball_subset_closedBall.trans inside))
  refine ⟨Y ∘ J,cy.comp_continuous cj (fun b=>(jprop b).1),?_,?_⟩
  · intro b at0
    have eq:F (J b)=F 0:=(jprop b).2.trans at0
    have dl:=lower (J b) (ball_subset_closedBall (jprop b).1) 0 (mem_closedBall_self rp.le)
    rw [eq,dist_self] at dl
    have same:J b=0:=dist_le_zero.mp (nonpos_of_mul_nonpos_right dl kp)
    change Y (J b)=y
    rwa [same]
  · intro b
    exact ⟨contained _ (sub (ball_subset_closedBall (jprop b).1)),(jprop b).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_bounded_height_leaf_of_an_arbitrary_original_blowdown_has_large_centered_horizontal_projection_sections_at_all_of_its_exterior_points
