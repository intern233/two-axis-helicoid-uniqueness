import TwoAxisHelicoid.PaperEveryIdealAngleHasTheFullExactSignedOriginalLatitudeRange
import TwoAxisHelicoid.PaperTwoDistinctTransitionsOfASignedClosedCircleCover
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- At two distinct ideal angles of the original material collar both
opposite poles occur. At each such angle one can impose every latitude
strictly between minus one and one as an exact physical equality all
the way to infinity, including zero. -/
theorem no_fill_two_distinct_ideal_angles_each_force_both_poles_and_every_exact_latitude
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(w₁ w₂:RoundEndIdealCircle r),(m=e1 ∨ m=e3) ∧ Continuous g ∧ w₁≠w₂ ∧
      ∀w:RoundEndIdealCircle r,w=w₁ ∨ w=w₂ → g w=0 ∧
        OriginalMarkedCurvatureConcentration s (d ∘ j) m w ∧ OriginalMarkedCurvatureConcentration s (d ∘ j) (-m) w ∧
        (∃b:E3,(m,b)∈idealJointSpatialGaussCluster d w N) ∧ (∃b:E3,(-m,b)∈idealJointSpatialGaussCluster d w N) ∧
        ∀t∈Ioo (-1:ℝ) 1,HasExactOriginalSpatialLatitudeAtIdealAngle s j d w N m t:=by
  obtain ⟨m,g,u,v,axis,ct,gu,gv,_,marked⟩:=no_fill_all_marked_poles_and_every_regular_equator_use_one_true_frame
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  let A:Set (RoundEndIdealCircle r):={w|0≤g w ∧ OriginalMarkedCurvatureConcentration s (d ∘ j) m w}
  let B:Set (RoundEndIdealCircle r):={w|g w≤0 ∧ OriginalMarkedCurvatureConcentration s (d ∘ j) (-m) w}
  have ac:IsClosed A:=(isClosed_le continuous_const ct).inter
    ((original_marked_curvature_concentration_closed_in_the_ideal_label s (d ∘ j) m).preimage continuous_subtype_val)
  have bc:IsClosed B:=(isClosed_le ct continuous_const).inter
    ((original_marked_curvature_concentration_closed_in_the_ideal_label s (d ∘ j) (-m)).preimage continuous_subtype_val)
  have iu:u∉B:=fun h=>gu.not_ge h.1
  have iv:v∉A:=fun h=>gv.not_ge h.1
  obtain ⟨w₁,w₂,ne,pa,ma,pb,mb⟩:=two_distinct_round_ideal_points_belong_to_both_sides_of_a_closed_cover rp u v ac bc
    marked ((marked u).resolve_right iu) iu iv ((marked v).resolve_left iv)
  have unit:‖m‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,inner_eq_dot]
    rcases axis with e|e <;> rw [e] <;> norm_num [e1,e3,dotProduct,Fin.sum_univ_three]
  have mm:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  let h:=fun y:E3×E3=>inner ℝ y.1 m
  have ch:Continuous h:=continuous_fst.inner continuous_const
  refine ⟨m,g,w₁,w₂,axis,ct,ne,?_⟩
  intro w endPt
  have active:w∈A∩B:=endPt.elim (fun eq=>eq ▸ ⟨pa,ma⟩) (fun eq=>eq ▸ ⟨pb,mb⟩)
  obtain ⟨b,plus⟩:=marked_curvature_concentration_at_an_actual_unit_pole_gives_joint_ideal_member s normal j jp d rr target core rad w cofinal unit active.1.2
  obtain ⟨c,minus⟩:=marked_curvature_concentration_at_an_actual_unit_pole_gives_joint_ideal_member s normal j jp d rr target core rad w cofinal ((norm_neg m).trans unit) active.2.2
  refine ⟨le_antisymm active.2.1 active.1.1,active.1.2,active.2.2,⟨b,plus⟩,⟨c,minus⟩,?_⟩
  intro t ht
  exact exact_physical_intermediate_level_with_one_genuine_joint_limit s normal j jp d rp rr target w cofinal minus plus h ch
    (by change inner ℝ (-m) m<t;rw [inner_neg_left,mm];exact ht.1)
    (by change t< inner ℝ m m;rw [mm];exact ht.2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_two_distinct_ideal_angles_each_force_both_poles_and_every_exact_latitude
