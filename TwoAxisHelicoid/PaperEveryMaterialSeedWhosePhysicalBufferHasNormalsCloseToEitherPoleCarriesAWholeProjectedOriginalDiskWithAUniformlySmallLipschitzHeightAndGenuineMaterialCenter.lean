import TwoAxisHelicoid.PaperEveryMaterialSeedWhosePhysicalBufferHasNormalsTransverseToAnArbitraryFixedPlaneHasAnActualSectionAcrossTheEntireComparableProjectedDisk
import TwoAxisHelicoid.PaperNormalsCloseToEitherPoleGiveAnArbitrarilySmallTrueHeightChordSlopeAgainstTheActualPlaneProjectionAtEveryMaterialCenterAndAlongEveryLiftedRay

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A buffer measured on the actual embedding gives a genuine section and
a pairwise Lipschitz bound on its full projected disk. Either sign of the
normal may occur in the hypotheses. -/
theorem a_physical_buffer_with_small_true_gauss_line_tilt_yields_a_projected_original_disk_through_its_material_seed_whose_entire_height_is_lipschitz_with_four_times_that_tilt
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(p:s.carrier){r ε:ℝ}(rp:0<r)(ep:0<ε)(es:ε≤1/4) :
    let Y:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let P:=concentrationPlaneProjection unit
    let h:=fun v:E3=>inner ℝ v m
    (∀q:s.carrier,dist (Y q) (Y p)<5*r →
      ‖N (coordinateToEuclidean (s.position q))-m‖≤ε ∨ ‖N (coordinateToEuclidean (s.position q))+m‖≤ε) →
    ∃F:ℂ→s.carrier,ContinuousOn F (ball (P (Y p)) r) ∧ F (P (Y p))=p ∧
      (∀z∈ball (P (Y p)) r,dist (Y (F z)) (Y p)<5*r ∧ P (Y (F z))=z) ∧
      ∀z∈ball (P (Y p)) r,∀w∈ball (P (Y p)) r,|h (Y (F z))-h (Y (F w))|≤4*ε*dist z w := by
  intro Y P h align
  have self:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  have transv(q:s.carrier)(near:Y q∈ball (Y p) (5*r)) :
      1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position q)))| := by
    let n:=N (coordinateToEuclidean (s.position q))
    rcases align q near with plus|minus
    · have cs:=abs_real_inner_le_norm m (n-m)
      rw [inner_sub_right,self,unit,one_mul] at cs
      exact (show (1:ℝ)/2≤ inner ℝ m n by linarith only [(abs_le.mp cs).1,plus,es]).trans (le_abs_self _)
    · have cs:=abs_real_inner_le_norm m (n+m)
      rw [inner_add_right,self,unit,one_mul] at cs
      exact (show (1:ℝ)/2≤ -inner ℝ m n by linarith only [(abs_le.mp cs).2,minus,es]).trans (neg_le_abs _)
  obtain ⟨F,fc,seed,graph⟩:=every_material_seed_in_an_open_physical_region_of_uniformly_transverse_normals_has_a_true_projected_section_across_its_whole_buffer_disk s normal ap unit (Ω:=ball (Y p) (5*r)) isOpen_ball (p:=p) rp (closedBall_subset_ball (by linarith)) transv
  refine ⟨F,fc,seed,graph,?_⟩
  intro z zb w wb
  let line(t:unitInterval):=AffineMap.lineMap z w (t:ℝ)
  have inside(t:unitInterval):line t∈ball (P (Y p)) r := (convex_ball _ _).lineMap_mem zb wb t.property
  have lc:Continuous line:=by dsimp [line];fun_prop
  let γ:C(unitInterval,s.carrier):=⟨F ∘ line,fc.comp_continuous lc inside⟩
  have along(t:unitInterval):P (Y (γ t))=line t := (graph _ (inside t)).2
  have tilt(t:unitInterval):‖N (coordinateToEuclidean (s.position (γ t)))-m‖≤ε ∨ ‖N (coordinateToEuclidean (s.position (γ t)))+m‖≤ε := align _ (graph _ (inside t)).1
  have speed(t v:unitInterval):dist (P (Y (γ t))) (P (Y (γ v)))≤dist z w*dist t v := by
    rw [along,along]
    dsimp only [line]
    rw [dist_lineMap_lineMap]
    exact le_of_eq (mul_comm _ _)
  have law:=any_actual_continuous_track_with_nearly_polar_normals_and_lipschitz_true_projection_has_proportionally_small_true_height_oscillation s normal ap unit ep es γ (dist z w) tilt speed 0 1
  change |h (Y (F (line 0)))-h (Y (F (line 1)))|≤4*ε*dist z w*dist (0:unitInterval) 1 at law
  have l0:line 0=z:=AffineMap.lineMap_apply_zero _ _
  have l1:line 1=w:=AffineMap.lineMap_apply_one _ _
  simpa only [l0,l1,show dist (0:unitInterval) 1=1 by change |(0:ℝ)-1|=1;norm_num,mul_one] using law

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_physical_buffer_with_small_true_gauss_line_tilt_yields_a_projected_original_disk_through_its_material_seed_whose_entire_height_is_lipschitz_with_four_times_that_tilt
