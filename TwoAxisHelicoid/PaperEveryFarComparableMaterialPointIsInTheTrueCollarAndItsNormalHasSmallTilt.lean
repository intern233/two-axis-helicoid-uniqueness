import TwoAxisHelicoid.PaperComparableEquatorialCylindersHaveAUniformPhysicalBallAwayFromTheAxis
import TwoAxisHelicoid.PaperTheOriginalSurfaceFlattensOutsideEveryAxisConeAndEveryGenuineCompanionIsSublinear
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The true compact core disappears and the geometric normal is uniformly
flat wherever the true projected radius is large and dominates the axial
height. This one threshold is independent of the chosen chart window. -/
theorem large_original_projected_radii_with_comparable_height_are_in_the_true_collar_at_small_tilt
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ)(core:IsCompact d.sourceᶜ)
    (N:E3→E3){m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀w,‖fixedNormalProjection m w‖=‖P w‖)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀q:s.carrier,let x:=coordinateToEuclidean (s.position q)
      R≤‖x‖→κ≤‖‖x‖⁻¹ • x-inner ℝ (‖x‖⁻¹ • x) m • m‖→‖N x-m‖<ε ∨ ‖N x+m‖<ε):
    ∃B:ℝ,0<B ∧ ∀p:M,B≤‖P p‖→|inner ℝ m (p:E3)|≤‖P p‖→
      p∈d.source ∧ (‖N p-m‖≤1/2 ∨ ‖N p+m‖≤1/2):=by
  obtain ⟨R,rp,normal⟩:=tilt (1/16:ℝ) (by norm_num) (1/2:ℝ) (by norm_num)
  obtain ⟨K,bounded⟩:=(core.image (P.continuous.comp continuous_subtype_val)).isBounded.subset_closedBall (0:ℂ)
  refine ⟨max (4*R) (K+1),lt_of_lt_of_le (by positivity : 0<4*R) (le_max_left _ _),?_⟩
  intro p big ht
  let r:=‖P (p:E3)‖
  have rpos:0<r:=(by positivity : 0<4*R).trans_le ((le_max_left _ _).trans big)
  have psrc:p∈d.source:=by
    by_contra no
    have le:=mem_closedBall_zero_iff.mp (bounded (show P (p:E3)∈(P ∘ Subtype.val) '' d.sourceᶜ from ⟨p,no,rfl⟩))
    exact (by linarith only [le,big,le_max_right (4*R) (K+1)] : False)
  refine ⟨psrc,?_⟩
  have repr:coordinateToEuclidean (s.position (j.symm p))=(p:E3):=(jp _).symm.trans (congrArg Subtype.val (j.apply_symm_apply p))
  have lo:r/2≤‖fixedNormalProjection m (p:E3)‖:=by rw [iso];change r/2≤r;linarith only [rpos]
  have hi:‖fixedNormalProjection m (p:E3)‖≤2*r:=by rw [iso];change r≤2*r;linarith only [rpos]
  have ht':|inner ℝ (p:E3) m|≤r:=by rw [real_inner_comm];exact ht
  obtain ⟨large,away⟩:=comparable_equatorial_cylinders_allow_uniform_balls_off_the_axis mu rpos lo hi ht'
    (y:=(p:E3)) (by rw [dist_self];positivity)
  have phys:=normal (j.symm p)
  dsimp only at phys
  rw [repr] at phys
  rcases phys (by linarith only [large,show 4*R≤r from (le_max_left _ _).trans big]) away.le with plus|minus
  exacts [Or.inl plus.le,Or.inr minus.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.large_original_projected_radii_with_comparable_height_are_in_the_true_collar_at_small_tilt
