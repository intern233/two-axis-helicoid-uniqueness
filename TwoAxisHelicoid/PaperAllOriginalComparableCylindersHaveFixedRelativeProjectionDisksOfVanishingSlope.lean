import TwoAxisHelicoid.PaperOriginalSmallTiltDisksDoNotRequireAnOrientedNormalChoice
import TwoAxisHelicoid.PaperComparableEquatorialCylindersHaveAUniformPhysicalBallAwayFromTheAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
/-- Every sheet in the annular cylinder has a multiscale uniform projection
disk. Its height difference on each lifted segment is at most any prescribed
slope times the genuine planar displacement. -/
theorem all_large_equatorial_cylinders_have_uniform_original_projection_disks_of_arbitrarily_small_slope
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ε>0,∃B>0,∀r≥B,∀p:s.carrier,r/2≤‖fixedNormalProjection m (X p)‖→‖fixedNormalProjection m (X p)‖≤2*r→
      |inner ℝ (X p) m|≤r→
      ∃F:E3→s.carrier,F 0=p ∧ ContinuousOn F (ball 0 (r/32)) ∧
        ∀u∈ball (0:E3) (r/32),inner ℝ u m=0 →
          fixedNormalProjection m (X (F u)-X p)=u ∧ |inner ℝ m (X (F u)-X p)|≤ε*‖u‖:=by
  intro X ε ep
  let η:=min (ε/4) (1/4:ℝ)
  have pos:0<η:=lt_min (by positivity) (by norm_num)
  obtain ⟨R,rp,flat⟩:=tilt (1/16:ℝ) (by norm_num) η pos
  refine ⟨4*R,by positivity,?_⟩
  intro r rb p lo hi height
  have pr:0<r:=(by positivity : 0<4*R).trans_le rb
  have cone(q:s.carrier)(d:dist (X q) (X p)<4*(r/32)):‖N q-m‖<η ∨ ‖N q+m‖<η:=by
    obtain ⟨big,away⟩:=comparable_equatorial_cylinders_allow_uniform_balls_off_the_axis mu pr lo hi height (y:=X q) (by linarith only [d])
    exact flat q (show R≤‖X q‖ by linarith only [big,rb]) away.le
  obtain ⟨F,center,cont,disk⟩:=each_original_material_sheet_in_a_ball_of_small_tilt_has_an_unoriented_projection_disk
    s N nc unit orth p mu (show 0<r/32 by positivity) (min_le_right _ _) cone
  refine ⟨F,center,cont,?_⟩
  intro u near tang
  obtain ⟨eq,b⟩:=disk u near tang
  exact ⟨eq,b.trans (mul_le_mul_of_nonneg_right (by linarith only [min_le_left (ε/4) (1/4:ℝ)] : 4*η≤ε) (norm_nonneg _))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_large_equatorial_cylinders_have_uniform_original_projection_disks_of_arbitrarily_small_slope
