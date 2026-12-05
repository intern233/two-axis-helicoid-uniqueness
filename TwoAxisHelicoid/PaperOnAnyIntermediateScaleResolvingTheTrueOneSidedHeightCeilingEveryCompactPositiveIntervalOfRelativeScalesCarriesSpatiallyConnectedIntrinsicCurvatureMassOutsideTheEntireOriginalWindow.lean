import TwoAxisHelicoid.PaperAtEveryNonzeroFirstMergerFlatLevelEachIntermediatePositiveCurvatureMarkAndItsWholePositiveMassIntrinsicBallBelongToTheSameControlledSpatialBallComponentAsTheGivenOriginalCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

def HasConfinedEscapingPositiveCurvatureBalls (s:PaperSurface)(a:ℕ→ℝ)(l:Filter ℕ)(n:E3)
    (p:ℕ→s.carrier)(S r:ℕ→ℝ)(C e ε:ℝ):Prop:=
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
  let g:=s.physicalInducedMetric
  let μ:=s.physicalRiemannianArea
  ∀d>0,∀R≥d,∀ᶠ i in l,∀θ∈Icc d R,
    let t:=θ*r i
    ∃q:s.carrier,let B:={z:s.carrier|riemannianEDistOf g q z≤ENNReal.ofReal (t/(8*a i))}
      ε≤t*κ i q ∧ (∀z∈B,(∃β:Path (p i) z,∀u:unitInterval,dist (X i (β u)) (X i (p i))<C*t) ∧
        t/4 < inner ℝ n (X i z-X i (p i)) ∧ inner ℝ n (X i z-X i (p i))<3*t ∧
        (S i)⁻¹ < inner ℝ (X i z) n ∧ ¬HasShortPhysicalPath (X i) (p i) z (S i) ∧ ENNReal.ofReal (S i/a i)≤riemannianEDistOf g (p i) z) ∧
      e≤∫ z in B,-2*surfaceGaussianCurvature g z ∂μ

theorem at_every_intermediate_magnification_resolving_the_height_ceiling_of_a_first_merger_core_there_are_uniformly_curved_marks_and_spatially_confined_positive_mass_balls_outside_its_entire_true_intrinsic_window_on_every_compact_positive_interval_of_radii :
    ∃C>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3},w≠0→inner ℝ w n=0→IsFlatBlowdownPlane D.atlas n 0→
    ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∃e>0,∃ε>0,∀(p:ℕ→s.carrier)(S r:ℕ→ℝ),(∀i,0<r i)→Tendsto r (D.l:Filter ℕ) (𝓝 0) →
      Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) →
      Tendsto (fun i=>r i*κ i (p i)) (D.l:Filter ℕ) atTop →
      Tendsto (fun i=>dist (X i (p i)) w/r i) (D.l:Filter ℕ) (𝓝 0) →
      Tendsto (fun i=>(S i)⁻¹/r i) (D.l:Filter ℕ) (𝓝 0) →
      (∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,(HasShortPhysicalPath (X i) (p i) q (S i) ∨
        riemannianEDistOf s.physicalInducedMetric (p i) q<ENNReal.ofReal (S i/a i)) → inner ℝ (X i q) n<(S i)⁻¹) →
      HasConfinedEscapingPositiveCurvatureBalls s a D.l n p S r C e ε:=by
  obtain ⟨C,cp,all⟩:=at_each_intermediate_scale_above_a_remote_first_merger_core_the_curved_material_mark_and_its_entire_positive_mass_intrinsic_ball_are_joined_to_that_same_core_inside_one_controlled_spatial_ball
  refine ⟨C,cp,?_⟩
  intro s core a D w n nz wh flat ν normal X κ
  obtain ⟨M,mp,ρ,ρp,e,ep,ε,εp,rows⟩:=all D nz wh flat normal
  refine ⟨e,ep,ε,εp,?_⟩
  intro p S r rp rz ow grow near ceiling barrier d dp R rd
  have high:=grow.eventually_gt_atTop (M/d)
  have small:=rz.eventually_lt_const (div_pos ρp (dp.trans_le rd))
  have room:0<d/16:=by positivity
  filter_upwards [rows,ow.eventually (ball_mem_nhds w ρp),high,small,near.eventually_lt_const room,ceiling.eventually_lt_const room,barrier] with i row loc big little prox cap low
  intro θ inside
  let t:=θ*r i
  have tp:0<t:=mul_pos (dp.trans_le inside.1) (rp i)
  have tr:t<ρ:=by
    have a: r i*R<ρ:=(lt_div_iff₀ (dp.trans_le rd)).mp little
    exact (mul_le_mul_of_nonneg_right inside.2 (rp i).le).trans_lt (by simpa only [mul_comm] using a)
  have tg:M<t*κ i (p i):=by
    have b:M<r i*κ i (p i)*d:=(div_lt_iff₀ dp).mp big
    have pos:=surfaceCurvatureScale_nonnegative (fun q=>a i • s.position q) (p i)
    exact b.trans_le (by dsimp only [t];calc
      r i*κ i (p i)*d = d*(r i*κ i (p i)) :=mul_comm _ _
      _ ≤ θ*(r i*κ i (p i)):=mul_le_mul_of_nonneg_right inside.1 (mul_nonneg (rp i).le pos)
      _ = θ*r i*κ i (p i):=(mul_assoc _ _ _).symm)
  obtain ⟨q,curve,bounds,mass⟩:=row (p i) (mem_ball.mp loc) t tp tr tg
  refine ⟨q,curve,?_,mass⟩
  intro z member
  obtain ⟨path,lo,hi⟩:=bounds z member
  have small₁:dist (X i (p i)) w<d/16*r i:=(div_lt_iff₀ (rp i)).mp prox
  have small₂:(S i)⁻¹<d/16*r i:=(div_lt_iff₀ (rp i)).mp cap
  have nearH:=abs_real_inner_le_norm (X i (p i)-w) n
  rw [flat.1,mul_one,←dist_eq_norm,inner_sub_left,wh,sub_zero] at nearH
  have hsplit:inner ℝ (X i z) n=inner ℝ n (X i z-X i (p i))+inner ℝ (X i (p i)) n:=by
    rw [←real_inner_comm n (X i z-X i (p i)),inner_sub_left];ring
  have esc:(S i)⁻¹ < inner ℝ (X i z) n:=by
    have tge:=mul_le_mul_of_nonneg_right inside.1 (rp i).le
    change θ*r i/4 < inner ℝ n (X i z-X i (p i)) at lo
    nlinarith only [hsplit,lo,(abs_le.mp nearH).1,small₁,small₂,tge,mul_pos dp (rp i)]
  exact ⟨path,lo,hi,esc,fun h=>(low z (Or.inl h)).not_ge esc.le,le_of_not_gt fun h=>(low z (Or.inr h)).not_ge esc.le⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_intermediate_magnification_resolving_the_height_ceiling_of_a_first_merger_core_there_are_uniformly_curved_marks_and_spatially_confined_positive_mass_balls_outside_its_entire_true_intrinsic_window_on_every_compact_positive_interval_of_radii
