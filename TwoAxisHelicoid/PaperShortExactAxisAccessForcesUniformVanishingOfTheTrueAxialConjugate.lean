import TwoAxisHelicoid.PaperScaledTrueEndCompanionAxialHeightVanishesUniformlyOnBothActualRays
import TwoAxisHelicoid.PaperAwayFromTheOriginEveryScaledOriginalShortPathControlsConjugate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff

/-- At a nonzero physical axis location, uniform arbitrarily short
original material paths reaching that very point propagate the zero
normalized conjugate height to *all* nearby original samples. -/
theorem exact_material_axis_access_forces_uniform_vanishing_of_the_original_axial_conjugate
    (s:PaperSurface){K:Set s.carrier}(core:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ, fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
      ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (m:E3)(unit:‖m‖=1)(axis:∀u:ℝ,u • m∈s.image)
    {ι:Type*}{l:Filter ι}{a:ι→ℝ}(pos:∀i,0<a i)(shr:Tendsto a l (𝓝 0))(t:ℝ)(tn:t≠0):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    (∀η>0,∃h>0,∀ᶠ i in l,∀p:s.carrier,X i p∈ball (t • m) h→∃w:s.carrier,X i w=t • m ∧ HasShortPhysicalPath (X i) p w η)→
    ∀ε>0,∃r>0,∀ᶠ i in l,∀p:s.carrier,X i p∈ball (t • m) r→
      |inner ℝ m (a i • coordinateToEuclidean (Y p))|<ε:=by
  intro X reach ε ep
  let z:=t • m
  let d:=min (ε/4) (‖z‖/4)
  have zn:‖z‖=|t|:=by dsimp [z];rw [norm_smul,unit,mul_one,Real.norm_eq_abs]
  have zp:0<‖z‖:=zn ▸ abs_pos.mpr tn
  have dp:0<d:=lt_min (by positivity) (by positivity)
  have small:d≤ε/4:=min_le_left _ _
  have away:2*d<‖z‖:=by linarith only [show d≤‖z‖/4 from min_le_right _ _,zp]
  have deriv:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v):=by
    intro p u off dx
    obtain ⟨dy,hd⟩:=law p u off dx
    exact ⟨dy,fun v=>(hd v).1⟩
  have vanish:=original_end_axial_conjugate_vanishes_uniformly_on_every_scaled_axis_away_from_zero s core Y R deriv m unit axis pos shr
    (abs_pos.mpr tn) (half_pos ep)
  have speed:=scaled_original_end_companion_short_path_control_near_nonzero_point s core Y (by
    intro p u off dx
    obtain ⟨dy,hd⟩:=law p u off dx
    exact ⟨dy,fun v=>(hd v).2.le⟩) shr z away
  obtain ⟨h,hp,paths⟩:=reach d dp
  refine ⟨min h d,lt_min hp dp,?_⟩
  filter_upwards [vanish,speed,paths] with i zero localControl join p pr
  obtain ⟨w,atAxis,short⟩:=join p (ball_subset_ball (min_le_left _ _) pr)
  have near:dist (X i p) z≤d:=(mem_ball.mp pr).le.trans (min_le_right _ _)
  let V:=fun q=>a i • coordinateToEuclidean (Y q)
  have distance:dist (V w) (V p)≤d:=localControl p w d near le_rfl short
  have az:|inner ℝ m (V w)|<ε/2:=zero t le_rfl w atAxis
  have diff:|inner ℝ m (V p)-inner ℝ m (V w)|≤d:=by
    rw [←inner_sub_right]
    apply (abs_real_inner_le_norm _ _).trans
    rw [unit,one_mul,←dist_eq_norm,dist_comm]
    exact distance
  have total:|inner ℝ m (V p)|≤|inner ℝ m (V p)-inner ℝ m (V w)|+|inner ℝ m (V w)|:=by
    simpa only [sub_add_cancel] using abs_add_le (inner ℝ m (V p)-inner ℝ m (V w)) (inner ℝ m (V w))
  change |inner ℝ m (V p)|<ε
  linarith only [diff,az,total,small,ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exact_material_axis_access_forces_uniform_vanishing_of_the_original_axial_conjugate

