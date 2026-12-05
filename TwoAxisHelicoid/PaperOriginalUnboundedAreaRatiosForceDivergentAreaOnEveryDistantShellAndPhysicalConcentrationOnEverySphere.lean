import TwoAxisHelicoid.PaperTheWholeOriginalAreaRatioOfEveryInteriorBallIsBoundedByTheAreaOfAnyOuterConcentricShell
import TwoAxisHelicoid.PaperOneNonzeroGenuineCurvatureBlowupForcesUnboundedAreaRatiosOfBallsOnTheWholeSurface
import TwoAxisHelicoid.PaperMarkedShellConcentrationSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter MeasureTheory Manifold Metric Topology InnerProductSpace Matrix
open scoped Manifold Topology ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure

/-- A large area ratio on one finite interior ball forces area growth
on every sufficiently large shell of an arbitrarily prescribed positive
relative width. This implication uses the whole induced surface area. -/
theorem PaperSurface.unbounded_ball_area_ratios_force_divergence_on_every_distant_shell (s:PaperSurface)
    (big:∀C:ℝ,∃r:ℝ,0<r ∧ C*r^2<s.physicalRiemannianArea.real ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 r)):
    let X:=coordinateToEuclidean ∘ s.position
    ∀t:ℝ,1<t→∀C:ℝ,∀ᶠ R:ℝ in atTop,ENNReal.ofReal (C*R^2)<
      s.physicalRiemannianArea {p|R≤‖X p‖ ∧ ‖X p‖≤t*R}:=by
  intro X t ht C
  let μ:=s.physicalRiemannianArea
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let _:=s.physical_sigmaCompactSpace
  let _ : IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  let U:=max C 0+1
  have up:0<U:=by dsimp [U];linarith [le_max_right C 0]
  obtain ⟨B,bp,ratio⟩:=s.every_interior_ball_area_ratio_is_controlled_by_the_whole_outer_shell 0 ht
  obtain ⟨r,rp,high⟩:=big ((B+1)*U)
  filter_upwards [eventually_ge_atTop r] with R ge
  have Rp:=rp.trans_le ge
  let K:=X ⁻¹' ball 0 r
  let A:Set s.carrier:={p|R≤‖X p‖ ∧ ‖X p‖≤t*R}
  let Z:=fun p:s.carrier=>R⁻¹ • X p
  have nr(p:s.carrier):‖Z p‖=‖X p‖/R:=by rw [show ‖Z p‖=‖R⁻¹ • X p‖ from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr Rp.le),div_eq_inv_mul]
  have k:Z ⁻¹' ball 0 (r/R)=K:=by
    ext p
    change Z p∈ball 0 (r/R) ↔ X p∈ball 0 r
    rw [mem_ball_zero_iff,mem_ball_zero_iff,nr,div_lt_div_iff_of_pos_right Rp]
  have a:{p:s.carrier|1≤dist (Z p) 0 ∧ dist (Z p) 0≤t}=A:=by
    ext p
    simp only [A,mem_ofPred_eq,dist_zero_right,nr,le_div_iff₀ Rp,div_le_iff₀ Rp,one_mul]
  have h:=ratio R⁻¹ (r/R) (inv_pos.mpr Rp) (div_pos rp Rp) ((div_le_one Rp).mpr ge)
  change μ.real (Z ⁻¹' ball 0 (r/R))≤B*(r/R)^2*μ.real {p|1≤dist (Z p) 0 ∧ dist (Z p) 0≤t} at h
  rw [k,a] at h
  have force:U*R^2<μ.real A:=by
    by_contra! no
    have low:μ.real K≤B*r^2*U:=calc
      _≤B*(r/R)^2*(U*R^2):=h.trans (mul_le_mul_of_nonneg_left no (mul_nonneg bp (sq_nonneg _)))
      _=B*r^2*U:=by field_simp
    change (B+1)*U*r^2<μ.real K at high
    nlinarith only [low,high,mul_pos up (sq_pos_of_pos rp)]
  change ENNReal.ofReal (C*R^2)<μ A
  have ur:0<U*R^2:=mul_pos up (sq_pos_of_pos Rp)
  have lift:ENNReal.ofReal (U*R^2)<ENNReal.ofReal (μ.real A):=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ur.le).mpr force
  exact ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (show C≤U by dsimp [U];linarith [le_max_left C 0]) (sq_nonneg R))).trans_lt lift).trans_le (ENNReal.ofReal_toReal_le)

theorem genuine_two_axis_blowdowns_have_physical_area_concentration_on_every_sphere
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}(pos:∀i,0<a i)(l:Ultrafilter ℕ)(shr:Tendsto a (l:Filter ℕ) (𝓝 0)):
    ∀r:ℝ,0<r→∃x:E3,‖x‖=r ∧ x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ):=by
  have raw:=s.unbounded_ball_area_ratios_force_divergence_on_every_distant_shell
    (original_two_axis_ball_area_ratios_are_unbounded s horizontal vertical)
  have h:=s.marked_sphere_contains_concentration univ (by simpa only [univ_inter,mem_Icc,Function.comp_apply] using raw) pos l shr
  have eq:s.rescaledAreaFrom univ a=s.rescaledPhysicalArea a:=by
    funext i V
    simp [PaperSurface.rescaledAreaFrom,PaperSurface.rescaledPhysicalArea]
  rwa [eq] at h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.unbounded_ball_area_ratios_force_divergence_on_every_distant_shell
#print axioms TwoAxisHelicoid.Paper.genuine_two_axis_blowdowns_have_physical_area_concentration_on_every_sphere
