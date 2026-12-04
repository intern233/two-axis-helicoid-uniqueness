import TwoAxisHelicoid.PaperSquaredRadiusCurveConvexity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

/-- Of two unit directions separated in the unit sphere at least one full
forward ray from a unit base point stays quantitatively away from zero. -/
theorem one_of_two_separated_rays_avoids_origin {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p v w:E} (hp:‖p‖=1) (hv:‖v‖=1) (hw:‖w‖=1) :
    (∀ t:ℝ,0≤t → ‖v-w‖/4≤‖p+t • v‖) ∨ (∀ t:ℝ,0≤t → ‖v-w‖/4≤‖p+t • w‖) := by
  have ray (u:E) (hu:‖u‖=1) (t:ℝ) (ht:0≤t):‖p+u‖≤2*‖p+t • u‖:=by
    have rev:=abs_norm_sub_norm_le (t • u) (-p)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hu,mul_one,norm_neg,hp,
      sub_neg_eq_add,add_comm (t • u) p] at rev
    have diff:‖(1-t) • u‖≤‖p+t • u‖:=by
      simpa only [norm_smul,Real.norm_eq_abs,hu,mul_one,abs_sub_comm 1 t] using rev
    have eq:p+u=(p+t • u)+(1-t) • u:=by rw [sub_smul,one_smul];abel
    rw [eq]
    linarith [norm_add_le (p+t • u) ((1-t) • u)]
  by_contra! bad
  obtain ⟨⟨s,sp,first⟩,⟨t,tp,second⟩⟩:=bad
  have tri:‖v-w‖≤‖p+v‖+‖p+w‖:=by
    simpa only [add_sub_add_left_eq_sub] using norm_sub_le (p+v) (p+w)
  linarith [ray v hv s sp,ray w hw t tp]

theorem distinct_nearby_unit_complex_rotation {e:ℝ} (ep:0<e) :
    ∃ a:ℂ,‖a‖=1 ∧ 0<‖a-1‖ ∧ ‖a-1‖<e := by
  let F:=fun t:ℝ=>Complex.exp ((t:ℂ)*Complex.I)
  have ct:Continuous F:=Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have F0:F 0=1:=by simp [F]
  have nh:∀ᶠ t in 𝓝 (0:ℝ),F t∈ball (1:ℂ) e:=ct.continuousAt.preimage_mem_nhds (F0 ▸ ball_mem_nhds _ ep)
  obtain ⟨d,dp,sub⟩:=Metric.mem_nhds_iff.mp nh
  let t:=min d Real.pi/2
  have tp:0<t:=half_pos (lt_min dp Real.pi_pos)
  have td:t<d:=(half_lt_self (lt_min dp Real.pi_pos)).trans_le (min_le_left _ _)
  have tpi:t<Real.pi:=(half_lt_self (lt_min dp Real.pi_pos)).trans_le (min_le_right _ _)
  have inside:=sub (show t∈ball (0:ℝ) d by simpa [Real.dist_eq,abs_of_pos tp] using td)
  refine ⟨F t,?_,norm_pos_iff.mpr (sub_ne_zero.mpr ?_),?_⟩
  · simp [F,Complex.norm_exp]
  · intro eq
    have im:=congrArg Complex.im eq
    simp [F,Complex.exp_mul_I] at im
    exact (Real.sin_pos_of_pos_of_lt_pi tp tpi).ne' im
  · simpa only [dist_eq_norm] using mem_ball.mp inside

/-- A prescribed negative tangent slope gives an actual downward direction
whose forward ray stays away from the missing point, with uniform constants
for every tangent plane and every base point of the unit sphere. -/
theorem tilted_plane_has_downward_ray_away_from_origin
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η:ℝ} (ep:0<η) :
    ∃ c:ℝ,0<c ∧ ∀ (L:ℂ→ₗᵢ[ℝ]E) (h:E→L[ℝ]ℝ),‖h‖≤1 →
      ∀ p:E,‖p‖=1 → ∀ u:ℂ,‖u‖=1 → h (L u)≤ -η →
      ∃ v:ℂ,‖v‖=1 ∧ h (L v)≤ -η/2 ∧ ∀ s:ℝ,0≤s → c≤‖p+s • L v‖ := by
  obtain ⟨a,na,ap,near⟩:=distinct_nearby_unit_complex_rotation (half_pos ep)
  refine ⟨‖a-1‖/4,by positivity,?_⟩
  intro L h h1 p hp u hu down
  let w:=a*u
  have nw:‖w‖=1:=by simp [w,na,hu]
  have sep:‖L u-L w‖=‖a-1‖:=by
    rw [←L.map_sub,L.norm_map,norm_sub_rev,show w-u=(a-1)*u by dsimp [w];ring,norm_mul,hu,mul_one]
  have changeH:|h (L w)-h (L u)|≤‖a-1‖:=by
    rw [←h.map_sub,←Real.norm_eq_abs]
    apply (h.le_opNorm _).trans
    rw [norm_sub_rev,sep]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (a-1))
  have wh:h (L w)≤ -η/2:=by linarith [(abs_le.mp changeH).2]
  rcases one_of_two_separated_rays_avoids_origin hp ((L.norm_map u).trans hu) ((L.norm_map w).trans nw) with l|r
  · exact ⟨u,hu,by linarith,sep ▸ l⟩
  · exact ⟨w,nw,wh,sep ▸ r⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_of_two_separated_rays_avoids_origin
#print axioms TwoAxisHelicoid.Paper.distinct_nearby_unit_complex_rotation
#print axioms TwoAxisHelicoid.Paper.tilted_plane_has_downward_ray_away_from_origin
