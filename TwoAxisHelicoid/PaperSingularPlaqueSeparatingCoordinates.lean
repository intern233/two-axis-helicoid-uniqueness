import TwoAxisHelicoid.PaperNearSingularGraphNormalOscillation
import TwoAxisHelicoid.PaperSingularPairNormalDistance
import TwoAxisHelicoid.PaperSingularPlaqueHeightCone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

private theorem signed_height_agrees_with_projection {u v:ℝ} (un:u≠0) (err:|u-v|≤|u|/2) : 0<u*v:=by
  rcases lt_or_gt_of_ne un with hn|hp
  · rw [abs_of_neg hn] at err
    exact mul_pos_of_neg_of_neg hn (by linarith only [(abs_le.mp err).1,hn])
  · rw [abs_of_pos hp] at err
    exact mul_pos hp (by linarith only [(abs_le.mp err).2,hp])

/-- In one ball and one fixed linear coordinate, the two sides of *every*
actual singular plaque of a common minimum radius give precisely the
order of all other nearby singular centers, up to its frame orientation. -/
theorem raw_singular_plaque_orders_nearby_centers
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {o:E3} {R d:ℝ} (rp:0<R) (dp:0<d) (Q:RawSingularCenteredGraph A o R)
    (f:E3→L[ℝ]ℝ) (normal:∀ v∈(fderiv ℝ Q.position 0).range,f (coordinateToEuclidean v)=0)
    {r₀ C:ℝ} (rr:0<r₀) (cp:0<C)
    (sec:∀ b∈S∩ball o r₀,∀ y∈S∩ball o r₀,‖y-b‖≤C*|f (y-b)|) :
    ∃ ρ:ℝ,0<ρ ∧ ∀ b∈S∩ball o ρ,∀ r:ℝ,d≤r → ∀ P:RawSingularCenteredGraph A b r,
        ball o ρ⊆P.basePoint ⁻¹' ball (0:ℂ) r ∧
        ∀ y∈S∩ball o ρ,y≠b → 0<(f y-f b)*(f (coordinateToEuclidean (P.frame ![0,0,1]))*P.heightGap y) := by
  obtain ⟨K,kp,base⟩:=physical_orthogonal_plaque_base_bound (A:=A)
  let ε:=1/(2*K*C)
  have ep:0<ε:=by dsimp [ε];positivity
  obtain ⟨δ,dp',nb⟩:=raw_nearby_plaque_chords_have_small_normal_component finer A regular rp dp Q f normal ep
  obtain ⟨t,tp,good⟩:=Metric.mem_nhds_iff.mp nb
  let δ':=min δ d
  let ρ:=min (min t r₀) (δ'/(2*K))
  have pr:0<ρ:=lt_min (lt_min tp rr) (div_pos (lt_min dp' dp) (by positivity))
  have in0:ball o ρ⊆ball o r₀:=ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have int':ball o ρ⊆ball o t:=ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have rad:2*ρ*K≤δ':=by
    have h:= (le_div_iff₀ (show 0<2*K by positivity)).mp (show ρ≤δ'/(2*K) from min_le_right _ _)
    linarith only [h]
  refine ⟨ρ,pr,?_⟩
  intro b hb r dr P
  have param(y:E3) (hy:y∈ball o ρ):P.basePoint y∈ball (0:ℂ) δ':=by
    have sep:dist y b<2*ρ:=by linarith only [dist_triangle y o b,show dist y o<ρ from hy,show dist b o<ρ from hb.2,dist_comm o b]
    apply mem_ball_zero_iff.mpr
    exact (base b r P y).trans_lt ((mul_lt_mul_of_pos_left sep kp).trans_le (by linarith only [rad]))
  refine ⟨fun y hy=>ball_subset_ball ((min_le_right _ _).trans dr) (param y hy),?_⟩
  intro y hy ne
  let z:=P.basePoint y
  let q:=coordinateToEuclidean (P.position z)
  let V:=coordinateToEuclidean (P.frame ![0,0,1])
  have eq:y=q+P.heightGap y • V:=(physicalPlaquePoint_inverse P.frame P.height b y).symm.trans
    (physicalPlaquePoint_vertical_decomposition P.frame P.height b _ z)
  have e:f (y-b)-f V*P.heightGap y=f (q-b):=by
    have e':f y=f q+P.heightGap y*f V:=by simpa only [map_add,map_smul,smul_eq_mul] using congrArg f eq
    rw [map_sub,map_sub,e']
    ring
  have short:=sec b ⟨hb.1,in0 hb.2⟩ y ⟨hy.1,in0 hy.2⟩
  have basebd:‖z‖≤K*‖y-b‖:=by simpa only [dist_eq_norm] using base b r P y
  have cn:|f (q-b)|≤ε*‖z‖:=good (int' hb.2) r dr P z (ball_subset_ball (min_le_left _ _) (param y hy.2))
  have err:|f (y-b)-f V*P.heightGap y|≤|f (y-b)|/2:=calc
    _ = |f (q-b)|:=congrArg abs e
    _ ≤ ε*‖z‖:=cn
    _ ≤ ε*(K*(C*|f (y-b)|)):=mul_le_mul_of_nonneg_left (basebd.trans (mul_le_mul_of_nonneg_left short kp.le)) ep.le
    _ = _:=by dsimp [ε];field_simp
  have non:f (y-b)≠0:=by
    intro h
    rw [h,abs_zero,mul_zero] at short
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr ne)).not_ge short
  simpa only [map_sub] using signed_height_agrees_with_projection non err

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_singular_plaque_orders_nearby_centers
