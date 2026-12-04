import TwoAxisHelicoid.PaperSeparatedRawSingularPlaques

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- In a fixed ball, every nearby plaque of a fixed minimum radius lies
strictly on the side of the central disk where its center lies. No point
on the other closed side in that ball can have zero gap to this plaque.
The radius is uniform over centers, frames and choices of heights. -/
theorem raw_uniform_plaque_excludes_opposite_closed_side
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {o:E3} {R d:ℝ} (rp:0<R) (dp:0<d) (Q:RawSingularCenteredGraph A o R) :
    ∃ ρ:ℝ,0<ρ ∧ ∀ b∈ball o ρ,∀ (r:ℝ),d≤r → ∀ P:RawSingularCenteredGraph A b r,
      ball o ρ⊆P.basePoint ⁻¹' ball (0:ℂ) r ∧
      ∀ σ:ℝ,(σ=1 ∨ σ= -1) → 0<σ*Q.heightGap b → ∀ y∈ball o ρ,σ*Q.heightGap y≤0 → P.heightGap y≠0 := by
  obtain ⟨K,kp,base⟩:=physical_orthogonal_plaque_base_bound (A:=A)
  obtain ⟨J,jp,spatial⟩:=physical_orthogonal_plaque_spatial_bound (A:=A)
  have nh:Q.basePoint ⁻¹' ball (0:ℂ) R∈𝓝 o:=Q.basePoint_continuous.continuousAt.preimage_mem_nhds
    (Q.basePoint_center.symm ▸ ball_mem_nhds (0:ℂ) rp)
  obtain ⟨ε,ep,chart⟩:=Metric.mem_nhds_iff.mp nh
  let k:=min d (ε/(2*J))
  have pk:0<k:=lt_min dp (by positivity)
  let ρ:=min (ε/2) (k/(2*K))
  have pr:0<ρ:=lt_min (half_pos ep) (by positivity)
  have jk:J*k≤ε/2:=by
    have h: k≤ε/(2*J):=min_le_right _ _
    have := (le_div_iff₀ (by positivity : 0<2*J)).mp h
    linarith
  have kr:2*ρ*K≤k:=by
    have h:ρ≤k/(2*K):=min_le_right _ _
    have := (le_div_iff₀ (by positivity : 0<2*K)).mp h
    linarith
  refine ⟨ρ,pr,?_⟩
  intro b hb r dr P
  have ksmall:k≤r:=(min_le_left _ _).trans dr
  have bdist:dist b o<ρ:=hb
  have params (y:E3) (hy:y∈ball o ρ):P.basePoint y∈ball (0:ℂ) k:=by
    rw [mem_ball_zero_iff]
    have less:dist y b<2*ρ:=by linarith only [dist_triangle y o b,show dist y o<ρ from hy,dist_comm b o,bdist]
    exact (base b r P y).trans_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_left less kp) (by linarith only [kr]))
  refine ⟨fun _ h=>ball_subset_ball ksmall (params _ h),?_⟩
  intro σ sign side
  let Z:=P.patch ksmall
  have cnt (z:ℂ) (hz:z∈ball (0:ℂ) k):Q.basePoint (coordinateToEuclidean (Z.toFun z))∈ball (0:ℂ) R:=by
    apply chart
    change dist (coordinateToEuclidean (P.position z)) o<ε
    have d1:dist (coordinateToEuclidean (P.position z)) b<J*k:=
      (spatial b r P z (ball_subset_ball ksmall hz)).trans_lt (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) jp)
    linarith only [d1,bdist,dist_triangle (coordinateToEuclidean (P.position z)) b o,jk,min_le_left (ε/2) (k/(2*K))]
  have tri:=raw_patch_in_graph_cylinder_sign_trichotomy finer A regular Q Z isOpen_ball (convex_ball (0:ℂ) k).isPreconnected cnt
  have z0:=mem_ball_self (x:=(0:ℂ)) pk
  have center:coordinateToEuclidean (Z.toFun 0)=b:=congrArg coordinateToEuclidean P.position_zero
  have all:∀ z∈ball (0:ℂ) k,0<σ*Q.heightGap (coordinateToEuclidean (Z.toFun z)):=by
    rcases tri with h|h|h
    · have first:=h 0 z0
      dsimp only at first
      rw [center] at first
      rcases sign with rfl|rfl
      · linarith
      · exact fun z hz=>by simpa using h z hz
    · have first:=h 0 z0
      dsimp only at first
      rw [center] at first
      rw [first,mul_zero] at side
      exact False.elim (lt_irrefl _ side)
    · have first:=h 0 z0
      dsimp only at first
      rw [center] at first
      rcases sign with rfl|rfl
      · exact fun z hz=>by simpa using h z hz
      · linarith
  intro y hy other zero
  have contra:=all (P.basePoint y) (params y hy)
  change 0<σ*Q.heightGap (coordinateToEuclidean (P.position (P.basePoint y))) at contra
  rw [P.position_of_zero_gap zero] at contra
  exact other.not_gt contra

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_uniform_plaque_excludes_opposite_closed_side
