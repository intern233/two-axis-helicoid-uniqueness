import TwoAxisHelicoid.PaperConicalNormalResidual

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

private theorem normal_projection_of_residual_limit
    {l:Filter ℕ} [l.NeBot] {n w:ℕ→E3}{n₀ w₀:E3}
    (dn:Tendsto n l (𝓝 n₀))(dw:Tendsto w l (𝓝 w₀))
    (dr:Tendsto (fun k=>‖w k-unorientedNormalProj (n k) (w k)‖) l (𝓝 0)):
    w₀=unorientedNormalProj n₀ w₀:=by
  have residual:Tendsto (fun k=>‖w k-inner ℝ (n k) (w k) • n k‖) l (𝓝 ‖w₀-inner ℝ n₀ w₀ • n₀‖):=
    (dw.sub ((dn.inner dw).smul dn)).norm
  simp only [unorientedNormalProj_apply] at dr ⊢
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique residual dr))

/-- A physical sequence whose projected-conormal residual tends to zero
determines an exact annihilator of every tangent vector at its regular limit. -/
theorem BlowdownRegularAtlas.marked_normal_residual_limit
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L){x:E3}(hx:x∈L\S)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun t=>a j • s.position t) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀q:s.carrier,a j • coordinateToEuclidean (s.position q)∉V)
    (N:s.carrier→E3)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (p:ℕ→s.carrier)(cv:Tendsto (fun k=>a k • coordinateToEuclidean (s.position (p k))) (l:Filter ℕ) (𝓝 x))
    {w:ℕ→E3}{v:E3}(wv:Tendsto w (l:Filter ℕ) (𝓝 v))
    (rem:Tendsto (fun k=>‖w k-unorientedNormalProj (N (p k)) (w k)‖) (l:Filter ℕ) (𝓝 0)):
    ∀u∈A.tangentPlane x,inner ℝ (coordinateToEuclidean u) v=0:=by
  let n:=euclideanUnitChartNormal (A.patches x hx).position 0
  obtain ⟨σ,sign,lim⟩:=regular_seq_unit_normal_tendsto unit orth A finer regular hits outside hx cv
  have cn:Tendsto (fun k=>N (p k)) (l:Filter ℕ) (𝓝 (σ • n)):=lim
  have same:v=unorientedNormalProj n v:=by
    have eq:=normal_projection_of_residual_limit cn wv rem
    rcases sign with rfl|rfl
    · simpa only [one_smul] using eq
    · simpa only [neg_one_smul,unorientedNormalProj_neg] using eq
  have nr:‖n‖=1:=euclideanUnitChartNormal_unit ((A.patches x hx).regular 0 (mem_ball_self (by norm_num)))
  have nz:n≠0:=by intro z;rw [z,norm_zero] at nr;norm_num at nr
  intro u hu
  have t:unorientedNormalProj n (coordinateToEuclidean u)=0:=by
    simpa only [BlowdownRegularAtlas.normalProjection,hx,↓reduceDIte,n] using (A.mem_tangentPlane_iff_normalProjection_zero hx _).mp hu
  rw [unorientedNormalProj_apply] at t
  have perp:inner ℝ n (coordinateToEuclidean u)=0:=(smul_eq_zero.mp t).resolve_right nz
  conv_lhs => rhs;rw [same]
  rw [unorientedNormalProj_apply,real_inner_smul_right,show inner ℝ (coordinateToEuclidean u) n=0 from (real_inner_comm _ _).trans perp,mul_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.marked_normal_residual_limit
