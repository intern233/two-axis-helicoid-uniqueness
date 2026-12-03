import TwoAxisHelicoid.PaperRawSingleSheetActualTangentCoverage
import TwoAxisHelicoid.PaperSingleTangentGraphUniqueNearest
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- At a non-double regular point, a fixed full three-dimensional ball
eventually has a unique nearest point on the ENTIRE original rescaled
surface for every query in the ball. -/
theorem raw_no_double_sheets_uniform_nearest_point_ball
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (hx:x∈L \ S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (N:s.carrier→E3) (continuous:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    (single:¬HasDoubleNormalSheets s N a l S L x) :
    ∃ τ:ℝ,0<τ ∧ ∀ᶠ j in (l:Filter ℕ),∀ y∈ball x τ,
      ∃! p:s.carrier,∀ q:s.carrier,dist y (a j • coordinateToEuclidean (s.position p))≤dist y (a j • coordinateToEuclidean (s.position q)) := by
  obtain ⟨ρ,B,D,rp,Bp,room,sheets⟩:=raw_no_double_sheets_eventually_one_actual_tangent_graph finer A hx regular hits N continuous unit orth single
  let τ:=min (ρ/8) (1/(64*B))
  have tp:0<τ:=lt_min (div_pos rp (by norm_num)) (one_div_pos.mpr (mul_pos (by norm_num) Bp))
  have tr:τ≤ρ/8:=min_le_left _ _
  have tB:τ*(64*B)≤1:=(le_div_iff₀ (mul_pos (by norm_num) Bp)).mp (min_le_right _ _)
  refine ⟨τ,tp,?_⟩
  filter_upwards [sheets,finer (hits (ball x τ) (ball_mem_nhds x tp))] with j sheet pt
  obtain ⟨p,_,G,cover⟩:=sheet
  obtain ⟨q₀,hit⟩:=pt
  let Y:s.carrier→Fin 3→ℝ:=fun q=>a j • s.position q
  let X:=coordinateToEuclidean ∘ Y
  have changeX (q:s.carrier): X q=a j • coordinateToEuclidean (s.position q):=map_smul _ _ _
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero (a j) (A.positive j).ne').isClosedEmbedding.comp s.closedEmbedding
  intro y hy
  have yx:dist y x<τ:=mem_ball.mp hy
  have qx:dist (X q₀) x<τ:=by rw [changeX];exact mem_ball.mp hit
  have near:dist y (X q₀)<2*τ:=by
    have h:=dist_triangle y x (X q₀)
    rw [dist_comm x (X q₀)] at h;linarith
  obtain ⟨u,_,minu⟩:=tube_exists_nearest emb ⟨q₀⟩ y
  change ∀ q,dist y (X u)≤dist y (X q) at minu
  refine ⟨u,fun q=>by simpa only [←changeX] using minu q,?_⟩
  intro v vmin
  have minv:∀ q,dist y (X v)≤dist y (X q):=by simpa only [changeX] using vmin
  have all (t:s.carrier) (short:dist y (X t)<2*τ):∃ z∈ball (0:ℂ) (5*ρ),G.complexParameter (unit p) z=t:=by
    apply cover
    rw [←changeX]
    have h:=dist_triangle (X t) y x
    rw [dist_comm (X t) y] at h
    linarith
  have ush:dist y (X u)<2*τ:=(minu q₀).trans_lt near
  obtain ⟨z,zi,uz⟩:=all u ush
  obtain ⟨w,wi,vw⟩:=all v ((minv q₀).trans_lt near)
  have domain:ball (0:ℂ) (5*ρ)⊆ball 0 D:=ball_subset_ball room.le
  have one:z=w:=by
    apply actual_tangent_graph_nearest_point_unique G (unit p) Bp.le (domain zi) (domain wi) (y:=y)
    · exact .of_forall fun k=>by change dist y (X (G.complexParameter (unit p) z))≤dist y (X _);rw [uz];exact minu _
    · change dist y (X (G.complexParameter (unit p) z))=dist y (X (G.complexParameter (unit p) w))
      rw [uz,vw];exact le_antisymm (minu v) (minv u)
    · change 16*B*dist y (X (G.complexParameter (unit p) z))<1
      rw [uz]
      have h:=mul_lt_mul_of_pos_left ush (mul_pos (by norm_num:0<(16:ℝ)) Bp)
      nlinarith only [h,tB,(mul_pos tp Bp)]
  rw [←vw,←uz,one]
end
end TwoAxisHelicoid.Paper
