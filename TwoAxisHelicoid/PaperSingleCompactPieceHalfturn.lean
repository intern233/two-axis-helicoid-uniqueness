import TwoAxisHelicoid.PaperRawSingleSheetCompactContinuousLift
import TwoAxisHelicoid.PaperRawThirdAxisPairedDisks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A connected compact set of regular multiplicity-one points in a
third-axis-centered ball away from the origin cannot contain a pair of
points exchanged by the third-axis half-turn. Unique nearest-point lifts
intertwine the actual surface symmetry at the two endpoints. -/
theorem two_axis_single_compact_piece_in_axial_ball_has_no_rotated_pair
    (s:PaperSurface) (horizontal:∀ u:ℝ, (![u,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ u:ℝ, (![0,0,u]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {K:Set E3}
    (compact:IsCompact K) (connected:IsPreconnected K) (reg:K⊆L \ S)
    (regular:∀ x∈K,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈K,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ p,‖N p‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:∀ x∈K,¬HasDoubleNormalSheets s N a l S L x)
    {t R:ℝ} (room:R < |t|) (inside:K⊆ball (coordinateToEuclidean ![0,t,0]) R) {y:E3} (yk:y∈K) :
    halfTurnY_E3 y∉K := by
  intro back
  let x:=coordinateToEuclidean ![0,t,0]
  let X:=coordinateToEuclidean ∘ s.position
  let b:=(R+|t|)/2
  have margin:0<b-R:=by dsimp [b];linarith
  have remain:0 < |t|-b:=by dsimp [b];linarith
  obtain ⟨U,π,_,inc,cont,nearest,uniform⟩:=raw_single_sheet_compact_sets_have_continuous_uniform_lifts
    finer A compact ⟨y,yk⟩ reg regular hits N nc unit orth single
  obtain ⟨D,J,_,_,act,pairs⟩:=raw_third_axis_exterior_ball_paired_disks s horizontal vertical
  obtain ⟨τ,τp,uniq⟩:=raw_no_double_sheets_uniform_nearest_point_ball finer A (reg back)
    (regular _ back) (hits _ back) N nc unit orth (single _ back)
  have small : ∀ᶠ j in atTop, D*a j < |t|-b := by
    have lim:Tendsto (fun j=>D*a j) atTop (𝓝 0):=by simpa only [mul_zero] using shrinks.const_mul D
    exact lim (gt_mem_nhds remain)
  obtain ⟨j,cπ,close,uniquePt,scaleSmall⟩ :=
    (cont.and ((Metric.tendstoUniformlyOn_iff.mp uniform (b-R) margin).and (uniq.and (finer small)))).exists
  have aj:=A.positive j
  let c:=coordinateToEuclidean ![0,t/a j,0]
  have center:a j • c=x := by
    change a j • coordinateToEuclidean (![0,t/a j,0]:Fin 3→ℝ)=coordinateToEuclidean ![0,t,0]
    rw [←map_smul]
    congr 1
    ext i
    fin_cases i <;> simp [smul_eq_mul,aj.ne',mul_div_cancel₀]
  have scale (v:s.carrier):dist (a j • X v) x=a j*dist (X v) c:=by
    rw [←center,dist_smul₀,Real.norm_eq_abs,abs_of_pos aj]
  have far : D+b/a j ≤ |t/a j| := by
    rw [abs_div,abs_of_pos aj]
    apply (le_div_iff₀ aj).mpr
    rw [add_mul,div_mul_cancel₀ _ aj.ne']
    linarith
  let p:=π j y
  let V:=X ⁻¹' ball c (b/a j)
  let W:=π j '' K
  have kin:W⊆V := by
    rintro _ ⟨v,hv,rfl⟩
    change dist (X (π j v)) c < b/a j
    apply (lt_div_iff₀ aj).mpr
    rw [mul_comm,←scale]
    have d1:dist v (a j • X (π j v))<b-R:=close v hv
    have d2:dist v x<R:=inside hv
    exact (dist_triangle (a j • X (π j v)) v x).trans_lt (by rw [dist_comm _ v];linarith)
  have path:IsPreconnected W:=connected.image _ (cπ.mono inc)
  have pw:p∈W:=mem_image_of_mem _ yk
  have symm (v:s.carrier) : a j • X (J v)=halfTurnY_E3 (a j • X v) := by
    rw [map_smul];exact congrArg (a j • ·) (act v)
  have jp:J p=π j (halfTurnY_E3 y) := by
    apply (uniquePt _ (mem_ball_self τp)).unique _ (nearest j _)
    intro v
    obtain ⟨q,rfl⟩:=J.surjective v
    change dist (halfTurnY_E3 y) (a j • X (J p)) ≤ dist (halfTurnY_E3 y) (a j • X (J q))
    rw [symm,symm,halfTurnY_E3.dist_map,halfTurnY_E3.dist_map]
    exact nearest j y q
  have jw:J p∈W:=jp ▸ mem_image_of_mem _ back
  have sep: Disjoint (connectedComponentIn V p) (connectedComponentIn V (J p)) :=
    (pairs (t/a j) (b/a j) far p (kin pw)).2.2.1
  exact Set.disjoint_left.mp sep (path.subset_connectedComponentIn pw kin jw) (mem_connectedComponentIn (kin jw))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_axis_single_compact_piece_in_axial_ball_has_no_rotated_pair
