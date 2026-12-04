import TwoAxisHelicoid.PaperSingleSheetConnectedBall
import TwoAxisHelicoid.PaperRawThirdAxisPairedDisks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- On the third axis, every nonzero regular point of a two-axis blowdown
must have double normal sheets. A single plaque would connect points
lying in opposite components under the original third-axis half-turn. -/
theorem two_axis_regular_third_axis_point_has_double_normal_sheets
    (s:PaperSurface) (horizontal:∀ u:ℝ, (![u,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ u:ℝ, (![0,0,u]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {t:ℝ} (tn:t≠0)
    (reg:coordinateToEuclidean ![0,t,0]∈L \ S)
    (regular:∃ V∈𝓝 (coordinateToEuclidean ![0,t,0]),∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ p,‖N p‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0) :
    HasDoubleNormalSheets s N a l S L (coordinateToEuclidean ![0,t,0]) := by
  by_contra single
  let x:=coordinateToEuclidean ![0,t,0]
  let X:=coordinateToEuclidean ∘ s.position
  let R:=|t|/2
  have rp:0<R:=half_pos (abs_pos.mpr tn)
  obtain ⟨ρ,ρp,together⟩:=blowdown_single_sheet_all_nearby_points_preconnected_in_given_ball
    finer A reg regular hits outside N nc unit orth single rp
  obtain ⟨D,J,_,_,_,pairs⟩:=raw_third_axis_exterior_ball_paired_disks s horizontal vertical
  have small : ∀ᶠ j in atTop, D*a j<R := by
    have lim:Tendsto (fun j=>D*a j) atTop (𝓝 0):=by simpa only [mul_zero] using shrinks.const_mul D
    exact lim (gt_mem_nhds rp)
  have hasPoint : ∀ᶠ j in (l:Filter ℕ),∃ p:s.carrier,a j • X p∈ball x ρ := finer (hits x reg.1 (ball x ρ) (ball_mem_nhds _ ρp))
  obtain ⟨j,⟨W,connected,near,within⟩,⟨p,hp⟩,scaleSmall⟩:=
    (together.and (hasPoint.and (finer small))).exists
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
  have far : D+R/a j ≤ |t/a j| := by
    rw [abs_div,abs_of_pos aj]
    apply (le_div_iff₀ aj).mpr
    rw [add_mul,div_mul_cancel₀ _ aj.ne']
    dsimp [R] at *
    linarith
  let V:=X ⁻¹' ball c (R/a j)
  have contained:W⊆V := by
    intro z hz
    change dist (X z) c < R/a j
    apply (lt_div_iff₀ aj).mpr
    rw [mul_comm,←scale]
    exact within z hz
  have pw:p∈W:=near p hp
  obtain ⟨same,_,disjoint,_,_⟩:=pairs (t/a j) (R/a j) far p (contained pw)
  change dist (X (J p)) c=dist (X p) c at same
  have jp:J p∈W := near (J p) (by
    change dist (a j • X (J p)) x < ρ
    rw [scale,same,←scale]
    exact hp)
  exact Set.disjoint_left.mp disjoint (connected.subset_connectedComponentIn pw contained jp)
    (mem_connectedComponentIn (contained jp))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_axis_regular_third_axis_point_has_double_normal_sheets
