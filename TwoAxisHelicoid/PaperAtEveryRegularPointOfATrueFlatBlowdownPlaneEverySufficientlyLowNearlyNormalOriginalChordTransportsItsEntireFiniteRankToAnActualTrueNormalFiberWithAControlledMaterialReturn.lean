import TwoAxisHelicoid.PaperTheTrueNormalFiberUnderTheUpperSheetOfANearlyNormalOriginalChordInjectsIntoTheInteriorMaterialHitsOnTheActualSlantedChord
import TwoAxisHelicoid.PaperEveryCompactRegularPartOfOneActualFlatBlowdownPlaneHasAUniformPhysicalTubeWhereAllOriginalSheetsHaveSmallCurvatureAndNearlyPolarNormals
import TwoAxisHelicoid.PaperEveryRegularPointOfAFlatLevelHasControlledExactOriginalSheetsAcrossAnyCompactPlanarPieceInOnePhysicalWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval Manifold ContDiff
theorem every_sufficiently_low_nearly_normal_original_chord_above_a_regular_flat_disk_produces_a_controlled_return_in_the_true_normal_fiber_with_full_rank_bounded_by_the_chord
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A n c){o:E3}(level:inner ℝ o n=c)(free:o∉S):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃r>0,∀ε>0,∃d>0,∀ᶠ i in (l:Filter ℕ),∀x∈closedBall o r,∀y∈closedBall o r,
      inner ℝ x n=c → inner ℝ y n=c → ∀b e:ℝ,|b|<d → |e|<d → x+b • n∈range (X i) → y+e • n∈range (X i) →
      8*dist x y<e-b →
      ∃g:C(unitInterval,ℝ),g 1=e ∧ b<g 0 ∧ (∀t,|g t|<ε ∧ x+t.val • (y-x)+g t • n∈range (X i)) ∧
        Nonempty ({v:ℝ|b<v ∧ v<g 0 ∧ x+v • n∈range (X i)} ↪
          {t:unitInterval|0<t ∧ t<1 ∧ x+b • n+t.val • ((y+e • n)-(x+b • n))∈range (X i)}):=by
  intro X
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨U,op,ou,graphs⟩:=each_regular_point_of_a_flat_blowdown_plane_has_a_physical_window_carrying_uniform_true_graphs_from_any_seed_on_any_compact_planar_piece s _ nc nu orth finer A regular hits outside flat o level free
  obtain ⟨r,rp,incl⟩:=Metric.mem_nhds_iff.mp ((op.inter A.closedS.isOpen_compl).mem_nhds (show o∈U∩Sᶜ from ⟨ou,free⟩))
  let K:=closedBall o (r/2) ∩ {z:E3|inner ℝ z n=c}
  have compact:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  have inside(w:E3)(wk:w∈K):w∈U∩Sᶜ:=incl (mem_ball.mpr ((mem_closedBall.mp wk.1).trans_lt (half_lt_self rp)))
  obtain ⟨δ,dp,bands⟩:=every_compact_regular_piece_of_a_genuine_flat_level_has_one_uniform_tube_where_all_original_material_has_small_rescaled_curvature_and_nearly_polar_normals s normal finer A regular hits outside flat compact (fun w wk=>⟨wk.2,(inside w wk).2⟩) (show 0<(1/4:ℝ) by norm_num)
  refine ⟨r/2,half_pos rp,?_⟩
  intro ε ep
  let η:=min δ ε
  obtain ⟨d,dd,ext⟩:=graphs K compact (fun w wk=>(inside w wk).1) (fun _ wk=>wk.2) η (lt_min dp ep)
  refine ⟨d,dd,?_⟩
  filter_upwards [ext,bands] with i lift cap x xr y yr xh yh b e bd ed old new sep
  let β:=fun t:unitInterval=>x+t.val • (y-x)
  have βc:Continuous β:=continuous_const.add (continuous_subtype_val.smul continuous_const)
  have inK(t:unitInterval):β t∈K:=by
    have physical:β t=(1-t.val) • x+t.val • y:=by dsimp [β];module
    refine ⟨physical ▸ (convex_closedBall o (r/2)) xr yr (sub_nonneg.mpr t.property.2) t.property.1 (by ring),?_⟩
    change inner ℝ (x+t.val • (y-x)) n=c
    rw [inner_add_left,real_inner_smul_left,inner_sub_left,xh,yh,sub_self,mul_zero,add_zero]
  obtain ⟨f,fc,f₀,mark⟩:=lift x ⟨xr,xh⟩ b bd old
  obtain ⟨g,gc,g₁,mark'⟩:=lift y ⟨yr,yh⟩ e ed new
  let u:C(unitInterval,ℝ):=⟨f ∘ β,fc.comp_continuous βc inK⟩
  let v:C(unitInterval,ℝ):=⟨g ∘ β,gc.comp_continuous βc inK⟩
  have β₀:β 0=x:=by change x+(0:ℝ) • (y-x)=x;simp
  have β₁:β 1=y:=by change x+(1:ℝ) • (y-x)=y;rw [one_smul];abel
  have u0:u 0=b:=by change f (β 0)=b;rw [β₀,f₀]
  have v1:v 1=e:=by change g (β 1)=e;rw [β₁,g₁]
  have tracks(t:unitInterval):|u t|<η ∧ |v t|<η ∧ β t+u t • n∈range (X i) ∧ β t+v t • n∈range (X i):=
    ⟨(mark _ (inK t)).1,(mark' _ (inK t)).1,(mark _ (inK t)).2,(mark' _ (inK t)).2⟩
  have trans(t:unitInterval)(w:ℝ)(isBetween:w∈uIcc (u t) (v t))(p:s.carrier)(eq:X i p=β t+w • n):
      1/2≤ |inner ℝ n (N (coordinateToEuclidean (s.position p)))|:=by
    have uh:=abs_lt.mp ((tracks t).1.trans_le (min_le_left δ ε))
    have vh:=abs_lt.mp ((tracks t).2.1.trans_le (min_le_left δ ε))
    have wb:|w|<δ:=abs_lt.mpr ⟨(lt_min uh.1 vh.1).trans_le isBetween.1,isBetween.2.trans_lt (max_lt uh.2 vh.2)⟩
    have close:dist (X i p) (β t)<δ:=by rw [eq,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,flat.1,mul_one];exact wb
    let m:=N (coordinateToEuclidean (s.position p))
    have nn:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,flat.1];norm_num
    change 1/2≤ |inner ℝ n m|
    rcases (cap p _ (inK t) close).2 with up|dn
    · have h:=abs_real_inner_le_norm n (m-n)
      rw [inner_sub_right,nn,flat.1,one_mul] at h
      linarith only [(abs_le.mp h).1,show ‖m-n‖<1/4 from up,le_abs_self (inner ℝ n m)]
    · have h:=abs_real_inner_le_norm n (m+n)
      rw [inner_add_right,nn,flat.1,one_mul] at h
      linarith only [(abs_le.mp h).2,show ‖m+n‖<1/4 from dn,neg_le_abs (inner ℝ n m)]
  have ranked:=between_two_transverse_original_sheets_a_nearly_normal_physical_chord_bounds_the_complete_true_normal_fiber_rank_below_its_upper_sheet s normal (A.positive i) flat.1 (xh.trans yh.symm) u v (fun t=>(tracks t).2.2.1) (fun t=>(tracks t).2.2.2) trans (by rwa [u0,v1])
  exact ⟨v,v1,u0 ▸ ranked.1 0,fun t=>⟨(tracks t).2.1.trans_le (min_le_right δ ε),(tracks t).2.2.2⟩,by simpa only [u0,v1] using ranked.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_low_nearly_normal_original_chord_above_a_regular_flat_disk_produces_a_controlled_return_in_the_true_normal_fiber_with_full_rank_bounded_by_the_chord
