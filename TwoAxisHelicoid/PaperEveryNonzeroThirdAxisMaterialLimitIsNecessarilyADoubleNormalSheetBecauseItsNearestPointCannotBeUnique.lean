import TwoAxisHelicoid.PaperEveryActualSampleApproachingANonzeroThirdAxisPointAtBlowdownHasZeroNormalComponentAlongThatAxis
import TwoAxisHelicoid.PaperRawSingleSheetUniqueNearest
import TwoAxisHelicoid.PaperRawThirdAxisPairedDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix
/-- A regular material point on the nonzero third axis has genuine
double normal sheets. A unique closest point would be fixed by the
third half-turn, whereas all three original axis intersections collapse
to the origin at blowdown. -/
theorem every_nonzero_third_axis_material_point_of_a_raw_two_axis_blowdown_has_double_normal_sheets
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {N:s.carrier→E3}(cn:Continuous N)(un:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {a:ℕ→ℝ}(sh:Tendsto a atTop (𝓝 0)){l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun w=>a n • s.position w) q)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    {t:ℝ}(tn:t≠0)(inside:coordinateToEuclidean ![0,t,0]∈L):
    HasDoubleNormalSheets s N a l S L (coordinateToEuclidean ![0,t,0]):=by
  let X:=coordinateToEuclidean ∘ s.position
  let x:=coordinateToEuclidean ![0,t,0]
  have tp:0< |t|:=abs_pos.mpr tn
  have clean:=paper_blowdown_third_axis_regular s horizontal vertical A.positive sh blow t tn
  obtain ⟨_,J,_,_,act,_⟩:=raw_third_axis_exterior_ball_paired_disks s horizontal vertical
  obtain ⟨B,bp,all⟩:=third_axis_intersection_exactly_three s horizontal vertical
  have fixed:halfTurnY_E3 x=x:=by apply surfaceCartesianEquiv.injective;ext j;fin_cases j <;> simp [x,halfTurnY_E3,halfTurnY]
  have equal(i:ℕ)(p:s.carrier):dist x (a i • X (J p))=dist x (a i • X p):=by
    calc
      _=dist (halfTurnY_E3 x) (halfTurnY_E3 (a i • X p)):=by rw [fixed,map_smul,←act]
      _=_:=halfTurnY_E3.dist_map _ _
  have bound(p:s.carrier)(fp:J p=p):|s.position p 1|≤B:=by
    have e:=act p
    rw [fp] at e
    have h:=congrArg WithLp.ofLp e
    change s.position p=halfTurnY (s.position p) at h
    have e0:=congrFun h 0
    have e2:=congrFun h 2
    change s.position p 0= -s.position p 0 at e0
    change s.position p 2= -s.position p 2 at e2
    have form:s.position p=![0,s.position p 1,0]:=by
      ext j;fin_cases j
      · change s.position p 0=0;linarith only [e0]
      · rfl
      · change s.position p 2=0;linarith only [e2]
    rcases (all _).mp ⟨p,form⟩ with h|h|h <;> rw [h] <;> simp [abs_of_pos bp,bp.le]
  by_contra single
  obtain ⟨r,rp,unique⟩:=raw_no_double_sheets_uniform_nearest_point_ball finer A ⟨inside,clean⟩ (reg x clean) (hits x inside) N cn un orth single
  have approach:∀ᶠ i in (l:Filter ℕ),∃q:s.carrier,a i • X q∈ball x (|t|/4):=finer (hits x inside _ (ball_mem_nhds x (show 0< |t|/4 by positivity)))
  have shrinking:∀ᶠ i in (l:Filter ℕ),a i*B< |t|/4:=(sh.mul_const B).mono_left finer |>.eventually
    (Iio_mem_nhds (by simpa only [zero_mul] using (show 0< |t|/4 by positivity)))
  obtain ⟨i,nr,⟨q,near⟩,little⟩:=(unique.and (approach.and shrinking)).exists
  obtain ⟨p,best,only⟩:=nr x (mem_ball_self rp)
  have fp:J p=p:=only _ (fun q=>by change dist x (a i • X (J p))≤dist x (a i • X q);rw [equal];exact best q)
  have close:dist x (a i • X p)< |t|/4:=(best q).trans_lt (by change dist x (a i • X q)< |t|/4;exact (dist_comm _ _).le.trans_lt (mem_ball.mp near))
  have cmp:=PiLp.dist_apply_le x (a i • X p) 1
  change dist t (a i*s.position p 1)≤_ at cmp
  rw [Real.dist_eq] at cmp
  have ab:|a i*s.position p 1|≤a i*B:=by rw [abs_mul,abs_of_pos (A.positive i)];exact mul_le_mul_of_nonneg_left (bound p fp) (A.positive i).le
  have tr:=abs_add_le (t-a i*s.position p 1) (a i*s.position p 1)
  rw [sub_add_cancel] at tr
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonzero_third_axis_material_point_of_a_raw_two_axis_blowdown_has_double_normal_sheets
