import TwoAxisHelicoid.PaperAllIdealAnglesCarryOriginalUnboundedCurvatureAtASignedUnitAxisPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace

/-- An actual sequence realizes both the given concentrated curvature and the
given material label at the same location and with the same scales. -/
theorem original_joint_curvature_concentration_has_actual_marked_sequences
    (s:PaperSurface)(D:s.carrier→ℂ)(z:E3)(w:ℂ)(h:OriginalMarkedCurvatureConcentration s D z w):
    ∃(a:ℕ→ℝ)(p q:ℕ→s.carrier),(∀i,0<a i) ∧ Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 z) ∧
      Tendsto (fun i=>surfaceCurvatureScale (fun x=>a i • s.position x) (p i)) atTop atTop ∧
      Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) atTop (𝓝 z) ∧ Tendsto (D ∘ q) atTop (𝓝 w):=by
  let e:ℕ→ℝ:=fun i=>1/((i:ℝ)+1)
  have ep(i):0<e i:=by dsimp [e];positivity
  have e0:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  choose a pos small p q nearP large nearQ angle using fun i:ℕ=>h (ball z (e i)) (ball_mem_nhds z (ep i)) (ball w (e i)) (ball_mem_nhds w (ep i)) (e i) (ep i) (i:ℝ)
  have converge{Y:Type}[PseudoMetricSpace Y](f:ℕ→Y)(c:Y)(b:∀i,f i∈ball c (e i)):Tendsto f atTop (𝓝 c):=by
    apply Metric.tendsto_nhds.mpr
    intro δ dp
    filter_upwards [e0.eventually_lt_const dp] with i hi
    exact lt_trans (b i) hi
  exact ⟨a,p,q,pos,squeeze_zero (fun i=>(pos i).le) (fun i=>(small i).le) e0,
    converge _ z nearP,tendsto_atTop_mono (fun i=>(large i).le) tendsto_natCast_atTop_atTop,converge _ z nearQ,converge _ w angle⟩

/-- An individual marked curvature concentration is realized at a true
singularity of a single raw atlas, with the prescribed label in its
material fiber and with the full original curvature blowup test. -/
theorem original_joint_curvature_concentration_gives_a_single_raw_singularity_with_the_prescribed_mark
    (s:PaperSurface)(D:s.carrier→ℂ)(z:E3)(w:ℂ)(h:OriginalMarkedCurvatureConcentration s D z w):
    ∃(a:ℕ→ℝ)(S L:Set E3)(l:Ultrafilter ℕ)(_A:BlowdownRegularAtlas s a l S L),
      Tendsto a atTop (𝓝 0) ∧ (l:Filter ℕ)≤atTop ∧ (0:E3)∈S ∧
    (∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p) ∧
    (∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B) ∧
    (∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V) ∧
    (∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) ∧ z∈S ∧ w∈materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) D z:=by
  obtain ⟨a,p,q,pos,sh,lim,cur,loc,angular⟩:=original_joint_curvature_concentration_has_actual_marked_sequences s D z w h
  obtain ⟨k,P,L,l,inc,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos sh
  have hit:=lim.comp inc.tendsto_atTop
  have high:=cur.comp inc.tendsto_atTop
  have pull:Tendsto k (l:Filter ℕ) atTop:=inc.tendsto_atTop.mono_left finer
  refine ⟨a ∘ k,P,L,l,A,sh.comp inc.tendsto_atTop,finer,org,blow,reg,hits,outside,?_,⟨q ∘ k,loc.comp pull,angular.comp pull⟩⟩
  by_contra nonsingular
  obtain ⟨V,near,K,event⟩:=reg z nonsingular
  obtain ⟨i,inside,large,bound⟩:=((hit.eventually near).and ((high.eventually_gt_atTop K).and event)).exists
  exact large.not_ge (bound (p (k i)) inside)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_joint_curvature_concentration_has_actual_marked_sequences
#print axioms TwoAxisHelicoid.Paper.original_joint_curvature_concentration_gives_a_single_raw_singularity_with_the_prescribed_mark
