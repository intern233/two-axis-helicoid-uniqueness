import TwoAxisHelicoid.PaperClassicalSingularPlaqueLimit

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff

def physicalPlaqueParameter (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (o y:E3):ℂ:=
  spatialGraphProjection 0 1 (T.symm (surfaceCartesianEquiv (y-o)))

def physicalPlaqueGap (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (v:ℂ→ℝ) (o y:E3):ℝ:=
  T.symm (surfaceCartesianEquiv (y-o)) 2-v (physicalPlaqueParameter T o y)

theorem moving_singular_plaque_coordinates {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    {S L:Set E3} {A:BlowdownRegularAtlas s a l S L} {ι:Type*} {k:Filter ι} {b:ι→E3} {r:ι→ℝ}
    (P:∀i,RawSingularCenteredGraph A (b i) (r i)) {T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}
    (fi:Tendsto (fun i=>(P i).frame.symm.toContinuousLinearMap) k (𝓝 T.symm.toContinuousLinearMap))
    {o:E3} (bt:Tendsto b k (𝓝 o)) {v:ℂ→ℝ} {U:Set ℂ}
    (vu:TendstoUniformlyOn (fun i=>(P i).height) v k U)
    {Y:ι→E3} {y:E3} (yt:Tendsto Y k (𝓝 y)) (inside:U∈𝓝 (physicalPlaqueParameter T o y))
    (vc:ContinuousAt v (physicalPlaqueParameter T o y)) :
    Tendsto (fun i=>(P i).basePoint (Y i)) k (𝓝 (physicalPlaqueParameter T o y)) ∧
    Tendsto (fun i=>(P i).heightGap (Y i)) k (𝓝 (physicalPlaqueGap T v o y)) := by
  have coords:=physical_frame_apply_tendsto fi ((surfaceCartesianEquiv.continuous.tendsto _).comp (yt.sub bt))
  have base:Tendsto (fun i=>(P i).basePoint (Y i)) k (𝓝 (physicalPlaqueParameter T o y)):=
    ((spatialGraphProjection 0 1).continuous.tendsto _).comp coords
  have hv:=physical_uniform_limit_on_moving_parameters vu vc base (base.eventually inside)
  exact ⟨base,((continuous_apply 2 |>.tendsto _).comp coords).sub hv⟩

theorem physical_orthogonal_plaque_base_bound {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    {S L:Set E3} {A:BlowdownRegularAtlas s a l S L} :
    ∃ K:ℝ,0<K ∧ ∀ (o:E3) (r:ℝ) (P:RawSingularCenteredGraph A o r) (y:E3),
      ‖P.basePoint y‖≤K*dist y o := by
  obtain ⟨B,bp,uniform⟩:=uniform_cartesian_orthogonal_bounds
  let π:=spatialGraphProjection 0 1
  let K:=‖π‖*B*‖surfaceCartesianEquiv.toContinuousLinearMap‖
  have kp:0≤K:=by dsimp [K];positivity
  refine ⟨K+1,by linarith,?_⟩
  intro o r P y
  have normB:‖P.frame.symm.toContinuousLinearMap‖≤B:=(uniform P.frame P.orthogonal).2
  have bound:=surfaceCartesianEquiv.toContinuousLinearMap.le_opNorm (y-o)
  change ‖π (P.frame.symm (surfaceCartesianEquiv (y-o)))‖≤_
  calc
    _ ≤ ‖π‖*‖P.frame.symm (surfaceCartesianEquiv (y-o))‖:=π.le_opNorm _
    _ ≤ ‖π‖*(B*‖surfaceCartesianEquiv (y-o)‖):=by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (P.frame.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right normB (norm_nonneg _))
    _ ≤ ‖π‖*(B*(‖surfaceCartesianEquiv.toContinuousLinearMap‖*‖y-o‖)):= by gcongr; exact bound
    _ = K*dist y o:=by rw [dist_eq_norm]; ring
    _ ≤ _:=mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.moving_singular_plaque_coordinates
#print axioms TwoAxisHelicoid.Paper.physical_orthogonal_plaque_base_bound
