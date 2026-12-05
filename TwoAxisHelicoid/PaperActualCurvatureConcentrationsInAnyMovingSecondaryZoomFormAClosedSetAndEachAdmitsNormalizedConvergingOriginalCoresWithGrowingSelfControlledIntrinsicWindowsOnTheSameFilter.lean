import TwoAxisHelicoid.PaperAllOriginalSamplesNearNonzeroSingularitiesHaveIntrinsicControlledBlowupPairs
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal

/-- Actual curvature concentration in a translated secondary zoom. Both
the sample and its growing scaled principal curvature occur at every
specified accuracy on the same original filter. -/
def ActualSecondaryCurvatureConcentrations (s:PaperSurface)(a t:ℕ→ℝ)(o:ℕ→E3)(l:Filter ℕ):Set E3:=
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
  {x:E3|∀ε>0,∀H:ℝ,∀ᶠ i in l,∃q:s.carrier,dist ((t i)⁻¹ • (X i q-o i)) x<ε ∧ H<t i*κ i q}

theorem the_actual_secondary_curvature_concentration_set_is_closed (s:PaperSurface)(a t:ℕ→ℝ)(o:ℕ→E3)(l:Filter ℕ):
    IsClosed (ActualSecondaryCurvatureConcentrations s a t o l) := by
  apply isClosed_of_closure_subset
  intro x member ε ep H
  obtain ⟨y,yin,close⟩:=Metric.mem_closure_iff.mp member (ε/2) (half_pos ep)
  filter_upwards [yin (ε/2) (half_pos ep) H] with i ⟨q,near,high⟩
  refine ⟨q,?_,high⟩
  exact (dist_triangle _ y x).trans_lt (by rw [dist_comm y x];linarith only [near,close])

theorem every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control
    (s:PaperSurface)(base:s.carrier){a t:ℕ→ℝ}{o:ℕ→E3}{l:Filter ℕ}(finer:l≤atTop)(ap:∀i,0<a i)
    (tp:∀ᶠ i in l,0<t i){x:E3}(hit:x∈ActualSecondaryCurvatureConcentrations s a t o l):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-o i)
    ∃p:ℕ→s.carrier,Tendsto (fun i=>Z i (p i)) l (𝓝 x) ∧ Tendsto (fun i=>t i*κ i (p i)) l atTop ∧
      ∀K>0,∀ᶠ i in l,∀q:s.carrier,HasShortPhysicalPath (X i) (p i) q (K/κ i (p i))→κ i q≤2*κ i (p i) := by
  classical
  intro X κ Z
  let h:=fun k:ℕ=>(k:ℝ)+1
  have hp(k:ℕ):0<h k:=by dsimp only [h];positivity
  let P:=fun (k i:ℕ)(q:s.carrier)=>dist (Z i q) x<2/(h k) ∧ h k<t i*κ i q ∧ 0<κ i q ∧
    ∀v:s.carrier,HasShortPhysicalPath (X i) q v (h k/κ i q)→κ i v≤2*κ i q
  have each(k:ℕ):∀ᶠ i in l,∃q,P k i q:=by
    have h1:1≤h k:=by dsimp only [h];linarith only [Nat.cast_nonneg (α:=ℝ) k]
    filter_upwards [tp,hit (h k)⁻¹ (inv_pos.mpr (hp k)) (2*(h k)^2)] with i pos ⟨mark,near,high⟩
    change dist (Z i mark) x<(h k)⁻¹ at near
    change 2*(h k)^2<t i*κ i mark at high
    have mp:0<κ i mark:=pos_of_mul_pos_right ((mul_pos (by norm_num) (sq_pos_of_pos (hp k))).trans high) pos.le
    have proper:IsProperMap (X i):=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isProperMap.comp (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap)
    have cur(v:s.carrier):κ i v=surfaceCurvatureScale s.position v/a i:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 v
    have ct:Continuous (κ i):=by simpa only [funext cur] using (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const (a i)
    obtain ⟨q,inc,short,control⟩:=curvature_doubling_in_arbitrary_intrinsic_physical_units (X i) proper (κ i) ct mark (hp k) mp
    have move:2*h k/κ i mark<t i/h k:=(div_lt_div_iff₀ mp (hp k)).mpr (by nlinarith only [high])
    have scaled:dist (Z i q) (Z i mark)=(t i)⁻¹*dist (X i q) (X i mark):=by rw [show dist (Z i q) (Z i mark)=_ from dist_smul₀ _ _ _,Real.norm_of_nonneg (inv_pos.mpr pos).le,dist_sub_right]
    have small:dist (Z i q) (Z i mark)<(h k)⁻¹:=by
      rw [scaled,←div_eq_inv_mul,div_lt_iff₀ pos,←div_eq_inv_mul]
      exact short.dist_le.trans_lt move
    refine ⟨q,?_,?_,mp.trans_le inc,control⟩
    · have tri:=dist_triangle (Z i q) (Z i mark) x
      rw [div_eq_mul_inv]
      linarith only [tri,small,near]
    · nlinarith only [high,mul_le_mul_of_nonneg_left inc pos.le,mul_le_mul_of_nonneg_right h1 (hp k).le,hp k]
  obtain ⟨u,ug,success⟩:=diverging_diagonal_of_eventually_each finer (fun k i=>∃q,P k i q) each
  let p:=fun i=>if yes:∃q,P (u i) i q then yes.choose else base
  have ok:∀ᶠ i in l,P (u i) i (p i):=success.mono (fun i hh=>by dsimp only [p];split <;> rename_i eq;exact eq.choose_spec;exact False.elim (eq hh))
  have grow:Tendsto (fun i=>h (u i)) l atTop:=by
    apply tendsto_atTop_mono (fun i=>(show (u i:ℝ)≤h (u i) by dsimp only [h];linarith))
    exact tendsto_natCast_atTop_atTop.comp ug
  have shrink:Tendsto (fun i=>2/h (u i)) l (𝓝 0):=tendsto_const_nhds.div_atTop grow
  refine ⟨p,?_,tendsto_atTop_mono' _ (ok.mono (fun _ f=>f.2.1.le)) grow,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [ok,shrink.eventually_lt_const ep] with i f sm
    exact f.1.trans sm
  · intro K _
    filter_upwards [ok,grow.eventually_ge_atTop K] with i f bound v path
    exact f.2.2.2 v (path.mono ((div_le_div_iff_of_pos_right f.2.2.1).mpr bound))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_secondary_curvature_concentration_set_is_closed
#print axioms TwoAxisHelicoid.Paper.every_true_curvature_concentration_of_a_moving_secondary_zoom_is_realized_on_the_same_filter_by_actual_cores_with_growing_original_intrinsic_control
