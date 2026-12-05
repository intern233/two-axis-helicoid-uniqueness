import TwoAxisHelicoid.PaperRawEndLimit
import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalEmbeddedMinimalPuncturedTorusTheGenuineFirstMergerAlternativeIsImpossibleAndEveryFixedCoreCapturesAFixedFractionOfEveryLargeMaterialBall
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology
theorem all_intermediate_values_of_every_continuous_spatial_observable_between_bounded_true_blowdown_support_points_are_attained_in_one_common_compact_window {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){K:ℝ}(kp:0<K):
    ∃T>0,∀x∈D.L∩ball 0 K,∀y∈D.L∩ball 0 K,∀F:E3→ℝ,Continuous F →
      Ioo (F x) (F y)⊆F '' (D.L∩closedBall 0 T):=by
  classical
  obtain ⟨o,_⟩:=paper_has_positive_curvature s
  let X:=coordinateToEuclidean ∘ s.position
  let Z(i:ℕ)(p:s.carrier):=a i • X p
  obtain ⟨T,tp,join⟩:=uniform_physical_core_connectivity_joins_all_bounded_marks_in_one_fixed_rescaled_ball s o (on_every_unmarked_original_embedded_minimal_punctured_torus_all_first_mergers_are_impossible_and_every_fixed_core_captures_a_uniform_fraction_of_every_large_material_ball s o).2.1 D.atlas.positive D.shrinks K kp
  refine ⟨T,tp,?_⟩
  intro x xm y ym F cf t ht
  let V(i:ℕ):=connectedComponentIn ((Z i) ⁻¹' ball 0 T) o
  have lo:=D.hits x xm.1 (ball 0 K∩{z|F z<t}) ((isOpen_ball.inter (isOpen_lt cf continuous_const)).mem_nhds ⟨xm.2,ht.1⟩)
  have hi:=D.hits y ym.1 (ball 0 K∩{z|t<F z}) ((isOpen_ball.inter (isOpen_lt continuous_const cf)).mem_nhds ⟨ym.2,ht.2⟩)
  have obs:∀ᶠi:ℕ in atTop,∃q∈V i,F (Z i q)=t:=by
    filter_upwards [lo,hi,join] with i low high conn
    obtain ⟨u,ub,ul⟩:=low
    obtain ⟨v,vb,vl⟩:=high
    have cz:Continuous (Z i):=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
    exact isPreconnected_connectedComponentIn.intermediate_value (conn u (mem_ball_zero_iff.mp ub)) (conn v (mem_ball_zero_iff.mp vb)) (cf.comp cz).continuousOn ⟨ul.le,vl.le⟩
  let q(i:ℕ):=if h:∃p∈V i,F (Z i p)=t then h.choose else o
  have ev:∀ᶠi in (D.l:Filter ℕ),q i∈V i ∧ F (Z i (q i))=t:=by
    filter_upwards [obs.filter_mono D.finer] with i h
    simpa only [q,h,↓reduceDIte] using h.choose_spec
  have bd:∀ᶠi in (D.l:Filter ℕ),Z i (q i)∈closedBall 0 T:=ev.mono fun i h=>ball_subset_closedBall (connectedComponentIn_subset ((Z i) ⁻¹' ball 0 T) o h.1)
  obtain ⟨z,zc,lim⟩:=(isCompact_closedBall (0:E3) T).ultrafilter_le_nhds' (D.l.map (fun i=>Z i (q i))) bd
  have cv:Tendsto (fun i=>Z i (q i)) (D.l:Filter ℕ) (𝓝 z):=lim
  have zl:z∈D.L:=by
    by_contra miss
    obtain ⟨U,nb,ex⟩:=D.outside z miss
    obtain ⟨i,isin,absent⟩:=((cv.eventually nb).and (ex.filter_mono D.finer)).exists
    exact absent (q i) isin
  exact ⟨z,⟨zl,zc⟩,tendsto_nhds_unique (cf.continuousAt.tendsto.comp cv) (tendsto_const_nhds.congr' (ev.mono fun i row=>row.2.symm))⟩
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.all_intermediate_values_of_every_continuous_spatial_observable_between_bounded_true_blowdown_support_points_are_attained_in_one_common_compact_window
