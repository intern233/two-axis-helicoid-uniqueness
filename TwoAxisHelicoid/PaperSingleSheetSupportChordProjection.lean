import TwoAxisHelicoid.PaperRawSingleSheetActualTangentCoverage
import TwoAxisHelicoid.PaperRegularDoubleSheetsClosed
import TwoAxisHelicoid.UniformTangentGraphComplex

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold

/-- On each actual embedded tangent graph, one contractive linear projection into the real two-plane controls all spatial chords of the graph. -/
theorem actual_tangent_graph_admits_contracting_chord_projection
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y:M→Fin 3→ℝ} {N:M→E3} {p:M} {B D:ℝ}
    (G:UniformTangentGraph Y N p B D) (unit:‖N p‖=1):
    ∃ T:E3→L[ℝ]ℂ,‖T‖≤1 ∧
      ∀ u∈ball (0:ℂ) D,∀ v∈ball (0:ℂ) D,
        ‖G.complexPosition unit v-G.complexPosition unit u‖≤2*‖T (G.complexPosition unit v-G.complexPosition unit u)‖ := by
  let K:=normalReferencePlane (N p)
  let e:=normalReferencePlaneCoordinates unit
  let π:=K.orthogonalProjectionOnto
  let T:=e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp π
  refine ⟨T,ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by
    simpa only [T,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,LinearIsometryEquiv.norm_map,one_mul] using K.norm_orthogonalProjectionOnto_apply_le x),?_⟩
  intro u hu v hv
  let X:=G.complexPosition unit
  let c:=coordinateToEuclidean (Y p)
  have eq(z)(hz:z∈ball (0:ℂ) D):T (X z-c)=z:=by
    change e.symm (π (X z-c))=z
    rw [show π (X z-c)=e z from G.projection (e z) ((normalReferencePlaneCoordinates_ball unit).mpr hz),LinearIsometryEquiv.symm_apply_apply]
  have d:T (X v-X u)=v-u:=by
    calc
      _=T ((X v-c)-(X u-c)):=by congr 1;abel
      _=_:=by rw [map_sub,eq v hv,eq u hu]
  change ‖X v-X u‖≤2*‖T (X v-X u)‖
  rw [d]
  exact G.complexPosition_variation unit hu hv

/-- A regular single-sheet point has one fixed contractive plane projection controlling the Euclidean chords of the entire nearby limit support; the plane may be chosen independently of the two points tested. -/
theorem single_sheet_regular_support_has_planar_chord_projection
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:¬HasDoubleNormalSheets s N a l S L x):
    ∃ r>0,∃ T:E3→L[ℝ]ℂ,‖T‖≤1 ∧ ∀ y∈L∩ball x r,∀ z∈L∩ball x r,‖y-z‖≤2*‖T (y-z)‖ := by
  classical
  let X:=fun j (q:s.carrier)=>a j • coordinateToEuclidean (s.position q)
  obtain ⟨r,B,D,rp,_,room,graph⟩:=raw_no_double_sheets_eventually_one_actual_tangent_graph finer A reg regular (hits x reg.1) N nc unit orth single
  let Good:=fun j (T:E3→L[ℝ]ℂ)=>‖T‖≤1 ∧ ∀ p q:s.carrier,X j p∈ball x r→X j q∈ball x r→‖X j p-X j q‖≤2*‖T (X j p-X j q)‖
  have avail:∀ᶠ j in (l:Filter ℕ),∃ T,Good j T:=by
    filter_upwards [graph] with j data
    obtain ⟨c,_,G,cover⟩:=data
    obtain ⟨T,tn,chord⟩:=actual_tangent_graph_admits_contracting_chord_projection G (unit c)
    refine ⟨T,tn,?_⟩
    intro p q hp hq
    obtain ⟨u,hu,rfl⟩:=cover p hp
    obtain ⟨v,hv,rfl⟩:=cover q hq
    simpa only [UniformTangentGraph.complexPosition,comp_apply,map_smul,X] using chord v (ball_subset_ball room.le hv) u (ball_subset_ball room.le hu)
  let Tj:=fun j=>if h:∃ T,Good j T then Classical.choose h else 0
  have good:∀ᶠ j in (l:Filter ℕ),Good j (Tj j):=avail.mono (fun j h=>by simpa only [Tj,dite_eq_left h] using Classical.choose_spec h)
  let K:=closedBall (0:E3→L[ℝ]ℂ) 1
  have within:K∈l.map Tj:=good.mono fun _ h=>mem_closedBall_zero_iff.mpr h.1
  obtain ⟨T,mem,lim⟩:=(isCompact_closedBall (0:E3→L[ℝ]ℂ) 1).ultrafilter_le_nhds' (l.map Tj) within
  have tl:Tendsto Tj (l:Filter ℕ) (𝓝 T):=lim
  have sample(y:E3)(hy:y∈L):∃ f:ℕ→E3,Tendsto f (l:Filter ℕ) (𝓝 y) ∧ ∀ᶠ j in (l:Filter ℕ),f j∈range (X j):=by
    apply eventually_hit_metric_balls_admit_convergent_choice finer (fun j=>range (X j)) y
    intro ε ep
    filter_upwards [finer (hits y hy (ball y ε) (ball_mem_nhds y ep))] with j hit
    obtain ⟨p,hp⟩:=hit
    exact ⟨X j p,⟨p,rfl⟩,by simpa only [dist_comm] using mem_ball.mp hp⟩
  refine ⟨r,rp,T,mem_closedBall_zero_iff.mp mem,?_⟩
  intro y hy z hz
  obtain ⟨f,fl,rf⟩:=sample y hy.1
  obtain ⟨g,gl,rg⟩:=sample z hz.1
  have nearF:=fl (isOpen_ball.mem_nhds hy.2)
  have nearG:=gl (isOpen_ball.mem_nhds hz.2)
  have ev:Continuous (fun q:(E3→L[ℝ]ℂ)×E3=>q.1 q.2):=continuous_fst.clm_apply continuous_snd
  have tlv:Tendsto (fun j=>Tj j (f j-g j)) (l:Filter ℕ) (𝓝 (T (y-z))):=ev.continuousAt.tendsto.comp (tl.prodMk_nhds (fl.sub gl))
  apply le_of_tendsto_of_tendsto (fl.sub gl).norm ((tendsto_const_nhds (x:=(2:ℝ))).mul tlv.norm)
  filter_upwards [good,rf,rg,nearF,nearG] with j h fp gq fy gz
  obtain ⟨p,hp⟩:=fp
  obtain ⟨q,hq⟩:=gq
  rw [←hp,←hq]
  exact h.2 p q (hp.symm ▸ fy) (hq.symm ▸ gz)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.single_sheet_regular_support_has_planar_chord_projection
