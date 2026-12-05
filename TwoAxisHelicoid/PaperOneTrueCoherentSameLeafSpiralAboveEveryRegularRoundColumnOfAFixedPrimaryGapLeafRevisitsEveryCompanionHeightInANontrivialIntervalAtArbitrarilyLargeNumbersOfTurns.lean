import TwoAxisHelicoid.PaperTheEntireSufficientlyLowSupportFiberAboveARegularRoundFirstMergerColumnSplitsIntoFinitelyManyGenuineOrientedPrimaryLeafTurnHistoriesCapturingEveryDescendingSampleSequence
import TwoAxisHelicoid.PaperOneActualPhysicalConjugateOfEachPrimaryGapLeafHasEveryRealNumberAsAClusterValueAlongEveryPrescribedRegularExactVerticalFiberOfItsTrueBottomPlane
import TwoAxisHelicoid.PaperWhenEveryFinitePhysicalLabelIsAClusterValueOfOneOfFinitelyManyHistoriesOneFixedActualHistoryReturnsToEachValueInANonemptyOpenIntervalAlongStrictlyIncreasingNumbersOfTurns
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff
/-- On every regular round column about a nonzero true singularity, one fixed descending genuine return history on the prescribed nonflat primary leaf revisits every label in a whole open interval along infinitely many turns of one and the same handedness. A single global physical potential works simultaneously for all such columns and all initial height budgets. -/
theorem FirstMergerRawBlowdown.on_every_regular_round_column_one_genuine_descending_orbit_of_the_fixed_primary_leaf_has_a_nonempty_open_interval_of_distinct_finite_cluster_values_of_its_single_global_physical_conjugate
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n x:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)
    (gap:∀d∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n d):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    let Λ:=D.atlas.leaf x
    ∃(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun v:complexUnitDisk=>Z (v:ℂ)) ∧ range (fun v:complexUnitDisk=>Z (v:ℂ))=Λ ∧
      (∀v∈complexUnitDisk,HarmonicAt Z v ∧ (inner ℝ (fderiv ℝ Z v 1) (fderiv ℝ Z v I)=0 ∧ ‖fderiv ℝ Z v 1‖=‖fderiv ℝ Z v I‖) ∧ Injective (fderiv ℝ Z v)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧ (∀v∈complexUnitDisk,(F v).re=H (Z v) ∧ (F v).im=φ (Z v)) ∧ ContinuousOn φ Λ ∧
    ∀w∈D.P,w≠0→inner ℝ w n=0→
    let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
    ∀{R:ℝ}{c:ℂ},‖P w-c‖<R→∀σ:C(Circle,E3),(∀u,σ u∉D.P)→(∀u,H (σ u)=0)→(∀u,P (σ u)=c+R • (u:ℂ))→
    let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp (orientationCircleHomeomorph.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val))⟩
    ∀δ>0,∃η>0,∃Y:ℕ→E3,H (Y 0)<δ ∧ (∀k,Y k∈Λ ∧ P (Y k)=P (σ 1) ∧ 0<H (Y k)) ∧ StrictAnti (H ∘ Y) ∧ Tendsto (H ∘ Y) atTop (𝓝 0) ∧
      ((∀k,D.positiveFacePathReturn flat β η (Y k) (Y (k+1))) ∨ (∀k,D.positiveFacePathReturn flat β η (Y (k+1)) (Y k))) ∧
      ∃b r:ℝ,0<r ∧ ∀v∈ball b r,∃k:ℕ→ℕ,StrictMono k ∧ Tendsto (fun j=>φ (Y (k j))) atTop (𝓝 v):=by
  classical
  intro P H Λ
  obtain ⟨Z,F,φ,emb,ran,geo,an,rep,cont,reach⟩:=D.one_genuine_global_physical_conjugate_of_each_fixed_positive_primary_gap_leaf_has_every_real_number_as_a_cluster_value_on_every_prescribed_regular_exact_bottom_fiber flat xr xp gap
  refine ⟨Z,F,φ,emb,ran,geo,an,rep,cont,?_⟩
  intro w ws wn wh τ R c inside σ reg height circle β δ dp
  let S:={q:E3|q∈D.L ∧ P q=P (σ 1) ∧ 0<H q}
  obtain ⟨η,ep,all⟩:=D.the_whole_low_fiber_above_a_regular_round_face_column_is_the_union_of_finitely_many_genuine_same_leaf_return_histories_and_each_sequence_tending_to_the_floor_has_one_fixed_row_subsequence flat ws wn wh xr xp gap inside σ reg height circle
  obtain ⟨z,zp,low,_,_,E,dir,finite,T,_,edges,equis,own,null,sub⟩:=all δ dp
  let B(i:ℕ):={q:E3|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
  have mem(v:B 0)(i:ℕ):T v i∈B i:=by
    obtain ⟨e,id⟩:=equis i
    exact id v ▸ (e v).property
  let I:={v:B 0|D.atlas.leaf v.val=Λ}
  let _ : Finite (B 0):=finite.to_subtype
  let _ : Finite I:=inferInstance
  let labels(i:I)(k:ℕ):ℝ:=φ (T i.val k)
  have hit(v:ℝ):∃i:I,∃k:ℕ→ℕ,Tendsto k atTop atTop ∧ Tendsto (labels i ∘ k) atTop (𝓝 v):=by
    obtain ⟨q,qm,qc,fc⟩:=reach v (σ 1) (reg _) (height _)
    have hc:Tendsto (H ∘ q) atTop (𝓝 0):=(height 1) ▸ H.continuous.continuousAt.tendsto.comp qc
    obtain ⟨N,lower⟩:=eventually_atTop.mp (hc (Iio_mem_nhds zp))
    let k(i:ℕ):=N+i
    have inc:StrictMono k:=fun _ _ ht=>Nat.add_lt_add_left ht N
    have posY:∀y∈Λ,0<H y:=by
      have pos:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
      intro y hy;change 0 < inner ℝ n y;rw [real_inner_comm];exact pos _ hy
    have band(i:ℕ):(q ∘ k) i∈S ∧ H ((q ∘ k) i)<H (z 0):=by
      obtain ⟨land,eq⟩:=qm (k i)
      exact ⟨⟨(D.atlas.leaf_subset_regular xr land).1,eq,posY _ land⟩,lower _ (Nat.le_add_right _ _)⟩
    obtain ⟨j,f,g,im,cof,track⟩:=sub (q ∘ k) band (hc.comp inc.tendsto_atTop)
    have lands:T j (g 0)∈Λ:=track 0 ▸ (qm (k (f 0))).1
    have lref:D.atlas.leaf (T j (g 0))=Λ:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right (fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) lands)
    let i:I:=⟨j,(own j (g 0)).symm.trans lref⟩
    refine ⟨i,g,cof,((fc.comp inc.tendsto_atTop).comp im.tendsto_atTop).congr (fun m=>congrArg φ (track m))⟩
  obtain ⟨j,b,r,rp,interval⟩:=a_finite_family_of_true_turn_histories_covering_every_finite_cluster_label_has_one_fixed_row_revisiting_every_value_in_a_nonempty_open_interval labels hit
  let Y:=T j.val
  have mark(i:ℕ):Y i∈Λ ∧ P (Y i)=P (σ 1) ∧ 0<H (Y i):=by
    have eq:D.atlas.leaf (Y i)=Λ:=(own j.val i).trans j.property
    exact ⟨eq ▸ D.atlas.mem_leaf_self _,(mem j.val i).1.2⟩
  have anti:StrictAnti (H ∘ Y):=strictAnti_nat_of_succ_lt (fun i=>(mem j.val (i+1)).2.2.trans_le (mem j.val i).2.1)
  refine ⟨η,ep,Y,(mem j.val 0).2.2.trans low,mark,anti,null _,?_,b,r,rp,interval⟩
  rcases dir with h|h
  · exact Or.inl (fun k=>h ▸ edges j.val k)
  · right
    intro k
    have e:=edges j.val k
    rw [h] at e
    exact e
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.on_every_regular_round_column_one_genuine_descending_orbit_of_the_fixed_primary_leaf_has_a_nonempty_open_interval_of_distinct_finite_cluster_values_of_its_single_global_physical_conjugate
