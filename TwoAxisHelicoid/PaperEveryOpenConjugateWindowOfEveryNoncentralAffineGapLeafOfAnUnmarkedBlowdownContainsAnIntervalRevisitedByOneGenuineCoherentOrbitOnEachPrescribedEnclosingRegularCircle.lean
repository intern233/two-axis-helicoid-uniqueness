import TwoAxisHelicoid.PaperOnEachRegularRoundColumnEncirclingANoncentralAffineFaceSingularityOfAnUnmarkedBlowdownTheWholeLowSupportSplitsIntoFinitelyManyActualOrderedLeafReturnRows
import TwoAxisHelicoid.PaperInEveryPrescribedOpenWindowOfFinitePhysicalLabelsOneOfFinitelyManyCofinalReturnRowsRevisitsEachLabelOfAWholeOpenSubinterval
import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralPhysicalReturnOrbits
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- On every regular round column about a nonzero true singularity, one fixed descending genuine return history on the prescribed nonflat primary leaf revisits every label in a whole open interval along infinitely many turns of one and the same handedness. A single global physical potential works simultaneously for all such columns and all initial height budgets. -/
theorem on_every_prescribed_regular_circle_about_a_noncentral_affine_face_singularity_one_genuine_oriented_same_leaf_orbit_revisits_an_open_interval_inside_each_prescribed_nonempty_open_conjugate_window
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n x:E3}{h₀:ℝ}(central:IsFlatBlowdownPlane D.atlas n 0)(flat:IsFlatBlowdownPlane D.atlas n h₀)(nc:h₀≠0)(xr:x∈D.L\D.P)(xp:h₀ < inner ℝ x n)
    (gap:∀d∈Ioc h₀ (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n d):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z-h₀
    let Λ:=D.atlas.leaf x
    ∃(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun v:complexUnitDisk=>Z (v:ℂ)) ∧ range (fun v:complexUnitDisk=>Z (v:ℂ))=Λ ∧
      (∀v∈complexUnitDisk,HarmonicAt Z v ∧ (inner ℝ (fderiv ℝ Z v 1) (fderiv ℝ Z v I)=0 ∧ ‖fderiv ℝ Z v 1‖=‖fderiv ℝ Z v I‖) ∧ Injective (fderiv ℝ Z v)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧ (∀v∈complexUnitDisk,(F v).re=H (Z v) ∧ (F v).im=φ (Z v)) ∧ ContinuousOn φ Λ ∧
    ∀w∈D.P,inner ℝ w n=h₀→
    let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
    ∀{R:ℝ}{c:ℂ},‖P w-c‖<R→∀σ:C(Circle,E3),(∀u,σ u∉D.P)→(∀u,H (σ u)=0)→(∀u,P (σ u)=c+R • (u:ℂ))→
    let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp (orientationCircleHomeomorph.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val))⟩
    ∀δ>0,∀U:Set ℝ,IsOpen U→U.Nonempty→∃η>0,∃Y:ℕ→E3,H (Y 0)<δ ∧ (∀k,Y k∈Λ ∧ P (Y k)=P (σ 1) ∧ 0<H (Y k)) ∧ StrictAnti (H ∘ Y) ∧ Tendsto (H ∘ Y) atTop (𝓝 0) ∧
      ((∀k,D.affinePositiveFacePathReturn flat β η (Y k) (Y (k+1))) ∨ (∀k,D.affinePositiveFacePathReturn flat β η (Y (k+1)) (Y k))) ∧
      ∃b r:ℝ,0<r ∧ ball b r⊆U ∧ ∀v∈ball b r,∃k:ℕ→ℕ,StrictMono k ∧ Tendsto (fun j=>φ (Y (k j))) atTop (𝓝 v):=by
  classical
  intro P H Λ
  obtain ⟨_,Z,F,φ,_,emb,ran,geo,an,rep,cont,reach⟩:=D.over_any_noncentral_affine_gap_one_fixed_actual_leaf_and_one_global_holomorphic_height_revisit_every_real_conjugate_value_on_each_regular_exact_normal_fiber central flat nc xr xp gap
  refine ⟨Z,F,φ,emb,ran,geo,an,rep,cont,?_⟩
  intro w ws wh τ R c inside σ reg height circle β δ dp U opU nonU
  have xp':0 < inner ℝ x n-h₀:=sub_pos.mpr xp
  have gap':∀r∈Ioc (0:ℝ) (inner ℝ x n-h₀),¬IsFlatBlowdownPlane D.atlas n (h₀+r):=by
    intro r hr
    exact gap _ ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  let S:={q:E3|q∈D.L ∧ P q=P (σ 1) ∧ 0<H q}
  obtain ⟨η,ep,all⟩:=D.on_each_regular_round_column_encircling_an_affine_face_singularity_the_entire_low_support_splits_into_finitely_many_genuine_same_leaf_return_rows central flat nc ws wh xr xp' gap' inside σ reg height circle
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
    obtain ⟨q,qm,qc,fc⟩:=reach v (σ 1) (reg _) ((real_inner_comm n (σ 1)).trans (sub_eq_zero.mp (height 1)))
    have hcont:Continuous H:=(continuous_const.inner continuous_id).sub continuous_const
    have hc:Tendsto (H ∘ q) atTop (𝓝 0):=(height 1) ▸ hcont.continuousAt.tendsto.comp qc
    obtain ⟨N,lower⟩:=eventually_atTop.mp (hc (Iio_mem_nhds zp))
    let k(i:ℕ):=N+i
    have inc:StrictMono k:=fun _ _ ht=>Nat.add_lt_add_left ht N
    have posY:∀y∈Λ,0<H y:=by
      have pos:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
      intro y hy;change 0 < inner ℝ n y-h₀;rw [real_inner_comm];exact sub_pos.mpr (pos _ hy)
    have band(i:ℕ):(q ∘ k) i∈S ∧ H ((q ∘ k) i)<H (z 0):=by
      obtain ⟨land,eq⟩:=qm (k i)
      exact ⟨⟨(D.atlas.leaf_subset_regular xr land).1,eq,posY _ land⟩,lower _ (Nat.le_add_right _ _)⟩
    obtain ⟨j,f,g,im,cof,track⟩:=sub (q ∘ k) band (hc.comp inc.tendsto_atTop)
    have lands:T j (g 0)∈Λ:=track 0 ▸ (qm (k (f 0))).1
    have lref:D.atlas.leaf (T j (g 0))=Λ:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right (fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) lands)
    let i:I:=⟨j,(own j (g 0)).symm.trans lref⟩
    refine ⟨i,g,cof,((fc.comp inc.tendsto_atTop).comp im.tendsto_atTop).congr (fun m=>congrArg φ (track m))⟩
  obtain ⟨j,b,r,rp,subU,interval⟩:=in_every_prescribed_finite_open_label_window_one_of_finitely_many_cofinal_turn_histories_revisits_the_entirety_of_a_nonempty_subinterval labels hit U opU nonU
  let Y:=T j.val
  have mark(i:ℕ):Y i∈Λ ∧ P (Y i)=P (σ 1) ∧ 0<H (Y i):=by
    have eq:D.atlas.leaf (Y i)=Λ:=(own j.val i).trans j.property
    exact ⟨eq ▸ D.atlas.mem_leaf_self _,(mem j.val i).1.2⟩
  have anti:StrictAnti (H ∘ Y):=strictAnti_nat_of_succ_lt (fun i=>(mem j.val (i+1)).2.2.trans_le (mem j.val i).2.1)
  refine ⟨η,ep,Y,(mem j.val 0).2.2.trans low,mark,anti,null _,?_,b,r,rp,subU,interval⟩
  rcases dir with h|h
  · exact Or.inl (fun k=>h ▸ edges j.val k)
  · right
    intro k
    have e:=edges j.val k
    rw [h] at e
    exact e

end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.on_every_prescribed_regular_circle_about_a_noncentral_affine_face_singularity_one_genuine_oriented_same_leaf_orbit_revisits_an_open_interval_inside_each_prescribed_nonempty_open_conjugate_window
