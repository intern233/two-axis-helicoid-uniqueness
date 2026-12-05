import TwoAxisHelicoid.PaperTheContactSetOfAnyPositiveActualSecondaryLeafWithThePuncturedBasalPlaneIsRelativelyOpenByGenuineUniformConformalDisksAndTheirPositiveHeightHarnackEstimate
import TwoAxisHelicoid.PaperHalfspaceLeafProperAndEnds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The full spatial closure of each individual positive intrinsic leaf
adds precisely the basal plane. Every point of that plane is approached
by the same leaf outside every given compact part of its parameter space. -/
theorem each_positive_actual_secondary_leaf_of_every_concentrating_zoom_without_a_positive_unit_singularity_has_its_entire_basal_plane_as_the_exact_spatial_boundary
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (c:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0))
    (none:¬HasPositiveUnitSecondarySingularity D w n):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (c i))
    let b:=fun i=>a i/t i
    let S:=secondaryMaterialSingularSet s c a t D.l
    let L:=secondaryMaterialTrace s c b D.l
    let A:=trueSecondaryLeafAtlas s c a t D.l D.finer D.marks.positive tp
    let H:=fun v:E3=>inner ℝ n v
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) (c i)) (D.l:Filter ℕ) atTop →
    ∀x:E3,∀reg:x∈L\S,0<H x →
      letI:=A.intrinsicLeafTopology reg
      let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
      closure (A.leaf x)=A.leaf x∪{v:E3|H v=0} ∧
        ∀y:E3,H y=0 → ∀K:Set (IntrinsicSecondaryLeaf A x),IsCompact K → y∈closure (X '' Kᶜ):=by
  intro o b S L A H here hot x reg pos
  let _:=A.intrinsicLeafTopology reg
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  let U:={v:E3|H v=0 ∧ v≠0}
  let K:Set U:=Subtype.val ⁻¹' closure (A.leaf x)
  have conn:IsPreconnected U:=by simpa only [U,H,inner_zero_right] using the_affine_plane_of_a_unit_normal_punctured_at_its_mark_is_preconnected 0 n flat.1
  let _:PreconnectedSpace U:=Subtype.preconnectedSpace conn
  obtain ⟨y,yc,yn,y0,_⟩:=each_positive_secondary_leaf_of_a_concentrating_zoom_without_a_positive_unit_singularity_accumulates_at_a_nonzero_regular_basal_point D nz wh flat normal c tp tz none here hot x reg pos
  have pro:=the_basal_contact_set_of_each_positive_true_secondary_leaf_contains_a_whole_relative_neighborhood_of_each_of_its_nonzero_points D nz wh flat normal c tp tz none here hot x reg pos
  have op:IsOpen K:=by
    apply Metric.isOpen_iff.mpr
    intro v vc
    obtain ⟨r,rp,all⟩:=pro v vc v.property.2 v.property.1
    exact ⟨r,rp,fun p ip=>all p (mem_ball.mp ip) p.property.1⟩
  have closed:IsClosed K:=isClosed_closure.preimage continuous_subtype_val
  have eqK:K=univ:=(show IsClopen K from ⟨closed,op⟩).eq_univ ⟨⟨y,y0,yn⟩,yc⟩
  have punct(v:E3)(vh:H v=0)(vn:v≠0):v∈closure (A.leaf x):=show (⟨v,vh,vn⟩:U)∈K from eqK.symm ▸ mem_univ _
  have base(v:E3)(vh:H v=0):v∈closure (A.leaf x):=by
    by_cases vn:v=0
    · subst v
      apply isClosed_closure.closure_subset
      apply Metric.mem_closure_iff.mpr
      intro e ep
      let a:=e/(2*‖y‖)
      have ap:0<a:=div_pos ep (mul_pos (by norm_num) (norm_pos_iff.mpr yn))
      have h:H (a • y)=0:=by change inner ℝ n (a • y)=0; rw [real_inner_smul_right,show inner ℝ n y=0 from y0,mul_zero]
      refine ⟨a • y,punct _ h (smul_ne_zero ap.ne' yn),?_⟩
      rw [dist_zero_left,norm_smul,Real.norm_of_nonneg ap.le]
      dsimp only [a]
      calc
        e/(2*‖y‖)*‖y‖=e/2:=by field_simp [norm_ne_zero_iff.mpr yn]
        _<e:=half_lt_self ep
    · exact punct v vh vn
  obtain ⟨inside,closed,emb,_,_⟩:=each_positive_secondary_leaf_at_a_contact_without_a_positive_secondary_unit_singularity_is_properly_embedded_in_its_open_halfspace D nz wh flat normal c tp tz none here hot x reg pos
  have nonneg:closure (A.leaf x)⊆{v:E3|0≤H v}:=closure_minimal (fun v vm=>(show 0<H v from inside vm).le) (isClosed_le continuous_const (continuous_const.inner continuous_id))
  refine ⟨?_,?_⟩
  · apply Subset.antisymm _ (union_subset subset_closure (fun v hv=>base v hv))
    intro v vc
    by_cases h:H v=0
    · exact Or.inr h
    · exact Or.inl (closed ▸ (show v∈closure (A.leaf x)∩{p:E3|0<H p} from ⟨vc,lt_of_le_of_ne (nonneg vc) (Ne.symm h)⟩))
  · intro z z0 C compact
    have miss:z∉X '' C:=by rintro ⟨p,_,rfl⟩; exact (show 0<H p.position from inside p.mem_leaf).ne' z0
    have cc: IsClosed (X '' C):=(compact.image emb.continuous).isClosed
    apply _root_.mem_closure_iff.mpr
    intro V ov zv
    obtain ⟨v,⟨vV,no⟩,vl⟩:=_root_.mem_closure_iff.mp (base z z0) (V∩(X '' C)ᶜ) (ov.inter cc.isOpen_compl) ⟨zv,miss⟩
    let p:IntrinsicSecondaryLeaf A x:=⟨v,vl⟩
    exact ⟨v,vV,p,fun pc=>no ⟨p,pc,rfl⟩,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_positive_actual_secondary_leaf_of_every_concentrating_zoom_without_a_positive_unit_singularity_has_its_entire_basal_plane_as_the_exact_spatial_boundary
