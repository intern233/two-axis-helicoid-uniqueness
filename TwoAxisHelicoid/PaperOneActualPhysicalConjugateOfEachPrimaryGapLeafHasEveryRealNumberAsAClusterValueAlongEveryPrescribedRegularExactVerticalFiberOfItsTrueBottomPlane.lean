import TwoAxisHelicoid.PaperTheSamePhysicalConjugateOnAFixedPositiveFirstMergerPrimaryLeafAttainsItsEveryFiniteRegularFloorContactLabelInTheLimitOnEveryPrescribedRegularExactFiber
import TwoAxisHelicoid.PaperForEveryFixedPositivePrimaryLeafOverTheCentralGapOneGenuineGlobalDiskAndOneAnalyticHeightHaveDenseFiniteRegularJointLabelsOnThatExactCentralPlaneWithoutAnyUpperHeightBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff
/-- Every real value is a cluster value of a *single*, genuinely holomorphic physical height conjugate on every prescribed regular fiber of this one positive leaf. Neither the leaf, its disk parameter nor the conjugate depend on the target column or the desired label. -/
theorem FirstMergerRawBlowdown.one_genuine_global_physical_conjugate_of_each_fixed_positive_primary_gap_leaf_has_every_real_number_as_a_cluster_value_on_every_prescribed_regular_exact_bottom_fiber
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n x:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)
    (gap:∀d∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n d):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    let Λ:=D.atlas.leaf x
    ∃(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun v:complexUnitDisk=>Z (v:ℂ)) ∧ range (fun v:complexUnitDisk=>Z (v:ℂ))=Λ ∧
      (∀v∈complexUnitDisk,HarmonicAt Z v ∧ (inner ℝ (fderiv ℝ Z v 1) (fderiv ℝ Z v I)=0 ∧ ‖fderiv ℝ Z v 1‖=‖fderiv ℝ Z v I‖) ∧ Injective (fderiv ℝ Z v)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧ (∀v∈complexUnitDisk,(F v).re=H (Z v) ∧ (F v).im=φ (Z v)) ∧ ContinuousOn φ Λ ∧
      ∀v:ℝ,∀y∉D.P,H y=0→∃q:ℕ→E3,(∀i,q i∈Λ ∧ P (q i)=P y) ∧ Tendsto q atTop (𝓝 y) ∧ Tendsto (φ ∘ q) atTop (𝓝 v):=by
  classical
  intro P H Λ
  obtain ⟨j,Z,F,eq,geo,an,realPart,full⟩:=D.on_every_fixed_nonflat_positive_gap_leaf_one_genuine_global_conformal_disk_and_one_holomorphic_height_have_dense_finite_regular_joint_contacts_on_its_exact_zero_height_plane flat xr xp gap
  let A:complexUnitDisk→E3:=fun w=>Z (w:ℂ)
  have maps:(fun w:RiemannUnitDisk=>Z (w:ℂ))=Subtype.val ∘ j:=funext fun w=>(eq w).symm
  have emb:Topology.IsEmbedding A:=by
    change Topology.IsEmbedding (fun w:RiemannUnitDisk=>Z (w:ℂ))
    rw [maps]
    exact Topology.IsEmbedding.subtypeVal.comp j.isEmbedding
  have ran:range A=Λ:=by
    change range (fun w:RiemannUnitDisk=>Z (w:ℂ))=_
    rw [maps,Set.range_comp,j.surjective.range_eq,image_univ,Subtype.range_val]
  let _ : Nonempty complexUnitDisk:=⟨⟨0,by simp [complexUnitDisk]⟩⟩
  let param:E3→complexUnitDisk:=invFun A
  let φ(y:E3):ℝ:=(F (param y:ℂ)).im
  have right(y:E3)(inLeaf:y∈Λ):A (param y)=y:=invFun_eq (show y∈range A from by rw [ran]; exact inLeaf)
  have cp:Continuous (fun y:Λ=>param y.val):=emb.continuous_iff.mpr (by
    rw [show (A ∘ fun y:Λ=>param y.val)=Subtype.val from funext fun y=>right _ y.property]
    exact continuous_subtype_val)
  have cf:ContinuousOn (Complex.imCLM ∘ F) complexUnitDisk:=Complex.continuous_im.comp_continuousOn an.continuousOn
  have cont:ContinuousOn φ Λ:=continuousOn_iff_continuous_domRestrict.mpr ((continuousOn_iff_continuous_domRestrict.mp cf).comp cp)
  have rep(w:ℂ)(hw:w∈complexUnitDisk):(F w).re=H (Z w) ∧ (F w).im=φ (Z w):=by
    have leg:Z w∈Λ:=ran ▸ mem_range_self (f:=A) (⟨w,hw⟩:complexUnitDisk)
    have id:param (Z w)=⟨w,hw⟩:=emb.injective (right _ leg)
    refine ⟨(realPart w hw).trans (real_inner_comm n (Z w)),?_⟩
    simp only [φ,id]
  let C:=closure ((fun y:E3=>(y,φ y)) '' Λ)
  have reach:=D.every_finite_joint_contact_label_of_one_fixed_physical_leaf_with_the_regular_central_plane_is_revisited_on_every_prescribed_regular_exact_fiber flat xr xp Z F φ emb ran geo an rep
  have dense(b:ℝ)(d:ℝ)(dp:0<d):∃v:ℝ,|v-b|<d ∧ ∃w∉D.P,H w=0 ∧ (w,v)∈C:=by
    obtain ⟨v,dist,w,regW,wh,joint⟩:=full b d dp
    obtain ⟨seq,inside,lim⟩:=mem_closure_iff_seq_limit.mp joint
    choose u hu id using inside
    have cl:Tendsto (fun i=>(Z (u i),F (u i))) atTop (𝓝 (w,(⟨0,v⟩:ℂ))):=lim.congr (fun i=>(id i).symm)
    have cfst:Tendsto (fun i=>Z (u i)) atTop (𝓝 w):=continuous_fst.continuousAt.tendsto.comp cl
    have cim:Tendsto (fun i=>(F (u i)).im) atTop (𝓝 v):=Complex.continuous_im.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp cl)
    refine ⟨v,dist,w,regW.2,?_,?_⟩
    · change inner ℝ n w=0
      rw [real_inner_comm];exact wh
    · apply mem_closure_of_tendsto (cfst.prodMk_nhds cim)
      exact .of_forall fun i=>⟨Z (u i),ran ▸ mem_range_self (f:=A) (⟨u i,hu i⟩:complexUnitDisk),Prod.ext rfl (rep _ (hu i)).2.symm⟩
  refine ⟨Z,F,φ,emb,ran,geo,an,rep,cont,?_⟩
  intro v y yr zero
  let B:Set ℝ:={b:ℝ|(y,b)∈C}
  have closed:IsClosed B:=isClosed_closure.preimage (continuous_const.prodMk continuous_id)
  have mem:v∈B:=by
    rw [←closed.closure_eq]
    rw [Metric.mem_closure_iff]
    intro d dp
    obtain ⟨b,bd,seen⟩:=dense v d dp
    obtain ⟨q,qm,qc,qf⟩:=reach b seen y yr zero
    refine ⟨b,?_,?_⟩
    · exact mem_closure_of_tendsto (qc.prodMk_nhds qf) (.of_forall fun i=>mem_image_of_mem _ (qm i).1)
    · simpa only [Real.dist_eq,abs_sub_comm] using bd
  exact reach v ⟨y,yr,zero,mem⟩ y yr zero
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.one_genuine_global_physical_conjugate_of_each_fixed_positive_primary_gap_leaf_has_every_real_number_as_a_cluster_value_on_every_prescribed_regular_exact_bottom_fiber
