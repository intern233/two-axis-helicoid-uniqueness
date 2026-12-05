import TwoAxisHelicoid.PaperActualSinglePatchLinearHeightRegularPointsMeetOnlyOneNearbyMaterialComponent
import TwoAxisHelicoid.PaperCompactParameterWindowsWithOneMaterialLabelLocallyHaveUniformlyBoundedTotalCount
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- On a compact regular parameter band of a genuine limit patch,
the original, unscaled physical level has uniformly finitely many
global connected components meeting that band. -/
theorem ActualRegularLimitPatch.compact_regular_height_windows_bound_the_count_of_original_physical_components
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}
    (Q:ActualRegularLimitPatch s a l L x)(positive:∀i,0<a i)(P:(Fin 3→ℝ)→L[ℝ]ℝ)
    {Z:Type*}[TopologicalSpace Z](e:s.carrier→Z)(ce:Continuous e)(h:Z→ℝ)(c:ℝ)
    (height:∀p,h (e p)=P (s.position p))(K:Set ℂ)(ck:IsCompact K)
    (inside:K⊆ball 0 (1/4096:ℝ))(regular:∀z∈K,fderiv ℝ (P ∘ Q.position) z≠0):
    let T:={p:Z|h p=c}
    ∃n:ℕ,∀ᶠ i in (l:Filter ℕ),
      let seen:=connectedComponent '' {p:T|∃z∈K,p.val=e (Q.parameter i z)}
      seen.Finite ∧ seen.ncard≤n:=by
  classical
  intro T
  let U:=ball (0:ℂ) (1/4096:ℝ)
  let F:=fun i z=>P (a i • s.position (Q.parameter i z))
  let hit:=fun i (b:Set T) z=>∃p:T,p.val=e (Q.parameter i z) ∧ connectedComponent p=b
  have pow(i:ℕ)(w:ℂ):F i w=a i*h (e (Q.parameter i w)):=by rw [height];exact map_smul _ _ _
  have cont(i:ℕ):ContinuousOn (e ∘ Q.parameter i) U:=by
    apply ce.comp_continuousOn
    let A:=fun p:s.carrier=>a i • s.position p
    have emb:IsClosedEmbedding A:=(Homeomorph.smulOfNeZero (a i) (positive i).ne').isClosedEmbedding.comp s.closedEmbedding
    apply emb.isEmbedding.isInducing.continuousOn_iff.mpr
    exact fun w hw=>(Q.differentiable i w hw).continuousAt.continuousWithinAt
  obtain ⟨n,bound⟩:=compact_single_label_neighborhoods_uniformly_bound_the_number_of_material_labels (l:Filter ℕ) K ck hit (by
    intro z zk
    obtain ⟨r,rp,sub,good⟩:=Q.regular_linear_height_points_uniformly_meet_only_one_actual_parameter_level_component P z (inside zk) (regular z zk)
    refine ⟨ball z r,isOpen_ball,mem_ball_self rp,?_⟩
    filter_upwards [good] with i gi u hu v hv b d ub vd
    obtain ⟨p,ep,rfl⟩:=ub
    obtain ⟨q,eq,rfl⟩:=vd
    have fp:F i u=a i*c:=by rw [pow,←ep];exact congrArg (a i*·) p.property
    have fq:F i v=a i*c:=by rw [pow,←eq];exact congrArg (a i*·) q.property
    let V:={w:ℂ|w∈U ∧ F i w=F i u}
    have uc:u∈V:=⟨sub hu,rfl⟩
    have cmp:v∈connectedComponentIn V u:=gi u hu v hv (fq.trans fp.symm)
    rw [connectedComponentIn_eq_image uc] at cmp
    obtain ⟨w,wc,wv⟩:=cmp
    let g:V→T:=fun y=>⟨e (Q.parameter i y),by
      apply mul_left_cancel₀ (positive i).ne'
      exact (pow i y).symm.trans (y.property.2.trans fp)⟩
    have cg:Continuous g:=Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp ((cont i).mono (show V⊆U from fun _ hw=>hw.1))) _
    have pp:g ⟨u,uc⟩=p:=Subtype.ext ep.symm
    have qq:g w=q:=by apply Subtype.ext;change e (Q.parameter i w.val)=q.val;rw [wv,eq]
    exact pp ▸ qq ▸ connectedComponent_eq (cg.mapsTo_connectedComponent ⟨u,uc⟩ wc))
  refine ⟨n,?_⟩
  filter_upwards [bound] with i hi
  have exactSet:connectedComponent '' {p:T|∃z∈K,p.val=e (Q.parameter i z)}={b:Set T|∃z∈K,hit i b z}:=by
    ext b
    constructor
    · rintro ⟨p,⟨z,zk,eq⟩,rfl⟩;exact ⟨z,zk,p,eq,rfl⟩
    · rintro ⟨z,zk,p,eq,rfl⟩;exact ⟨p,⟨z,zk,eq⟩,rfl⟩
  simpa only [exactSet] using hi
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularLimitPatch.compact_regular_height_windows_bound_the_count_of_original_physical_components
