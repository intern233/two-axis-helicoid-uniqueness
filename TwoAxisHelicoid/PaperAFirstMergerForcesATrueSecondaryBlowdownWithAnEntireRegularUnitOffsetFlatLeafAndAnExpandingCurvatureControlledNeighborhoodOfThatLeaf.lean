import TwoAxisHelicoid.PaperAnyOrdinarySequenceOfShallowNormalProjectionBarriersControlsAllMaterialCurvatureAlongAWholeAffinePlaneWithUniformRelativeThickness
import TwoAxisHelicoid.PaperAnyActualHarmonicLimitPatchThroughTheMarkedCenterOfOneUniformlyShallowAnalyticMaterialSectionHasConstantHeightOnAGenuineSubdisk
import TwoAxisHelicoid.PaperAConstantAffineSubdiskOfAnyActualMaterialLimitPatchExtendsToTheEntireRegularLeafAtItsMarkedCenter
import TwoAxisHelicoid.PaperCenteredLimitPatchAlong
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Every putative first merger forces a secondary unmarked blowdown on an
intermediate scale with a genuine singularity-free plane at signed unit height.
All original sheets obey the curvature bound in a relative neighborhood of
every point of that plane. The points on its normal axis are exact original
samples. The parent plane specifies the secondary plane's normal. -/
theorem FirstMergerRawBlowdown.a_genuine_intermediate_secondary_blowdown_has_a_regular_parallel_unit_offset_leaf
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(j:ℕ→ℕ)(b:ℕ→ℝ)(l:Ultrafilter ℕ)(S L:Set E3)(A:BlowdownRegularAtlas s b l S L)
      (σ ε:ℝ)(p:ℕ→s.carrier),Tendsto j atTop atTop ∧ Tendsto b atTop (𝓝 0) ∧
      Tendsto (fun i=>a (j i)/b i) atTop (𝓝 0) ∧ (l:Filter ℕ)≤atTop ∧ (σ=1 ∨ σ= -1) ∧
      0<ε ∧ ε≤1 ∧ (∀i,b i • X (p i)=σ • m) ∧ (0:E3)∈S ∧
      IsFlatBlowdownPlane A m σ ∧ IsFlatBlowdownPlane A m 0 ∧
      (∀y:E3,inner ℝ y m=σ→y∈L\S) ∧
      ∀y:E3,inner ℝ y m=σ→∀r:ℝ,0<r→12*r<‖y‖→
        Disjoint S (ball y (ε*r/4)) ∧ ∀ᶠ i in atTop,∀q:s.carrier,dist (b i • X q) y<ε*r/4→
          surfaceCurvatureScale (fun w=>b i • s.position w) q≤1/r:=by
  intro X
  obtain ⟨j,b,σ,ψ,jlim,bp,sg,bz,ratio,anchor,bar⟩:=D.an_ordinary_intermediate_sequence_has_coherent_shallow_analytic_material_barriers_on_all_disks flat
  obtain ⟨k,S,L,l,inc,_,_,zero,_,fine,blow,reg,hits,off,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s b bp bz
  let d:=b ∘ k
  let p:=fun i=>ψ (k i) 0
  let x:=σ • m
  have sh:=bz.comp inc.tendsto_atTop
  have eq(i:ℕ):d i • X (p i)=x:=anchor _
  have cv:Tendsto (fun i=>d i • X (p i)) atTop (𝓝 x):=tendsto_const_nhds.congr (fun i=>(eq i).symm)
  have level:inner ℝ x m=σ:=by simp [x,real_inner_smul_left,flat.1]
  have sn:σ≠0:=by rcases sg with h|h <;> rw [h] <;> norm_num
  have remove(y:E3)(hy:inner ℝ y m=σ):0<‖y‖:=norm_pos_iff.mpr (fun yz=>by subst y;exact sn (hy.symm.trans (inner_zero_left m)))
  obtain ⟨ε,ep,el,wins⟩:=one_sequence_of_actual_analytic_barriers_gives_uniform_relative_curvature_windows_everywhere_on_its_offset_plane s flat.1 bp bz
    (ψ:=ψ) (σ:=σ) (fun K kp η hp=>(bar K kp η hp).mono fun i row=>⟨row.1,row.2.1,row.2.2.1⟩)
  have window(y:E3)(lev:inner ℝ y m=σ)(r:ℝ)(rp:0<r)(small:12*r<‖y‖):
      Disjoint S (ball y (ε*r/4)) ∧ ∀ᶠ i in atTop,∀q:s.carrier,dist (d i • X q) y<ε*r/4→
        surfaceCurvatureScale (fun w=>d i • s.position w) q≤1/r:=by
    have bound:=inc.tendsto_atTop.eventually (wins y lev r rp small)
    refine ⟨Set.disjoint_left.mpr ?_,bound⟩
    intro v vs near
    obtain ⟨i,⟨⟨q,hit,big⟩,all⟩⟩:=((blow v vs _ (isOpen_ball.mem_nhds near) (1/r)).and bound).exists
    exact big.not_ge (all q hit)
  have avoids(y:E3)(lev:inner ℝ y m=σ):y∉S:=by
    have live:=remove y lev
    have w:=window y lev (‖y‖/24) (by positivity) (by linarith)
    exact fun sy=>Set.disjoint_left.mp w.1 sy (mem_ball_self (by positivity))
  have xl:x∈L:=by
    by_contra miss
    obtain ⟨V,hv,avoid⟩:=off x miss
    obtain ⟨i,⟨yes,no⟩⟩:=((cv.eventually hv).and avoid).exists
    exact no _ yes
  have xr:x∈L\S:=⟨xl,avoids x level⟩
  obtain ⟨V,hv,C,bounded⟩:=reg x xr.2
  obtain ⟨χ,H,base,h0,an,ha,jets,df,values,ds⟩:=paper_regular_centered_limit_patch_along s l fine d A.positive p cv hv C bounded off
  let Q:ActualRegularLimitPatch s d l L x:=⟨χ,H,h0,an,ha,(fun z hz=>(jets z hz).1),(fun z hz=>(jets z hz).2.1),(fun z hz=>(jets z hz).2.2),df,values,ds⟩
  obtain ⟨t,tp,_,planePatch⟩:=Q.an_actual_patch_anchored_on_one_shallow_graph_has_an_affine_subdisk flat.1 A.positive
    (fun i=>ψ (k i)) (fine base) (by
      intro η hp
      filter_upwards [fine (inc.tendsto_atTop.eventually (bar 2 (by norm_num) η hp))] with i row
      exact ⟨row.1,row.2.1,row.2.2.1⟩)
  have entire:=A.a_constant_height_subdisk_in_any_genuine_patch_pins_the_entire_leaf xr Q tp planePatch
  have empty:S∩{y:E3|inner ℝ y m=σ}=∅:=eq_empty_iff_forall_notMem.mpr fun y h=>avoids y h.2 h.1
  have actual:=an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane s fine A blow reg hits off xr flat.1 entire (empty ▸ countable_empty)
  obtain ⟨n,central,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sh A blow reg hits off
  have basePlane:IsFlatBlowdownPlane A m 0:=by
    rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s d sh fine A blow reg hits off actual central with same|opposite
    · rw [same];exact central
    · rw [opposite];simpa only [neg_zero] using flat_plane_neg_normal A central
  exact ⟨j ∘ k,d,l,S,L,A,σ,ε,p,jlim.comp inc.tendsto_atTop,sh,ratio.comp inc.tendsto_atTop,fine,sg,ep,el,eq,zero,actual,basePlane,fun y lev=>⟨actual.2.1 lev,avoids y lev⟩,window⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.a_genuine_intermediate_secondary_blowdown_has_a_regular_parallel_unit_offset_leaf
