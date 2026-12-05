import TwoAxisHelicoid.PaperAnyTwoOriginalRadialRectanglesWithTheSamePhysicalProjectionAndInnerRowAgreeOnTheirCommonRadiiWheneverOneIsARegularProjectionSheet

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology

/-- The true graph on the infinite half-cylinder agrees with *every* finite
continuation having the same initial material row. Its properness follows
from the actual projected radius, and is independent of slope estimates. -/
theorem compatible_true_material_windows_on_all_radii_with_exact_polar_projection_and_a_common_start_glue_to_one_proper_closed_embedded_infinite_rectangle
    {M T:Type*}[TopologicalSpace M][T2Space M][TopologicalSpace T][CompactSpace T]
    (Q:M→ℂ)(qc:Continuous Q)(ray:T→ℂ)(unit:∀y,‖ray y‖=1)
    (base:T→M)(windows:ℕ→C(ℝ×T,M))(start:∀j y,windows j (1,y)=base y)
    (law:∀(j:ℕ)(r:ℝ),r∈Icc (1:ℝ) ((j:ℝ)+2)→∀y,
      Q (windows j (r,y))=r • ray y ∧ windows j (r,y)∈OriginalProjectionChartRegion Q)
    (inj:∀j:ℕ,Injective (fun z:Icc (1:ℝ) ((j:ℝ)+2) × T=>windows j (z.1.val,z.2))):
    ∃F:C(Ici (1:ℝ) × T,M),IsClosedEmbedding F ∧ IsProperMap F ∧
      ∀(j:ℕ)(r:Ici (1:ℝ)),r.val≤(j:ℝ)+2→∀y,F (r,y)=windows j (r.val,y):=by
  have same(i j:ℕ)(r:ℝ)(lo:1≤r)(hi:r≤(i:ℝ)+2)(hj:r≤(j:ℝ)+2)(y:T):
      windows i (r,y)=windows j (r,y):=by
    apply original_radial_graphs_with_the_same_inner_material_row_and_the_same_true_projection_agree_on_the_entire_common_radial_window (P:=Q) (R:=(i:ℝ)+2) (S:=(j:ℝ)+2) (windows i) (windows j) (windows j).continuous.continuousOn (fun y=>(start i y).trans (start j y).symm) _ r ⟨lo,le_min hi hj⟩ y
    intro c hc z
    have first:=law i c ⟨hc.1,hc.2.trans (min_le_left _ _)⟩ z
    have other:=law j c ⟨hc.1,hc.2.trans (min_le_right _ _)⟩ z
    exact ⟨first.1.trans other.1.symm,first.2⟩
  let D:=Ici (1:ℝ) × T
  let r:=fun z:D=>z.1.val
  have rc:Continuous r:=continuous_subtype_val.comp continuous_fst
  let f:=fun z:D=>windows ⌈r z⌉₊ (r z,z.2)
  have agree(j:ℕ)(z:D)(hj:r z≤(j:ℝ)+2):f z=windows j (r z,z.2):=
    same ⌈r z⌉₊ j (r z) z.1.property (by linarith only [Nat.le_ceil (r z)]) hj z.2
  have fc:Continuous f:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    let j:=⌈r z⌉₊
    have lt:r z<(j:ℝ)+2:=by dsimp [j];linarith only [Nat.le_ceil (r z)]
    apply ((windows j).continuous.comp (rc.prodMk continuous_snd)).continuousAt.congr
    filter_upwards [(isOpen_lt rc continuous_const).mem_nhds lt] with w h
    exact (agree j w (le_of_lt h)).symm
  have radius(z:D):‖Q (f z)‖=r z:=by
    let j:=⌈r z⌉₊
    have top:r z≤(j:ℝ)+2:=by dsimp [j];linarith only [Nat.le_ceil (r z)]
    rw [agree j z top,(law j _ ⟨z.1.property,top⟩ z.2).1,norm_smul,Real.norm_of_nonneg (zero_le_one.trans z.1.property),unit,mul_one]
  have proper:IsProperMap f:=by
    apply isProperMap_of_comp_of_t2 fc qc.norm
    have eq:(fun q:M=>‖Q q‖) ∘ f=r:=funext radius
    rw [eq]
    exact (isClosed_Ici (a:=(1:ℝ))).isClosedEmbedding_subtypeVal.isProperMap.comp isProperMap_fst_of_compactSpace
  have injection:Injective f:=by
    rintro ⟨r₁,y⟩ ⟨r₂,z⟩ eq
    have rr:r₁.val=r₂.val:=(radius (r₁,y)).symm.trans ((congrArg (fun q:M=>‖Q q‖) eq).trans (radius (r₂,z)))
    have e:r₁=r₂:=Subtype.ext rr
    subst r₂
    let j:=⌈r₁.val⌉₊
    have top:r₁.val≤(j:ℝ)+2:=by dsimp [j];linarith only [Nat.le_ceil r₁.val]
    let a:Icc (1:ℝ) ((j:ℝ)+2):=⟨r₁.val,r₁.property,top⟩
    have h:windows j (a.val,y)=windows j (a.val,z):=(agree j (r₁,y) top).symm.trans (eq.trans (agree j (r₁,z) top))
    have pair:(a,y)=(a,z):=inj j h
    have yz:y=z:=congrArg (fun w:Icc (1:ℝ) ((j:ℝ)+2) × T=>w.2) pair
    exact Prod.ext rfl yz
  exact ⟨⟨f,fc⟩,IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr ⟨fc,injection,proper.isClosedMap⟩,proper,fun j x bounded y=>agree j (x,y) bounded⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compatible_true_material_windows_on_all_radii_with_exact_polar_projection_and_a_common_start_glue_to_one_proper_closed_embedded_infinite_rectangle
