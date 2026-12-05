import TwoAxisHelicoid.PaperAConnectedSequenceOfMaterialAngleImagesApproachingEveryPointOfARoundCircleCanMissAtMostOneExactRadialMeridianOnTheSameUltrafilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology
/-- The exceptional ideal angle is independent of the spatial neighborhood. Each good ray is specified exactly in the original unscaled annular coordinate. -/
theorem all_but_one_exact_source_meridian_hits_every_spatial_neighborhood_of_a_point_with_connected_full_angular_capture
    {ι P X:Type*}[TopologicalSpace P][TopologicalSpace X](l:Ultrafilter ι)
    (Z:ι→P→X)(F:P→ℂ)(T:Set P)(fc:ContinuousOn F T){r:ℝ}(rp:0<r)(x:X)
    (capture:∀U∈𝓝 x,∃C:ι→Set P,
      (∀ᶠ i in (l:Filter ι),IsPreconnected (C i) ∧ ∀q∈C i,Z i q∈U ∧ q∈T ∧ r<‖F q‖) ∧
      ∀v:ℂ,‖v‖=r→∀V∈𝓝 v,∀ᶠ i in (l:Filter ι),∃q∈C i,F q∈V):
    ∃e:ℂ,‖e‖=r ∧ ∀p:ℂ,‖p‖=r→p≠e→∀U∈𝓝 x,∀ᶠ i in (l:Filter ι),
      ∃y:P,Z i y∈U ∧ y∈T ∧ ∃t:ℝ,1<t ∧ F y=t • p:=by
  classical
  let Hits:=fun (p:ℂ) (U:Set X) i=>∃y:P,Z i y∈U ∧ y∈T ∧ ∃t:ℝ,1<t ∧ F y=t • p
  let Good:=fun p:ℂ=>∀U∈𝓝 x,∀ᶠ i in (l:Filter ι),Hits p U i
  by_cases good:∀p:ℂ,‖p‖=r→Good p
  · refine ⟨(r:ℂ),by rw [Complex.norm_real,Real.norm_of_nonneg rp.le],fun p pn _=>good p pn⟩
  push Not at good
  obtain ⟨e,en,bad⟩:=good
  obtain ⟨W,Ww,miss⟩:∃W∈𝓝 x,¬∀ᶠ i in (l:Filter ι),Hits e W i:=by
    by_contra fail
    apply bad
    intro W hw
    by_contra no
    exact fail ⟨W,hw,no⟩
  refine ⟨e,en,?_⟩
  intro p pn diff U Ux
  obtain ⟨C,geo,dense⟩:=capture (U∩W) (inter_mem Ux Ww)
  let ang:=fun v:ℂ=>(r/‖v‖) • v
  let A:=fun i=>(ang ∘ F) '' C i
  have cont(v:ℂ)(nv:v≠0):ContinuousAt ang v:=(continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr nv)).smul continuousAt_id
  have fix(v:ℂ)(hz:‖v‖=r):ang v=v:=by dsimp only [ang];rw [hz,div_self rp.ne',one_smul]
  have rad(v:ℂ)(pos:0<‖v‖):‖ang v‖=r:=by dsimp only [ang]; rw [norm_smul,Real.norm_of_nonneg (div_nonneg rp.le pos.le),div_mul_cancel₀ _ pos.ne']
  have inv(v:ℂ)(e':ℂ)(pos:r<‖v‖)(eq:ang v=e'):∃t:ℝ,1<t ∧ v=t • e':=by
    refine ⟨‖v‖/r,(one_lt_div rp).mpr pos,?_⟩
    rw [←eq,show ang v=(r/‖v‖) • v from rfl,smul_smul,div_mul_div_cancel₀ rp.ne',div_self (rp.trans pos).ne',one_smul]
  have cc:∀ᶠ i in (l:Filter ι),IsPreconnected (A i):=by
    filter_upwards [geo] with i data
    have incl:C i⊆T:=fun y hy=>(data.2 y hy).2.1
    exact data.1.image _ (fun y hy=>(cont _ (norm_pos_iff.mp (rp.trans (data.2 y hy).2.2))).comp_continuousWithinAt ((fc.mono incl) y hy))
  have cr:∀ᶠ i in (l:Filter ι),∀z∈A i,‖z‖=r:=by
    filter_upwards [geo] with i info _ z
    obtain ⟨q,inC,rfl⟩:=z
    exact rad _ (rp.trans (info.2 q inC).2.2)
  have full(v:ℂ)(vn:‖v‖=r)(V:Set ℂ)(Vv:V∈𝓝 v):∀ᶠ i in (l:Filter ι),((A i)∩V).Nonempty:=by
    have cv:=cont v (norm_pos_iff.mp (rp.trans_eq vn.symm))
    filter_upwards [dense v vn (ang ⁻¹' V) (cv.preimage_mem_nhds (by simpa only [fix v vn] using Vv))] with i ⟨q,qm,hit⟩
    exact ⟨_,⟨q,qm,rfl⟩,hit⟩
  have no:∀ᶠ i in (l:Filter ι),e∉A i:=by
    filter_upwards [Ultrafilter.eventually_not.mpr miss,geo] with i no data ⟨q,qc,eq⟩
    obtain ⟨location,src,lo⟩:=data.2 q qc
    exact no ⟨q,location.2,src,inv _ _ lo eq⟩
  filter_upwards [geo,every_exact_point_except_a_missing_one_is_eventually_in_each_connected_asymptotically_full_circle_image rp cc cr full pn en diff no] with i geo ⟨q,qc,eq⟩
  obtain ⟨location,src,lo⟩:=geo.2 q qc
  exact ⟨q,location.1,src,inv _ _ lo eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_but_one_exact_source_meridian_hits_every_spatial_neighborhood_of_a_point_with_connected_full_angular_capture
