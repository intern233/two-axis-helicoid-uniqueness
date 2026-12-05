import TwoAxisHelicoid.PaperExactAngleCoverageIsUniformOnEachCompactPartOfThePuncturedIdealCircleWithOneExceptionalPointForAllSpatialNeighborhoods
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology
/-- The index threshold works for every angle in a given compact angular set at once. The material witnesses lie on the exact rays in the same original coordinate. -/
theorem connected_original_material_capture_forces_exact_radial_meridian_coverage_uniform_on_every_compact_angular_family_disjoint_from_one_fixed_exception
    {ι P X:Type*}[TopologicalSpace P][TopologicalSpace X](l:Ultrafilter ι)
    (Z:ι→P→X)(F:P→ℂ)(T:Set P)(fc:ContinuousOn F T){r:ℝ}(rp:0<r)(x:X)
    (capture:∀U∈𝓝 x,∃C:ι→Set P,
      (∀ᶠ i in (l:Filter ι),IsPreconnected (C i) ∧ ∀q∈C i,Z i q∈U ∧ q∈T ∧ r<‖F q‖) ∧
      ∀v:ℂ,‖v‖=r→∀V∈𝓝 v,∀ᶠ i in (l:Filter ι),∃q∈C i,F q∈V):
    ∃e:ℂ,‖e‖=r ∧ ∀U∈𝓝 x,∀K:Set ℂ,IsCompact K→(∀z∈K,‖z‖=r)→e∉K→
      ∀ᶠ i in (l:Filter ι),∀u∈K,∃y:P,Z i y∈U ∧ y∈T ∧ ∃t:ℝ,1<t ∧ F y=t • u:=by
  let L:=fun (U:Set X) i=>{p:ℂ|∃y:P,Z i y∈U ∧ y∈T ∧ ∃t:ℝ,1<t ∧ F y=t • p}
  have mono{U V:Set X}(sub:U⊆V)(i:ι):L U i⊆L V i:=by
    rintro _ ⟨y,yU,yT,ray⟩
    exact ⟨y,sub yU,yT,ray⟩
  apply connected_local_angular_capture_gives_eventual_simultaneous_exact_coverage_of_every_compact_set_away_from_one_fixed_meridian l rp x L mono
  intro U Ux
  obtain ⟨C,geo,dense⟩:=capture U Ux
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
  refine ⟨A,?_,full⟩
  filter_upwards [cc,cr,geo] with i c r' geo'
  refine ⟨c,r',?_⟩
  rintro z ⟨q,qC,eq⟩
  obtain ⟨inU,src,lo⟩:=geo'.2 q qC
  exact ⟨q,inU,src,inv _ _ lo eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_original_material_capture_forces_exact_radial_meridian_coverage_uniform_on_every_compact_angular_family_disjoint_from_one_fixed_exception
