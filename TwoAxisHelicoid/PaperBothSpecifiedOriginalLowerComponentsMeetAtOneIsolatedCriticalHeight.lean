import TwoAxisHelicoid.PaperAttachmentAtFirstMergerForcesPhysicalRadialCriticality
import TwoAxisHelicoid.PaperSpinRegularFiberCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)

/-- At an actual attachment the exhaustion has neither a regular chart nor
a local minimum. Both facts are intrinsic to the true component geometry. -/
theorem actual_lower_component_attachment_is_nonminimum_critical
    {Y:Type}[TopologicalSpace Y][ChartedSpace ℂ Y][IsManifold 𝓘(ℂ) ω Y]
    (f:Y→ℝ)(sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)(p o:Y){c:ℝ}(atc:f o=c)
    (inside:o∈closure (connectedComponentIn {z|f z<c} p))
    (outside:o∈closure ({z|f z≤c}\closure (connectedComponentIn {z|f z<c} p))):
    ¬spinSurfaceRegularAt f o ∧ ¬IsLocalMin f o:=by
  constructor
  · intro regular
    obtain ⟨e,oe,first,_⟩:=spin_regular_fiber_coordinates (r:=c) sf regular
    exact first_merger_attachment_excludes_regular_cut_chart f p o c inside outside e oe
      (fun z zs=>by rw [first z zs,sub_lt_zero]) (fun z zs low=>by rw [first z zs,sub_nonpos];exact low)
  · intro minimum
    obtain ⟨z,there,high⟩:=((mem_closure_iff_frequently.mp inside).and_eventually minimum).exists
    exact (show f z<c from connectedComponentIn_subset _ p there).not_ge (atc ▸ high)

/-- If the nonminimum critical heights on the crossing band are distinct,
the same actual material mark is reached by *both specified* open lower
components at the exact first height. -/
theorem separated_material_endpoints_at_one_simple_height_share_a_true_attachment
    {Y:Type}[TopologicalSpace Y][T4Space Y][ChartedSpace ℂ Y][IsManifold 𝓘(ℂ) ω Y]
    [LocallyPathConnectedSpace Y][PathConnectedSpace Y]
    (f:Y→ℝ)(sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)(compact:∀r:ℝ,IsCompact {z|f z≤r})(p q:Y){A B:ℝ}
    (pa:f p<A)(qa:f q<A)(apart:q∉connectedComponentIn {z|f z<A} p)(joins:q∈connectedComponentIn {z|f z<B} p)
    (separate:Set.InjOn f ((f ⁻¹' Icc A B)∩{w|¬spinSurfaceRegularAt f w ∧ ¬IsLocalMin f w})):
    ∃c:ℝ, A≤c ∧ c<B ∧ (∀r:ℝ,q∈connectedComponentIn {z|f z<r} p ↔ c<r) ∧ q∈connectedComponentIn {z|f z≤c} p ∧
      ∃o:Y,f o=c ∧ (¬spinSurfaceRegularAt f o ∧ ¬IsLocalMin f o) ∧
        o∈closure (connectedComponentIn {z|f z<c} p) ∧ o∈closure (connectedComponentIn {z|f z<c} q) ∧
        o∈closure ({z|f z≤c}\closure (connectedComponentIn {z|f z<c} p)):=by
  have rev {U:Set Y}{x y:Y}(mem:y∈connectedComponentIn U x):x∈connectedComponentIn U y:=by
    rw [←connectedComponentIn_eq mem]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y,mem⟩)
  obtain ⟨c,ac,cut,closed,o,fc,inner,outer⟩:=original_first_reconnection_radius_has_actual_attachment_point f
    sf.continuous compact p q pa qa apart
  obtain ⟨d,_,other,_,v,fv,vi,vo⟩:=original_first_reconnection_radius_has_actual_attachment_point f
    sf.continuous compact q p qa pa (fun hit=>apart (rev hit))
  have same:d=c:=by
    apply le_antisymm
    · by_contra! cd
      exact (lt_irrefl d) ((other d).mp (rev ((cut d).mpr cd)))
    · by_contra! dc
      exact (lt_irrefl c) ((cut c).mp (rev ((other c).mpr dc)))
  rw [same] at fv vi vo
  have cb: c<B:=(cut B).mp joins
  have h:=actual_lower_component_attachment_is_nonminimum_critical f sf p o fc inner outer
  have hv:=actual_lower_component_attachment_is_nonminimum_critical f sf q v fv vi vo
  have oc:o∈f ⁻¹' Icc A B:=by change A≤f o ∧ f o≤B;rw [fc];exact ⟨ac,cb.le⟩
  have vc:v∈f ⁻¹' Icc A B:=by change A≤f v ∧ f v≤B;rw [fv];exact ⟨ac,cb.le⟩
  have eq:o=v:=separate ⟨oc,h⟩ ⟨vc,hv⟩ (fc.trans fv.symm)
  exact ⟨c,ac,cb,cut,closed,o,fc,h,inner,eq ▸ vi,outer⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_lower_component_attachment_is_nonminimum_critical
#print axioms TwoAxisHelicoid.Paper.separated_material_endpoints_at_one_simple_height_share_a_true_attachment
