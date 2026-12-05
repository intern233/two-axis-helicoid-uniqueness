import TwoAxisHelicoid.PaperGenuineCenteredLimitDisksWhoseCompactRimsAvoidOnePreconnectedPieceOfAnotherDiskCoverThatEntirePieceOnceTheyMeetItsInterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- The graph family may use different analytic parameters in the two
real disks. Equality at one common value propagates by their spatial
germs and a single locally injective projection. -/
theorem two_continuous_families_on_any_preconnected_domain_drawn_from_genuine_centered_disks_with_a_common_projection_agree_everywhere_after_one_contact
    {T E:Type*}[TopologicalSpace T][PreconnectedSpace T]{s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}
    (bp:∀i,0<b i)(Q G:CenteredOriginalLimitDisk s q b l)(P:E3→E)(f g:T→ℂ)(cf:Continuous f)(cg:Continuous g)
    {V:Set ℂ}(op:IsOpen V)(sub:V⊆ball 0 Q.radius)(left:∀t,f t∈V)(right:∀t,g t∈ball 0 G.radius)
    (inj:InjOn (P ∘ coordinateToEuclidean ∘ Q.position) V):
    let X:=coordinateToEuclidean ∘ Q.position
    let Y:=coordinateToEuclidean ∘ G.position
    (∀t,P (X (f t))=P (Y (g t))) → ∀t:T,X (f t)=Y (g t) → ∀v:T,X (f v)=Y (g v) := by
  intro X Y proj t meet
  let A: Set T:={v|X (f v)=Y (g v)}
  have cx:Continuous (X ∘ f):=continuous_iff_continuousAt.mpr (fun v=>coordinateToEuclidean.continuous.continuousAt.comp ((Q.analytic _ (sub (left v))).continuousAt.comp cf.continuousAt))
  have cy:Continuous (Y ∘ g):=continuous_iff_continuousAt.mpr (fun v=>coordinateToEuclidean.continuous.continuousAt.comp ((G.analytic _ (right v)).continuousAt.comp cg.continuousAt))
  have cl:IsClosed A:=isClosed_eq cx cy
  have oa:IsOpen A:=by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have eq:Q.position (f v)=G.position (g v):=surfaceCartesianEquiv.symm.injective (show X (f v)=Y (g v) from hv)
    have germs:=Q.equal_spatial_germs bp G (sub (left v)) (right v) eq
    have same:Filter.map X (𝓝 (f v))=Filter.map Y (𝓝 (g v)):=by
      simpa only [Filter.map_map,comp_def,X,Y] using congrArg (Filter.map coordinateToEuclidean) germs
    have im:X '' V∈Filter.map X (𝓝 (f v)):=by
      change X ⁻¹' (X '' V)∈𝓝 (f v)
      exact Filter.mem_of_superset (op.mem_nhds (left v)) (fun z hz=>⟨z,hz,rfl⟩)
    rw [same] at im
    filter_upwards [cg.continuousAt.tendsto.eventually im] with w ⟨z,iz,eqz⟩
    have val:f w=z:=inj (left w) iz ((proj w).trans (congrArg P eqz).symm)
    exact (congrArg X val).trans eqz
  have all:A=univ:=(show IsClopen A from ⟨cl,oa⟩).eq_univ ⟨t,meet⟩
  intro v
  exact show v∈A from all ▸ mem_univ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_continuous_families_on_any_preconnected_domain_drawn_from_genuine_centered_disks_with_a_common_projection_agree_everywhere_after_one_contact
