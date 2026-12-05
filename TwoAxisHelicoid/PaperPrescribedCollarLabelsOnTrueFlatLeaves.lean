import TwoAxisHelicoid.PaperGenuineFlatPlanesOfMarkedSupports
import TwoAxisHelicoid.PaperPrescribedCollarCommonCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped ENNReal Manifold ContDiff
/-- Each labelled plane of the given original circular end is an actual
flat blowdown plane, tangent to the regular atlas everywhere off the raw
singular set. The same geometric central plane carries all labels. -/
theorem prescribed_end_collar_angles_have_true_flat_blowdown_planes
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (j:s.carrier≃ₜM) (jp:∀q,(j q).val=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ) {r R:ℝ} (rp:0<r) (rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ) (atR:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shr:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (origin:(0:E3)∈P)
    (blowup:∀x∈P,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃n:E3,‖n‖=1 ∧ IsFlatBlowdownPlane A n 0 ∧ ∀u:ℂ,‖u‖=r→
      let C:Set E3:={x|∀V∈𝓝 u,x∈areaConcentrationSet (s.rescaledAreaFrom {q|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ)}
      ∃J:Set ℝ,IsClosed J ∧ 0∈J ∧ C={y:E3|inner ℝ n y∈J} ∧ ∀t∈J,IsFlatBlowdownPlane A n t:=by
  let _:=S
  have each:=prescribed_collar_every_ideal_point_has_spatial_concentration_on_every_sphere s hs normal hS j jp d rp rr atlas target cofinal
  let T:=fun V:Set ℂ=>{q:s.carrier|j q∈d.source ∧ d (j q)∈V}
  let C:=fun u:ℂ=>{x:E3|∀V∈𝓝 u,x∈areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ)}
  let W:=fun p:s.carrier=>N (coordinateToEuclidean (s.position p))
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have total(x:E3)(u:ℂ)(c:x∈C u):x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ):=by
    have m:x∈areaConcentrationSet (s.rescaledAreaFrom univ a) (l:Filter ℕ):=s.concentrationFrom_mono a l (subset_univ (T univ)) (c univ univ_mem)
    have eq:s.rescaledAreaFrom univ a=s.rescaledPhysicalArea a:=by
      funext i U
      simp [PaperSurface.rescaledAreaFrom,PaperSurface.rescaledPhysicalArea]
    rwa [eq] at m
  have dbl(u:ℂ)(x:E3)(cx:x∈C u)(off:x∉P):HasDoubleNormalSheets s W a l P L x:=
    A.concentration_regular_implies_double_sheets nc un orth finer regular hits
      ⟨actual_concentration_point_mem_limit finer outside (total x u cx),off⟩ (total x u cx)
  let I:={u:ℂ//‖u‖=r}
  let u₀:I:=⟨(r:ℂ),by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]⟩
  have cl(u:I):IsClosed (C u):=by
    have eq:C u=⋂V:Set ℂ,⋂(_h:V∈𝓝 (u:ℂ)),areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ):=by
      ext y;simp [C]
    rw [eq];exact isClosed_iInter fun V=>isClosed_iInter fun _=>areaConcentrationSet_closed _ _
  obtain ⟨n,unit,fp,all⟩:=flat_atlas_planes_for_closed_marked_supports nc un orth a shr finer A blowup regular hits outside u₀
    (fun u:I=>C u) cl
    (fun u p=>original_ideal_angular_concentration_two_plane_maximum_principle s hs j jp normal hS d atlas core target atR A.positive (shr.mono_left finer) u p)
    (fun u ρ hp=>by obtain ⟨x,hn,hc⟩:=each u u.property A.positive l (shr.mono_left finer) ρ hp;exact ⟨x,hc,hn⟩)
    (fun u=>dbl u)
    (fun u x cx ns=>actual_collar_angular_mass_saturates_entire_regular_leaf s hs j jp normal hS d atlas core rp target atR finer
      (shr.mono_left finer) A origin regular hits outside u (dbl u x cx ns).1 cx)
  exact ⟨n,unit,fp,fun u hu=>all ⟨u,hu⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.prescribed_end_collar_angles_have_true_flat_blowdown_planes
