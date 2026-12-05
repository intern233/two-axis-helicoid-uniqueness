import TwoAxisHelicoid.PaperRawJointIdealPointAreaConcentration
import TwoAxisHelicoid.PaperNonfillableOriginalSingularOrigin
import TwoAxisHelicoid.PaperActualIdealAreaSaturatesLeaf
import TwoAxisHelicoid.PaperClosedPlanarPartOfMarkedSupport
import TwoAxisHelicoid.PaperRawDoublePlaneLamination
import TwoAxisHelicoid.PaperDoubleSheetsAtConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
/-- In a genuine blowdown with arbitrary singular set, the portions of all
ideal-angle concentration sets off the singular set are complete parallel
planes with their singular points removed. Their whole closures, including
the singular points, keep the same angle label. All residual labelled
points outside these complete planes lie on the actual singular set. -/
theorem raw_no_fill_ideal_angular_concentration_in_arbitrary_singular_blowdown
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shr:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (blowup:∀x∈P,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    letI:=S
    ∃j:s.carrier≃ₜM,(∀q,(j q).val=coordinateToEuclidean (s.position q)) ∧
    ∃d:OpenPartialHomeomorph M ℂ,∃r R:ℝ,0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧ Tendsto (fun p=>‖d p‖) (cocompact M) (𝓝 r) ∧
      ∃n:E3,‖n‖=1 ∧ ∀u:ℂ,‖u‖=r→
        let C:Set E3:={x|∀V∈𝓝 u,x∈areaConcentrationSet (s.rescaledAreaFrom {q|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ)}
        IsClosed C ∧ (∀ρ:ℝ,0<ρ→∃x∈C,‖x‖=ρ) ∧
        ∃J:Set ℝ,IsClosed J ∧ (∀t:ℝ,t∈J ↔ ∀y:E3,inner ℝ n y=t→y∈C) ∧
          C={y:E3|inner ℝ n y∈J} ∪ (C∩P) :=by
  let _:=S
  obtain ⟨j,jp,d,r,R,rp,rr,atlas,core,target,atR,each⟩:=
    raw_no_fill_every_ideal_point_has_spatial_concentration_on_every_sphere s hs normal hS no
  have origin:=raw_no_fill_blowdown_singular_origin s hs normal hS no a A.positive shr regular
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
  have normals:∃n:E3,‖n‖=1 ∧ ∀u:ℂ,∀x∈C u,x∉P→
      closure (A.leaf x)={y:E3|inner ℝ n y=inner ℝ n x}:=by
    by_cases e:∃u:ℂ,∃x∈C u,x∉P
    · obtain ⟨u,x,cx,off⟩:=e
      have xr:x∈L \ P:=⟨actual_concentration_point_mem_limit finer outside (total x u cx),off⟩
      let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
      obtain ⟨n,unit,all⟩:=raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set nc un orth
        a shr finer A blowup regular hits outside x xr p (dbl u x cx off)
      refine ⟨n,unit,?_⟩
      intro v y cy yo
      have yr:y∈L \ P:=⟨actual_concentration_point_mem_limit finer outside (total y v cy),yo⟩
      let q:IntrinsicBlowdownLeaf A y:=⟨y,A.mem_leaf_self y⟩
      exact (all y yr q (dbl v y cy yo)).2.1
    · refine ⟨EuclideanSpace.single (0:Fin 3) (1:ℝ),by simp,?_⟩
      exact fun u x cx off=>False.elim (e ⟨u,x,cx,off⟩)
  obtain ⟨n,unit,planes⟩:=normals
  refine ⟨j,jp,d,r,R,rp,rr,atlas,core,target,atR,n,unit,?_⟩
  intro u hu
  have closed:IsClosed (C u):=by
    have eq:C u=⋂V:Set ℂ,⋂(_h:V∈𝓝 u),areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ):=by
      ext x;simp [C]
    rw [eq]
    exact isClosed_iInter fun V=>isClosed_iInter fun _=>areaConcentrationSet_closed _ _
  refine ⟨closed,?_,closed_support_with_planar_regular_points closed n unit ?_⟩
  · intro ρ hρ
    obtain ⟨x,xn,xc⟩:=each u hu A.positive l (shr.mono_left finer) ρ hρ
    exact ⟨x,xc,xn⟩
  · intro x cx off y eq
    have xr:x∈L \ P:=⟨actual_concentration_point_mem_limit finer outside (total x u cx),off⟩
    have sub:A.leaf x⊆C u:=actual_collar_angular_mass_saturates_entire_regular_leaf s hs j jp normal hS
      d atlas core rp target atR finer (shr.mono_left finer) A origin regular hits outside u xr cx
    exact (closure_minimal sub closed) (by rw [planes u x cx off];exact eq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_fill_ideal_angular_concentration_in_arbitrary_singular_blowdown
