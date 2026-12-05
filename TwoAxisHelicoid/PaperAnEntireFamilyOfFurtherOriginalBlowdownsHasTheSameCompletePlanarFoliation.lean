import TwoAxisHelicoid.PaperFullAxialBlowdownsHaveTheExactOriginalCoordinateCurvatureAndTangentProfile
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The raw atlas, its spatial support, all physical curvature witnesses,
and the complete regular leaves on one common dilation scale. -/
def HasFullAxialPlaneBlowdown (s:PaperSurface)(a:ℕ→ℝ)(m:E3):Prop:=
  ∃(l:Ultrafilter ℕ)(S L:Set E3)(A:BlowdownRegularAtlas s a l S L),(l:Filter ℕ)≤atTop ∧
    S=range (fun t:ℝ=>t • m) ∧ L=univ ∧ (∀t:ℝ,IsFlatBlowdownPlane A m t) ∧
    (∀x∈L\S,A.leaf x={z:E3|inner ℝ z m=inner ℝ x m}\S ∧
      ∀v:Fin 3→ℝ,v∈A.tangentPlane x ↔ inner ℝ (coordinateToEuclidean v) m=0) ∧
    (∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p) ∧
    (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B) ∧
    (∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)

theorem HasFullAxialPlaneBlowdown.gives_original_coordinate_curvature_and_vertical_profile
    {s:PaperSurface}{a:ℕ→ℝ}{m:E3}(h:HasFullAxialPlaneBlowdown s a m)(axis:m=e1 ∨ m=e3):
    (m=e1 ∧ HasCoordinateBlowdownCurvature s a 0) ∨
      (m=e3 ∧ HasCoordinateBlowdownCurvature s a 2 ∧ HasVerticalBlowdownLimit s a):=by
  obtain ⟨l,S,L,A,finer,line,sp,_,leaves,bl,reg,_⟩:=h
  exact a_full_singular_coordinate_line_gives_the_original_curvature_and_planar_profile finer A bl reg
    (fun x hn=>(hn (sp ▸ mem_univ x)).elim) axis line (fun x hx=>(leaves x hx).2)

/-- A nonfillable original two-axis end has a positive sequence of actual
dilations, and all further scale selections have raw sublimits giving the
same complete foliation, with the original ambient coordinate axis. -/
theorem every_nonfillable_two_axis_end_has_a_whole_family_of_true_full_axial_plane_blowdowns
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    ∃m:E3,(m=e1 ∨ m=e3) ∧ ∃b:ℕ→ℝ,(∀i,0<b i) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ψ:ℕ→ℕ,StrictMono ψ→∃φ:ℕ→ℕ,StrictMono φ ∧ HasFullAxialPlaneBlowdown s ((b ∘ ψ) ∘ φ) m:=by
  obtain ⟨m,axis,all,b,bp,bs,full⟩:=every_nonfillable_original_two_axis_surface_has_a_complete_line_of_true_curvature_on_one_scale
    s hs normal hS no horizontal vertical
  refine ⟨m,axis,b,bp,bs,?_⟩
  intro ψ pm
  obtain ⟨φ,S,L,l,mn,_,_,org,_,finer,bl,reg,hits,out,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s (b ∘ ψ) (fun i=>bp (ψ i)) (bs.comp pm.tendsto_atTop)
  have frame:=all ((b ∘ ψ) ∘ φ) ((bs.comp pm.tendsto_atTop).comp mn.tendsto_atTop) finer A org bl reg hits out
  have fill:=all_further_original_blowdowns_detect_a_given_line_of_curvature s m full (ψ ∘ φ) (pm.tendsto_atTop.comp mn.tendsto_atTop) reg
  obtain ⟨line,sp,planes,leaves⟩:=a_complete_true_axis_and_its_singular_planes_foliate_all_of_space finer A reg hits out frame.1.1 frame.2 fill
  exact ⟨φ,mn,l,S,L,A,finer,line,sp,planes,leaves,bl,reg,hits⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.HasFullAxialPlaneBlowdown.gives_original_coordinate_curvature_and_vertical_profile
#print axioms TwoAxisHelicoid.Paper.every_nonfillable_two_axis_end_has_a_whole_family_of_true_full_axial_plane_blowdowns
