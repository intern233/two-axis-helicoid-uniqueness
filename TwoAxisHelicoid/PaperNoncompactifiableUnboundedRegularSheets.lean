import TwoAxisHelicoid.PaperActualInfiniteNormalFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology MeasureTheory Function
open scoped ContDiff Manifold ENNReal
theorem raw_no_conformal_fill_forces_unbounded_normal_sheet_count_on_every_blowdown_sphere
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∀r:ℝ,0<r→∃x:E3,‖x‖=r ∧ x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ) ∧
      (x∈P ∨ ∃hx:x∈L \ P,
        let n:=euclideanUnitChartNormal (A.patches x hx).position 0
        ∀ε:ℝ,0<ε→∀k:ℕ,∀ᶠ j in (l:Filter ℕ),∃T:Finset ℝ,T.card=k ∧
          ∀t∈T,|t|<ε ∧ x+t • n∈range (fun p=>a j • coordinateToEuclidean (s.position p))):=by
  intro r rp
  obtain ⟨x,dist,conc⟩:=raw_area_concentration_on_every_sphere_of_no_conformal_fill s hs normal hS no A.positive l (shrinks.mono_left finer) r rp
  refine ⟨x,dist,conc,?_⟩
  by_cases bad:x∈P
  · exact Or.inl bad
  right
  have live:x∈L:=by
    by_contra h
    obtain ⟨V,near,miss⟩:=outside x h
    have mass:=conc V near
    have pos:=mass.eventually (Ioi_mem_nhds (by simp : (0:ℝ≥0∞)<⊤))
    have missing:∀ᶠ j in (l:Filter ℕ),∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V:=finer miss
    obtain ⟨j,m,gt⟩:=(missing.and pos).exists
    have e:((fun q:s.carrier=>a j • coordinateToEuclidean (s.position q)) ⁻¹' V)=∅:=eq_empty_iff_forall_notMem.mpr m
    change 0<(ENNReal.ofReal (a j))^2*s.physicalRiemannianArea _ at gt
    rw [e,measure_empty,mul_zero] at gt
    exact (lt_irrefl _ gt)
  let hx:x∈L \ P:=⟨live,bad⟩
  refine ⟨hx,?_⟩
  let n:=euclideanUnitChartNormal (A.patches x hx).position 0
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have angle:=raw_uniform_nearby_unoriented_normals finer A hx regular hits outside _ unit orth (by norm_num:(0:ℝ)<1/4)
  have un:‖n‖=1:=euclideanUnitChartNormal_unit ((A.patches x hx).regular 0 (mem_ball_self (by norm_num)))
  obtain ⟨V,near,B,rb⟩:=regular x bad
  exact raw_regular_concentration_gives_infinite_normal_fiber s A.positive conc ⟨V,near,B,finer rb⟩ _ nc unit orth n un angle
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_conformal_fill_forces_unbounded_normal_sheet_count_on_every_blowdown_sphere
