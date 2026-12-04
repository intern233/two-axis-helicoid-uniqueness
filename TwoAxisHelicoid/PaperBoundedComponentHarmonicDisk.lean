import TwoAxisHelicoid.PaperBoundaryLeafHarmonicDisk

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry

/-- A smooth plane cover with relatively compact physical image acquires a
pointed harmonic disk parameter: an entire parameter would have bounded
harmonic Cartesian coordinates, contradicting regularity. -/
theorem BlowdownRegularAtlas.bounded_leaf_plane_cover_has_pointed_disk
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L\S) (o:E3) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    ∀ (U K:Set (IntrinsicBlowdownLeaf A x)) (_:IsCompact K) (_:U⊆K)
      (F:ℂ→IntrinsicBlowdownLeaf A x) (_:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (j:ℂ)
      (inside:∀ z,F z∈U),IsCoveringMap (fun z=>(⟨F z,inside z⟩:U)) →
      ∃ P:RiemannUnitDisk→IntrinsicBlowdownLeaf A x,
        IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P ∧
        ∃ pin:∀ z,P z∈U,IsCoveringMap (fun z=>(⟨P z,pin z⟩:U)) ∧ P ⟨0,mem_ball_self zero_lt_one⟩=F j ∧
        ∃ Z:ℂ→E3,(∀ z:RiemannUnitDisk,(P z).position-o=Z z) ∧ ContDiffOn ℝ ∞ Z unitDiskOpen ∧
          (∀ z∈unitDiskOpen,HarmonicAt Z z) ∧ (∀ z∈unitDiskOpen,
          ⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
          (∀ z∈unitDiskOpen,Injective (fderiv ℝ Z z)) := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  intro U K compact contained F loc j inside cover
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  obtain ⟨e₀,src₀,tar₀,real₀,spec₀⟩:=A.real_plane_cover_harmonic_parameter reg F loc
  obtain ⟨e,src,et,center,real,spec⟩:=recenter_actual_full_harmonic_chart e₀ src₀ tar₀ real₀ spec₀ j
  have tar:e.target=univ ∨ e.target=ball (0:ℂ) 1:=et ▸ tar₀
  let V:ℂ→Fin 3→ℝ:=(Y ∘ F) ∘ e.symm
  rcases tar with entire|disk
  · exfalso
    have sy:Continuous Y:=surfaceCartesianEquiv.toContinuousLinearMap.continuous.comp
      (A.intrinsicLeaf_position_immersion reg).1.continuous
    have cv(z:ℂ):V z=V 0:=by
      funext i
      obtain ⟨b,bl⟩:=(compact.image ((continuous_apply i).comp sy)).bddBelow
      have hh(w:ℂ):HarmonicAt (fun t=>V t i-b) w:=((spec w (entire ▸ mem_univ w)).1 i).sub (harmonicAt_const b)
      have nn(w:ℂ):0≤V w i-b:=sub_nonneg.mpr (bl ⟨_,contained (inside (e.symm w)),rfl⟩)
      linarith only [nonnegative_entire_harmonic_constant hh nn z 0]
    have func:V=fun _=>V 0:=funext cv
    have inj:Injective (fderiv ℝ V 0):=(spec 0 (entire ▸ mem_univ _)).2.2
    have zero:fderiv ℝ V 0=0:=by
      calc
        fderiv ℝ V 0 = fderiv ℝ (fun _:ℂ=>V 0) 0 := congrArg (fun f:ℂ→Fin 3→ℝ=>fderiv ℝ f 0) func
        _ = 0 := (hasFDerivAt_const (V 0) (0:ℂ)).fderiv
    rw [zero] at inj
    exact one_ne_zero (inj (a₁:=(1:ℂ)) (a₂:=0) rfl)
  · let D:=fullParameterDiffeomorph e src unitDiskOpen disk real
    let P:RiemannUnitDisk→IntrinsicBlowdownLeaf A x:=F ∘ D
    let H:=coordinateToEuclidean ∘ ((IntrinsicBlowdownLeaf.cartesian A ∘ F) ∘ e.symm)
    let Z:=fun w=>H w-o
    refine ⟨P,fun w=>IsLocalDiffeomorphAt.comp (K:=𝓘(ℝ,ℂ)) (P:=IntrinsicBlowdownLeaf A x)
      (D.isLocalDiffeomorph w) (loc (D w)),fun w=>inside (D w),cover.comp_homeomorph D.toHomeomorph,?_,Z,?_,?_,?_,?_,?_⟩
    · change F (e.symm 0)=F j
      rw [←center,e.left_inv (src ▸ mem_univ _)]
    · intro z
      exact congrArg (fun v:E3=>v-o) (surfaceEuclidean_toCartesian _).symm
    · intro z hz
      exact ((coordinateToEuclidean.contDiff.contDiffAt.comp z (contDiffAt_pi.mpr (fun i=>
        _root_.HarmonicAt.analyticAt ((spec z (disk ▸ hz)).1 i) |>.contDiffAt))).sub contDiffAt_const).contDiffWithinAt
    · intro z hz
      exact (physical_geometry_of_harmonic_immersion_chart e spec (disk ▸ hz)).1.sub (harmonicAt_const o)
    · intro z hz
      simpa only [Z,fderiv_sub_const] using (physical_geometry_of_harmonic_immersion_chart e spec (disk ▸ hz)).2.1
    · intro z hz
      simpa only [Z,fderiv_sub_const] using (physical_geometry_of_harmonic_immersion_chart e spec (disk ▸ hz)).2.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.bounded_leaf_plane_cover_has_pointed_disk
