import TwoAxisHelicoid.PaperNonEquatorialIdealLimitsHaveStrictPhysicalSign
import TwoAxisHelicoid.PaperOriginalSignedOpenArcsControlActualPositiveHeight

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every nonempty open set in the true ideal circle contains an individual
material label with a simultaneously non-equatorial physical limit and
nonpolar normal limit along one sequence. Its strict ideal sign determines
the strict sign of that physical limit. -/
theorem no_fill_every_ideal_open_set_has_strictly_signed_tilted_physical_sequences
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(u v:RoundEndIdealCircle r),(m=e1 ∨ m=e3) ∧ Continuous g ∧ 0<g u ∧ g v<0 ∧
    let X:=coordinateToEuclidean ∘ s.position
    ∀W:Set (RoundEndIdealCircle r),IsOpen W → W.Nonempty →
      ∃w∈W,∃y b:E3,‖y‖=1 ∧ ‖b‖=1 ∧ inner ℝ y m≠0 ∧ b≠m ∧ b≠ -m ∧
        (g w<0 → inner ℝ y m<0) ∧ (0<g w → 0< inner ℝ y m) ∧
        ∃q:ℕ→s.carrier,(∀i,j (q i)∈d.source) ∧ Tendsto (fun i=>d (j (q i))) atTop (𝓝 (w:ℂ)) ∧
        Tendsto (fun i=>‖X (q i)‖) atTop atTop ∧ Tendsto (fun i=>‖X (q i)‖⁻¹ • X (q i)) atTop (𝓝 y) ∧
        Tendsto (fun i=>N (X (q i))) atTop (𝓝 b) := by
  let _:=S
  obtain ⟨m,g,u,v,axis,gc,gu,gv,eq,sign⟩:=no_fill_wrong_signed_height_is_sublinear_and_the_equator_is_asymptotically_flat
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  have coord:∃k:Fin 3,m=EuclideanSpace.single k 1:=by
    rcases axis with ex|ez
    · refine ⟨0,ex.trans ?_⟩
      apply PiLp.ext;intro i;fin_cases i <;> simp [e1,coordinateToEuclidean]
    · refine ⟨2,ez.trans ?_⟩
      apply PiLp.ext;intro i;fin_cases i <;> simp [e3,coordinateToEuclidean]
  obtain ⟨k,hk⟩:=coord
  let X:=coordinateToEuclidean ∘ s.position
  have excursions:=actual_ideal_arcs_have_simultaneous_spatial_and_Gauss_excursions s hs normal hS j jp d rp rr atlas core target cofinal k
    (by rw [←hk];intro η ep;obtain ⟨δ,dp,B,bp,fl⟩:=eq η ep;exact ⟨δ,dp,B,bp,fun p far low=>(fl p far low).2⟩)
  rw [←hk] at excursions
  have all:=cofinal_arc_excursions_give_joint_ideal_spatial_and_normal_limits X (d ∘ j) N m (j ⁻¹' d.source)
    (fun p=>normal.unit _ (by change coordinateToEuclidean (s.position p)∈M;rw [←jp p];exact (j p).property)) (fun p h=>(Set.ext_iff.mp target _ |>.mp (d.map_source h)).1) excursions
  refine ⟨m,g,u,v,axis,gc,gu,gv,?_⟩
  intro _ W openW nonemptyW
  obtain ⟨base,inW⟩:=nonemptyW
  obtain ⟨V,oV,WV⟩:=isOpen_induced_iff.mp openW
  have baseV:(base:ℂ)∈V:=by have membership:=inW; rw [←WV] at membership;exact membership
  obtain ⟨z,zV,rz,y,b,yu,bu,yn,bn,bn',q,src,ang,far,dir,gauss⟩:=all base base.property V (oV.mem_nhds baseV)
  let w:RoundEndIdealCircle r:=⟨z,rz⟩
  have wp:w∈W:=by rw [←WV]; exact zV
  have strict:=nonequatorial_material_direction_of_sublinear_wrong_height_has_strict_sign X (d ∘ j) m (w:ℂ) (g w)
    ang far dir yn (sign w)
  exact ⟨w,wp,y,b,yu,bu,yn,bn,bn',strict.1,strict.2,q,src,ang,far,dir,gauss⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_every_ideal_open_set_has_strictly_signed_tilted_physical_sequences
