import TwoAxisHelicoid.PaperEachNoncentralFlatLevelOfAnArbitraryOriginalBlowdownContainsAtMostOneGenuineCurvatureSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
private theorem noncentral_height_chord_cannot_contain_zero {u v n:E3}{h:ℝ}(hn:h≠0)
    (uh:inner ℝ u n=h)(vh:inner ℝ v n=h): (0:E3)∉segment ℝ u v := by
  rintro ⟨a,b,_,_,ab,hit⟩
  have z:=congrArg (fun w:E3=>inner ℝ w n) hit
  change inner ℝ (a • u+b • v) n=inner ℝ 0 n at z
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,uh,vh,←add_mul,ab,one_mul,inner_zero_left] at z
  exact hn z

/-- Without choosing any symmetry on the original surface, every raw
blowdown admits one unit direction that separates all its singularities
at nonzero heights. At the central height any two different singularities
must be on opposite sides of the collapsed core on one straight line. -/
theorem all_genuine_singularities_of_an_arbitrary_one_ended_original_torus_have_a_common_height_with_single_point_noncentral_fibers
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃n:E3,‖n‖=1 ∧
      (∀h:ℝ,h≠0 → (S∩{p:E3|inner ℝ p n=h}).Subsingleton) ∧
      (∀u∈S,∀v∈S,u≠v → inner ℝ u n=inner ℝ v n → (0:E3)∈segment ℝ u v) ∧
      ∀z∈S,z≠0 → IsFlatBlowdownPlane A n (inner ℝ z n) := by
  by_cases any:∃z∈S,z≠(0:E3)
  · obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
    obtain ⟨n,nu,level⟩:=raw_nonzero_singularities_share_complete_parallel_physical_planes nc unit orth a sh finer A blow regular hits outside any
    have flat(z:E3)(sz:z∈S)(nz:z≠0):IsFlatBlowdownPlane A n (inner ℝ z n):=by
      obtain ⟨x,xr,_,_,leaf,cl⟩:=level z sz nz
      simpa only [real_inner_comm n z] using A.physical_full_plane_is_flat A.closedL xr nu leaf cl
    have chord(u:E3)(su:u∈S)(v:E3)(sv:v∈S)(ne:u≠v)(eq:inner ℝ u n=inner ℝ v n):(0:E3)∈segment ℝ u v:=by
      by_cases zero:u=0
      · rw [zero];exact left_mem_segment ℝ 0 v
      exact distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them
        s finer sh A blow regular hits outside (flat _ su zero) su sv rfl eq.symm ne
    refine ⟨n,nu,?_,chord,flat⟩
    intro h hn u hu v hv
    by_contra ne
    exact noncentral_height_chord_cannot_contain_zero hn hu.2 hv.2 (chord u hu.1 v hv.1 ne (hu.2.trans hv.2.symm))
  · have alone(z:E3)(zs:z∈S):z=0:=by_contra fun ne=>any ⟨z,zs,ne⟩
    have norm:‖e2‖=1:=by simp [e2,EuclideanSpace.norm_eq,Fin.sum_univ_three]
    exact ⟨e2,norm,fun _ _ u hu v hv=>(alone u hu.1).trans (alone v hv.1).symm,
      fun u hu v hv ne _=>False.elim (ne ((alone u hu).trans (alone v hv).symm)),
      fun z hz nz=>False.elim (nz (alone z hz))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_genuine_singularities_of_an_arbitrary_one_ended_original_torus_have_a_common_height_with_single_point_noncentral_fibers
