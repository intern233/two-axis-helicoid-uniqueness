import TwoAxisHelicoid.PaperTheActualTwoSidedAxialCutForcesEveryNonzeroPointOfAGenuineCentralPlaneToBeRegular
import TwoAxisHelicoid.PaperOriginalTwoAxisEquatorHasVanishingCurvature
import TwoAxisHelicoid.PaperClosedDirectionsQuadraticCurvatureDichotomy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped RealInnerProductSpace Manifold ContDiff
/-- A single actual central plane normal to a contained straight line on
all blowdowns gives the regular equator on every sequence, vanishing
rescaled curvature and tilt towards the equator, and a uniform curvature
bound outside any prescribed cone about that line. -/
theorem true_axial_central_planes_on_all_scales_control_the_original_normals_and_the_curvature_off_their_contained_axis
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){T:ChartedSpace ℂ s.image}(hT:IsComplexStructureOf s.image N T)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)(every:∀{a:ℕ→ℝ} {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop)
    (_shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (_blowup: ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (_regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (_hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V),IsFlatBlowdownPlane A m 0):
    let X:=coordinateToEuclidean ∘ s.position
    HasRegularCentralBlowdownEquator s m ∧
    (∀η:ℝ,0<η → ∃δ>0,∃B>0,∀q:s.carrier,B≤‖X q‖ → |inner ℝ (‖X q‖⁻¹ • X q) m|<δ →
       ‖X q‖*surfaceCurvatureScale s.position q<η ∧ (‖N (X q)-m‖<η ∨ ‖N (X q)+m‖<η)) ∧
    ∀ε:ℝ,0<ε → ∃C>0,∃R>0,∀q:s.carrier,R≤‖X q‖ → ε*‖X q‖≤‖X q-inner ℝ (X q) m • m‖ →
          ‖X q‖*surfaceCurvatureScale s.position q≤C:=by
  intro X
  have allScales:HasRegularCentralBlowdownEquator s m:=by
    intro a pos sh
    obtain ⟨k,P,L,l,inc,_,_,_,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos sh
    have shk:=sh.comp inc.tendsto_atTop
    have fp:=every finer shk A blow reg hits outside
    exact ⟨k,P,L,l,A,inc,finer,reg,hits,outside,fp,the_genuine_two_sided_end_cut_along_a_contained_axis_excludes_every_nonzero_singularity_on_its_central_flat_plane s normal hT horizontal vertical finer shk A blow reg hits outside axis fp⟩
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  refine ⟨allScales,?_,?_⟩
  · intro η ep
    obtain ⟨d₁,h₁,b₁,y₁,curv⟩:=regular_equator_on_all_scales_forces_vanishing_original_scaled_curvature s allScales ep
    obtain ⟨d₂,h₂,b₂,y₂,tilt⟩:=regular_equator_on_all_scales_gives_original_normal_and_curvature_cone s un orth allScales ep
    refine ⟨min d₁ d₂,lt_min h₁ h₂,max b₁ b₂,y₁.trans_le (le_max_left _ _),?_⟩
    intro q far angle
    exact ⟨curv q ((le_max_left _ _).trans far) (angle.trans_le (min_le_left _ _)),
      (tilt q ((le_max_right _ _).trans far) (angle.trans_le (min_le_right _ _))).2⟩
  intro ε ep
  let K:Set E3:={x | ε≤‖x-inner ℝ x m • m‖}
  have cont:Continuous (fun x:E3=>‖x-inner ℝ x m • m‖):=by fun_prop
  have closed:IsClosed K:=isClosed_le continuous_const cont
  rcases closed_directions_have_uniform_decay_or_a_raw_unit_singularity s K closed with
    ⟨C,cp,R,rp,bound⟩ | ⟨a,P,L,l,_,sh,_,_,_,_,finer,blowup,regular,hits,outside,⟨A⟩,z,sz,kz,_⟩
  · refine ⟨C,cp,R,rp,?_⟩
    intro q far cone
    apply bound q far
    change ε≤‖‖X q‖⁻¹ • X q - inner ℝ (‖X q‖⁻¹ • X q) m • m‖
    have pos:0<‖X q‖:=rp.trans_le far
    rw [real_inner_smul_left, mul_smul, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_eq_div]
    exact (le_div_iff₀ pos).2 cone
  · have flat:=every finer sh A blowup regular hits outside
    have zero:=the_genuine_two_sided_end_cut_along_a_contained_axis_excludes_every_nonzero_singularity_on_its_central_flat_plane s normal hT horizontal vertical finer sh A blowup regular hits outside axis flat
    have conf:=raw_central_plane_regularity_confines_all_singularities_to_true_axis s horizontal vertical finer sh A blowup regular hits outside A.closedL m axis flat zero
    have pos:z=inner ℝ z m • m:=(conf z sz).1
    change ε≤‖z-inner ℝ z m • m‖ at kz
    rw [sub_eq_zero.mpr pos,norm_zero] at kz
    exact (ep.not_ge kz).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_axial_central_planes_on_all_scales_control_the_original_normals_and_the_curvature_off_their_contained_axis
