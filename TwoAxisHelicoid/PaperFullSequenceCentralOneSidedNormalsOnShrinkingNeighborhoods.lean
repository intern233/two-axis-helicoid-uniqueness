import TwoAxisHelicoid.PaperSecondaryBlowdownCentralPuncturedPlaneAndDownwardSingularCone
import TwoAxisHelicoid.PaperAllOuterMaterialGaussNormalsAlongFullSequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped RealInnerProductSpace

/-- Every material normal near a compact subset of the closed upper halfspace
away from the origin approaches the horizontal plane direction, including
sequences of original points that approach the central plane from below. -/
theorem full_sequence_physical_gauss_near_compact_punctured_upper_halfspace
    (s:PaperSurface)(core:s.carrier){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (a:ℕ→ℝ)(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0)){n:E3}(unit:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    (∀A ε:ℝ,0<ε→∀ᶠ k:ℕ in atTop,∀p q:s.carrier,let Y:=fun w=>a k • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→|max (inner ℝ (Y q) n) 0-max (inner ℝ (Y p) n) 0|<ε)→
    (∀x:E3,inner ℝ x n=0→∀A ρ:ℝ,0<ρ→∀ᶠ k:ℕ in atTop,let Y:=fun w=>a k • X w
      ∃q:s.carrier,dist (Y q) x<ρ ∧ q∉connectedComponentIn (Y ⁻¹' ball 0 A) core)→
    (∀A δ η:ℝ,0<A→0<δ→0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,
      ‖a i • X q‖<A→δ≤ inner ℝ (a i • X q) n→surfaceCurvatureScale (fun w=>a i • s.position w) q<η)→
    ∀K:Set E3,IsCompact K→(∀x∈K,x≠0 ∧ 0≤ inner ℝ x n)→∀ε>0,∃ρ>0,
      ∀ᶠ i:ℕ in atTop,∀q:s.carrier,∀z∈K,dist (a i • X q) z<ρ→
        ‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε:=by
  intro X collapse detached cap K ck upper ε ep
  by_contra miss
  let δ:=fun k:ℕ=>1/((k:ℝ)+1)
  have dp(k):0<δ k:=by dsimp [δ];positivity
  have bad(k:ℕ):∃i:ℕ,k≤ i ∧ ∃q:s.carrier,∃z∈K,dist (a i • X q) z<δ k ∧ ¬(‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε):=by
    by_contra! none
    apply miss
    refine ⟨δ k,dp k,?_⟩
    filter_upwards [eventually_ge_atTop k] with i large q z inK near
    exact none i large q z inK near
  choose f large q z inK close fails using bad
  have grow:Tendsto f atTop atTop:=tendsto_atTop_mono large tendsto_id
  have approximation:Tendsto (fun k=>dist (a (f k) • X (q k)) (z k)) atTop (𝓝 0):=
    squeeze_zero (fun _=>dist_nonneg) (fun k=>(close k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x,xK,g,mono,hit⟩:=ck.tendsto_subseq inK
  let h:=f ∘ g
  have hg:Tendsto h atTop atTop:=grow.comp mono.tendsto_atTop
  have physical:Tendsto (fun i=>a (h i) • X (q (g i))) atTop (𝓝 x):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have total:=(approximation.comp mono.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hit)
    exact squeeze_zero (fun _=>dist_nonneg) (fun i=>dist_triangle _ (z (g i)) _) (by simpa only [h,Function.comp_apply,zero_add] using total)
  obtain ⟨k,inc,⟨B⟩⟩:=extract_one_sided_central_raw_blowdown s core (a ∘ h) (fun i=>ap _) (sh.comp hg) unit
    (fun A η hp=>hg.eventually (collapse A η hp)) (fun y eq A r rp=>hg.eventually (detached y eq A r rp))
    (fun A d η Ap dp ep=>hg.eventually (cap A d η Ap dp ep))
  let w:=fun i=>q (g (k i))
  have marking:Tendsto (fun i=>((a ∘ h) ∘ k) i • X (w i)) atTop (𝓝 x):=physical.comp inc.tendsto_atTop
  have xl:x∈B.L:=by
    by_contra out
    obtain ⟨V,nb,away⟩:=B.outside x out
    obtain ⟨i,inside,avoid⟩:=((marking.eventually nb).and away).exists
    exact avoid (w i) inside
  have xb:=upper x xK
  obtain ⟨_,slice,_⟩:=B.singular_cone_and_entire_punctured_central_leaf ((sh.comp hg).comp inc.tendsto_atTop)
  have xr:x∈B.L \ B.P:=by
    refine ⟨xl,?_⟩
    intro pin
    exact xb.1 ((Set.ext_iff.mp slice x).mp ⟨pin,le_antisymm (B.negative x pin) xb.2⟩)
  have tang:∀v∈B.atlas.tangentPlane x,inner ℝ (coordinateToEuclidean v) n=0:=by
    rcases eq_or_lt_of_le xb.2 with zero|pos
    · exact B.flat.2.2.2 x xr zero.symm x (B.atlas.mem_leaf_self x)
    · have constant:B.atlas.leaf x⊆{z:E3|innerSL ℝ n z=inner ℝ x n}:=by
        intro z inLeaf
        exact (real_inner_comm z n).trans ((Set.ext_iff.mp (B.openSide x xl pos) z).mp inLeaf)
      have T:=B.atlas.leaf_tangent_of_constant_height xr (innerSL ℝ n) constant x (B.atlas.mem_leaf_self x)
      exact fun v hv=>(real_inner_comm _ _).trans (T v hv)
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let v:=euclideanUnitChartNormal (B.atlas.patches x xr).position 0
  have sign:n=v ∨ n= -v:=B.atlas.given_normal_eq_chart_sign xr unit tang
  obtain ⟨t,tp,control⟩:=raw_uniform_nearby_unoriented_normals B.finer B.atlas xr B.regular B.hits B.outside (N ∘ X) un orth ep
  obtain ⟨i,good,near⟩:=(control.and (B.finer (marking.eventually (ball_mem_nhds x tp)))).exists
  have small:‖N (X (w i))-v‖<ε ∨ ‖N (X (w i))+v‖<ε:=good (w i) near
  apply fails (g (k i))
  change ‖N (X (w i))-n‖<ε ∨ ‖N (X (w i))+n‖<ε
  rcases sign with plus|minus
  · rw [plus];exact small
  · rw [minus,sub_neg_eq_add,←sub_eq_add_neg];exact small.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.full_sequence_physical_gauss_near_compact_punctured_upper_halfspace

