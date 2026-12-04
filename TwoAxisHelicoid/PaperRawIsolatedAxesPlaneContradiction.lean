import TwoAxisHelicoid.PaperExhaustingPhysicalLimitMinimality
import TwoAxisHelicoid.PaperRawPhysicalLimitRadialCompleteness
import TwoAxisHelicoid.PaperRawAxialAllHeightsExhaustingPhysicalDisks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Manifold Topology Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The axes plane cannot support a limiting leaf at an isolated blowdown
singularity of a two-axis punctured torus. The contradiction uses the actual
stable separator sequence, including completeness of the radial limit. -/
theorem raw_isolated_axes_plane_impossible
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (flat:IsFlatBlowdownPlane A (coordinateToEuclidean ![0,1,0]) 0) : False := by
  obtain ⟨m,x,sign,reg,side,nf,full,heights,C,Y,p,kc,inside,anchor,avoid,escape⟩ :=
    raw_isolated_axial_plane_yields_full_height_leaf_and_exhausting_closed_disks
      s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth flat
  have ne : C.Nonempty := ⟨_,anchor 0⟩
  let T := innerSL ℝ m
  have um : ‖m‖=1 := by
    rcases sign with r | r <;> rw [r] <;> simpa using flat.1
  have hT : ‖T‖ ≤ 1 := by
    apply ((innerSL ℝ).le_opNorm m).trans
    rw [um,mul_one]
    exact norm_innerSL_le ℝ
  have ci : C⊆{y:E3|0<T y} := by
    simpa only [T,innerSL_apply_apply,real_inner_comm m] using inside
  have esc (K:Set E3) (hk:IsCompact K) (hi:K⊆{y:E3|0<T y}) := escape K hk (by
    simpa only [T,innerSL_apply_apply,real_inner_comm m] using hi)
  obtain ⟨W,sw,limit,jets,pos,im,g,first,stable⟩ :=
    exhausting_physical_disks_have_smooth_stable_immersion_limit l hT Y esc p kc ci anchor
  have low := exhausting_physical_limit_height_speed_lower (l:Filter ℕ) hT Y esc p kc ci anchor jets
  obtain ⟨rad,complete,form⟩ := A.pointed_physical_separator_limit_has_complete_radial_metric
    finer reg iso regular hits outside N nc unit orth m um side full Y p kc inside anchor avoid escape sw pos low jets g first
  have minimal := exhausting_physical_stable_limit_is_minimal (l:Filter ℕ) hT Y esc p kc ci anchor sw jets
  refine A.no_complete_plane_parameter_separator reg um heights sw im minimal
    (fun z => by simpa only [T,innerSL_apply_apply,real_inner_comm m] using pos z) g rad first form complete stable limit ?_ ?_
  · intro R rp
    obtain ⟨d,_,est⟩ := (exhausting_physical_disks_have_all_exponential_bounds (l:Filter ℕ) hT Y esc p kc ci anchor rp).1
    exact est.mono (fun j hj z hz => (hj z hz).1.continuousAt.continuousWithinAt)
  · exact avoid.mono (fun j hj z => hj _ (framedExpMap (Y j).heightMetric (p j) z).2)

#print axioms raw_isolated_axes_plane_impossible
end TwoAxisHelicoid.Paper
