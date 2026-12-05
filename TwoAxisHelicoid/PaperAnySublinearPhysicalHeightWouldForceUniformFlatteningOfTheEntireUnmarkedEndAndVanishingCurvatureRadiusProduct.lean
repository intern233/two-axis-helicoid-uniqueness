import TwoAxisHelicoid.PaperASublinearDirectionalHeightOnTheUnmarkedOriginalSurfaceCollapsesEveryBlowdownToTheCentralPlaneWithOnlyItsCoreSingular
import TwoAxisHelicoid.PaperFullFlatRawLevelsGiveUniformTwoAxisFlatteningInEveryOffAxisCone
import TwoAxisHelicoid.PaperOriginalNormalsFlattenUniformlyOnEachCompactPortionOfARegularFlatLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Sublinear physical height on a raw unmarked end forces the entire
unoriented normal field to converge uniformly to the height axis and
forces |X| times the curvature scale to tend to zero. -/
theorem sublinear_height_of_an_unmarked_original_surface_forces_uniform_normal_and_curvature_flattening_at_infinity
    (s : PaperSurface) {N : E3 → E3} (normal : IsGeometricUnitNormalField s.image N)
    {m : E3} (unit : ‖m‖ = 1)
    (small : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ q : s.carrier, B ≤ ‖coordinateToEuclidean (s.position q)‖ →
      |inner ℝ (coordinateToEuclidean (s.position q)) m| ≤ ε*‖coordinateToEuclidean (s.position q)‖)
    {ε : ℝ} (ep : 0 < ε) :
    let X := coordinateToEuclidean ∘ s.position
    ∃ R > 0, ∀ p : s.carrier, R ≤ ‖X p‖ →
      ‖X p‖*surfaceCurvatureScale s.position p < ε ∧ (‖N (X p)-m‖ < ε ∨ ‖N (X p)+m‖ < ε) := by
  classical
  intro X
  let good := fun p : s.carrier => ‖X p‖*surfaceCurvatureScale s.position p < ε ∧ (‖N (X p)-m‖ < ε ∨ ‖N (X p)+m‖ < ε)
  by_contra no
  have bad (i : ℕ) : ∃ p : s.carrier, (i:ℝ)+1 ≤ ‖X p‖ ∧ ¬good p := by
    by_contra! never
    exact no ⟨(i:ℝ)+1,by positivity,fun p far => never p far⟩
  choose p far fail using bad
  let a(i:ℕ):=(‖X (p i)‖)⁻¹
  let f(i:ℕ):=a i • X (p i)
  have rp(i:ℕ):0<‖X (p i)‖:=lt_of_lt_of_le (by positivity:0<(i:ℝ)+1) (far i)
  have ap(i:ℕ):0<a i:=inv_pos.mpr (rp i)
  have sh:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun i=>(by linarith:(i:ℝ)≤(i:ℝ)+1).trans (far i)) tendsto_natCast_atTop_atTop)
  have nm(i:ℕ):‖f i‖=1:=by
    change ‖a i • X (p i)‖=1
    rw [norm_smul,Real.norm_of_nonneg (ap i).le];exact inv_mul_cancel₀ (rp i).ne'
  obtain ⟨x,xunit,k,inc,conv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (show ∀i,f i∈sphere (0:E3) 1 from fun i=>mem_sphere_zero_iff_norm.mpr (nm i))

  have shrink := sh.comp inc.tendsto_atTop
  obtain ⟨j,S,L,l,mono,_,_,_,_,finer,blow,reg,hits,out,⟨A⟩,_⟩ :=
    paper_raw_blowdown_regular_atlas s (a ∘ k) (fun _ => ap _) shrink
  let q := p ∘ k ∘ j
  have cv : Tendsto (fun i => (a ∘ k ∘ j) i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 x) :=
    (conv.comp mono.tendsto_atTop).mono_left finer
  obtain ⟨iso,flat,level⟩ := sublinear_original_height_forces_every_actual_blowdown_to_be_exactly_its_central_plane_with_no_nonzero_singularities
    s finer (shrink.comp mono.tendsto_atTop) A blow reg hits out unit small
  have xl : x ∈ L := by
    by_contra miss
    obtain ⟨V,hv,away⟩ := out x miss
    obtain ⟨i,arr,empty⟩ := ((cv.eventually hv).and (finer away)).exists
    exact empty (q i) arr
  have x0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp xunit];norm_num)
  have xr : x ∈ L \ S := ⟨xl,fun hx => x0 (iso hx)⟩
  have xm : x ∈ {y : E3 | inner ℝ y m = 0} := level ▸ xl
  have xh : inner ℝ x m = 0 := xm
  obtain ⟨d,dp,curv⟩ := all_actual_sheets_near_one_flat_leaf_have_vanishing_rescaled_curvature A finer reg out xr unit
    (flat.2.2.2 x xr xh) ep
  obtain ⟨U,op,inside,tilts⟩ := compact_regular_flat_level_controls_every_original_normal s normal finer A reg hits out flat
    (isCompact_singleton (x:=x)) (fun y hy => (mem_singleton_iff.mp hy).symm ▸ ⟨xh,xr.2⟩) ep
  have seen := cv.eventually (op.mem_nhds (inside (mem_singleton x)))
  have nearby := Metric.tendsto_nhds.mp cv d dp
  obtain ⟨i,cur,here,tilt,hit⟩ := (curv.and (nearby.and (tilts.and seen))).exists
  apply fail (k (j i))
  refine ⟨?_,tilt (q i) hit⟩
  have bound := cur (q i) here
  have scaled : surfaceCurvatureScale s.position (q i) < ε/‖X (q i)‖ := by
    simpa only [Function.comp_apply,a,div_eq_mul_inv,q] using bound
  exact (mul_comm (‖X (q i)‖) _).trans_lt ((lt_div_iff₀ (rp _)).mp scaled)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sublinear_height_of_an_unmarked_original_surface_forces_uniform_normal_and_curvature_flattening_at_infinity
