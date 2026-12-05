import TwoAxisHelicoid.PaperNoncoreAlternativeCollapsesClippedHeightOnWholeComponents
import TwoAxisHelicoid.PaperDetachedOffsetComponentBecomesAFullCentralMaterialPlane
import TwoAxisHelicoid.PaperOneSidedCoreBlowdownHasNoPositiveCurvatureSingularities
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- Without any symmetry, the failure of uniform core access produces
a one-sided central blowdown. The whole central plane consists of limits
of marks detached from the core at every bounded scale. Every positive
compact cap is regular with curvature tending uniformly to zero, and the
core components of every bounded observation ball approach the closed
opposite halfspace. -/
theorem original_core_connectivity_or_one_sided_central_material_blowdown
    (s:PaperSurface)(core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
      ∃(n:E3)(b:ℕ→ℝ),‖n‖=1 ∧ (∀k,0<b k) ∧ Tendsto b atTop (𝓝 0) ∧
        (∀A ε:ℝ,0<ε→∀ᶠ k:ℕ in atTop,∀p q:s.carrier,let Y:=fun w=>b k • X w
          q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→
          |max (inner ℝ (Y q) n) 0-max (inner ℝ (Y p) n) 0|<ε) ∧
        (∀x:E3,inner ℝ x n=0→∀A ρ:ℝ,0<ρ→∀ᶠ k:ℕ in atTop,let Y:=fun w=>b k • X w
          ∃q:s.carrier,dist (Y q) x<ρ ∧ q∉connectedComponentIn (Y ⁻¹' ball 0 A) core) ∧
        (∀A δ:ℝ,0<δ→∀ᶠ i:ℕ in atTop,∀q:s.carrier,let Y:=fun w=>b i • X w
          q∈connectedComponentIn (Y ⁻¹' ball 0 A) core→inner ℝ (Y q) n<δ) ∧
        (∀A δ η:ℝ,0<A→0<δ→0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,
          ‖b i • X q‖<A→δ≤ inner ℝ (b i • X q) n→surfaceCurvatureScale (fun w=>b i • s.position w) q<η):=by
  intro X
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  rcases original_core_connectivity_or_ambient_components_have_no_outer_height_crossing s core normal with good|⟨R,p,n,unit,rp,dp,_,dg,ratio,miss,_,plane,_,ctrl⟩
  · exact Or.inl good
  right
  let d:=fun i=>‖X (p i)‖
  let a:=fun i=>(d i)⁻¹
  let V:=fun i=>connectedComponentIn (X ⁻¹' ball 0 (R i)) (p i)
  have absent(A:ℝ):∀ᶠ i:ℕ in atTop,∀q∈V i,q∉connectedComponentIn ((fun w=>a i • X w) ⁻¹' ball 0 A) core:=by
    have scale:Tendsto (fun i=>A*(d i/R i)) atTop (𝓝 0):=by simpa only [mul_zero] using ratio.const_mul A
    filter_upwards [scale.eventually (gt_mem_nhds zero_lt_one)] with i small q qv reached
    have sub:((fun w=>a i • X w) ⁻¹' ball 0 A)⊆X ⁻¹' ball 0 (R i):=by
      intro w hw
      apply mem_ball_zero_iff.mpr
      have near:‖(d i)⁻¹ • X w‖<A:=mem_ball_zero_iff.mp hw
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (dp i).le),←div_eq_inv_mul,div_lt_iff₀ (dp i)] at near
      have gap:A*d i<R i:=by rw [←mul_div_assoc,div_lt_iff₀ (rp i),one_mul] at small;exact small
      exact near.trans gap
    have qc:=connectedComponentIn_mono core sub reached
    have eq:V i=connectedComponentIn (X ⁻¹' ball 0 (R i)) core:=(connectedComponentIn_eq qv).trans (connectedComponentIn_eq qc).symm
    exact miss i (eq ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,qv⟩))
  obtain ⟨b,bp,shr,collapse,window⟩:=zoom_detached_material_offset_plane_to_the_center X core unit a
    (fun i=>inv_pos.mpr (dp i)) (tendsto_inv_atTop_zero.comp dg) V absent plane ctrl
  obtain ⟨cores,caps⟩:=positive_height_collapse_forces_original_curvature_decay_above_zero s core b bp shr n collapse
  exact ⟨n,b,unit,bp,shr,collapse,window,cores,caps⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_core_connectivity_or_one_sided_central_material_blowdown
