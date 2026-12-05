import TwoAxisHelicoid.PaperGenuinePrimaryLogarithmicGermsAboveTheExteriorFlatLevelAreAnalyticMinimalImmersionsWithEveryLogHeightDerivativeControlledByTheActualHeight
import TwoAxisHelicoid.PaperEveryActualSingleLeafThroughANonflatHeightHasAGlobalEmbeddedHarmonicConformalUnitDiskParameter
import TwoAxisHelicoid.PaperEmbeddedLeafFluxPotential
import TwoAxisHelicoid.PaperOpenPhysicalSheetFlux
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem on_every_actual_nonflat_primary_leaf_one_single_physical_conjugate_height_controls_the_signed_flux_on_all_connected_logarithmic_sheets
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){x:E3}(xr:x∈D.L\D.P)(nf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n)):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃φ:E3→ℝ,ContinuousOn φ (D.atlas.leaf x) ∧
      (∀γ:ℝ→E3,Continuous γ → (∀t,γ t∈D.atlas.leaf x) → ∀t,ContDiffAt ℝ ∞ γ t →
        DifferentiableAt ℝ (φ ∘ γ) t ∧ |deriv (φ ∘ γ) t|≤‖deriv γ t‖ ∧
          ∀c:ℝ,deriv γ t=c • n → deriv (φ ∘ γ) t=0) ∧
      ∀{R:ℝ},0<R → ∀(U:Set ℂ),IsOpen U → IsPreconnected U → ∀Y:C(ℂ,E3),
      (∀z,Y z∈D.atlas.leaf x) → (∀z∈U,P (Y z)=Complex.exp z*(R:ℂ) ∧ AnalyticAt ℝ (Y:ℂ→E3) z) →
      ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀z∈U,ContDiffAt ℝ ∞ (φ ∘ Y) z ∧
        let u:=H ∘ Y
        let W:=Real.sqrt (1+((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/‖Complex.exp z*(R:ℂ)‖^2)
        W*fderiv ℝ (φ ∘ Y) z 1= -σ*fderiv ℝ u z I ∧ W*fderiv ℝ (φ ∘ Y) z I=σ*fderiv ℝ u z 1 := by
  intro P H
  obtain ⟨j,Z,eq,geo⟩:=every_leaf_through_a_nonflat_height_of_an_arbitrary_original_blowdown_is_an_embedded_harmonic_conformal_unit_disk_in_three_space s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr nf
  have maps:(fun w:RiemannUnitDisk=>Z (w:ℂ))=Subtype.val ∘ j:=funext fun w=>(eq w).symm
  have emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)):=by
    change Topology.IsEmbedding (fun w:RiemannUnitDisk=>Z (w:ℂ))
    rw [maps]
    exact Topology.IsEmbedding.subtypeVal.comp j.isEmbedding
  have ran:range (fun w:complexUnitDisk=>Z (w:ℂ))=D.atlas.leaf x:=by
    change range (fun w:RiemannUnitDisk=>Z (w:ℂ))=_
    rw [maps,Set.range_comp,j.surjective.range_eq,image_univ,Subtype.range_val]
  obtain ⟨φ,f,an,rep,cont,law⟩:=embedded_disk_physical_flux_potential Z n flat.1 (D.atlas.leaf x) emb ran geo
  refine ⟨φ,cont,law,?_⟩
  intro R rp U op conn Y land info
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  exact connected_realized_log_sheet_flux n flat.1 Y Z f φ R 0 rp emb geo an (fun w hw=>by simpa only [add_zero] using rep w hw) Y.continuous (fun z=>ran ▸ land z) (H ∘ Y) U op conn
    (fun z hz=>⟨(info z hz).2.contDiffAt,((H.analyticAt _).comp (info z hz).2).contDiffAt⟩) (by
      intro z hz
      have e:= (dec (Y z)).symm
      rw [show concentrationPlaneProjection flat.1 (Y z)=_ from (info z hz).1] at e
      change Y z=concentrationPlaneInclusion flat.1 (Complex.exp z*(R:ℂ))+H (Y z) • n
      rwa [show H (Y z)=inner ℝ (Y z) n from real_inner_comm (Y z) n])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_actual_nonflat_primary_leaf_one_single_physical_conjugate_height_controls_the_signed_flux_on_all_connected_logarithmic_sheets
