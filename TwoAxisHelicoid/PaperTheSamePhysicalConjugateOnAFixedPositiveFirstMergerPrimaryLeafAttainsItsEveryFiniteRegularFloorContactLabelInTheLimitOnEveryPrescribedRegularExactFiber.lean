import TwoAxisHelicoid.PaperNearAnyRegularPointOfTheCentralPlaneEverySufficientlyLowSeedOfAFixedPrimaryLeafHasAnExactHorizontalGraphOfFixedRadiusPreservingItsGlobalConjugateUpToAQuarterOfItsOwnHeight
import TwoAxisHelicoid.PaperOnAPlaneWithFinitelyManyPhysicalSingularitiesLocalUniformConjugateTransportForcesOneJointContactOnEveryRegularExactFiberWheneverThereIsOneRegularContact
import TwoAxisHelicoid.PaperEveryConjugateWindowOnEitherFaceOfABoundedNonflatLeafOfAnArbitraryBlowdownHasAnActualRegularFiniteJointContact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff
/-- Every finite conjugate-height label seen at a single regular point of the bottom plane of this physical primary leaf is approached by actual points of that same leaf on every single prescribed regular vertical line. -/
theorem FirstMergerRawBlowdown.every_finite_joint_contact_label_of_one_fixed_physical_leaf_with_the_regular_central_plane_is_revisited_on_every_prescribed_regular_exact_fiber
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n x:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)
    (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(emb:Topology.IsEmbedding (fun v:complexUnitDisk=>Z (v:ℂ)))
    (ran:range (fun v:complexUnitDisk=>Z (v:ℂ))=D.atlas.leaf x)
    (geo:∀v∈complexUnitDisk,HarmonicAt Z v ∧ (inner ℝ (fderiv ℝ Z v 1) (fderiv ℝ Z v I)=0 ∧ ‖fderiv ℝ Z v 1‖=‖fderiv ℝ Z v I‖) ∧ Injective (fderiv ℝ Z v))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)(rep:∀v∈complexUnitDisk,(F v).re=inner ℝ n (Z v) ∧ (F v).im=φ (Z v)):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    let Λ:=D.atlas.leaf x
    let C:=closure ((fun y:E3=>(y,φ y)) '' Λ)
    ∀v:ℝ,(∃w∉D.P,H w=0 ∧ (w,v)∈C)→∀y∉D.P,H y=0→∃q:ℕ→E3,
        (∀i,q i∈Λ ∧ P (q i)=P y) ∧ Tendsto q atTop (𝓝 y) ∧ Tendsto (φ ∘ q) atTop (𝓝 v):=by
  intro P H Λ C v
  have positive:∀w∈Λ,0<H w:=by
    have all:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
    intro w hw
    change 0 < inner ℝ n w
    rw [real_inner_comm]
    exact all _ hw
  obtain ⟨p,q,holes⟩:=every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat
  have finite:(D.P∩{w:E3|H w=0}).Finite:=by
    apply (show ({0,p,q}:Set E3).Finite by simp).subset
    intro w hw
    have wh:inner ℝ w n=0:=(real_inner_comm n w).trans hw.2
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using holes w hw.1 wh
  apply a_joint_conjugate_contact_with_any_regular_point_of_a_finitely_punctured_plane_propagates_to_every_regular_exact_fiber_of_that_plane flat.1 Λ D.P φ v finite
  intro w reg height joint
  obtain ⟨η,ρ,δ,ep,rp,dp,charts⟩:=D.low_seeds_of_one_fixed_primary_leaf_at_any_regular_face_point_give_uniform_exact_projected_graphs_preserving_their_global_conjugate_up_to_a_quarter_of_the_seed_height flat reg xr Z F φ emb ran geo an rep
  refine ⟨ρ,rp,uniform_low_projection_charts_with_conjugate_error_proportional_to_seed_height_propagate_each_joint_contact_to_all_neighboring_exact_fibers flat.1 Λ φ ep dp joint height positive ?_⟩
  intro p pl near ph low u inside
  obtain ⟨G,_,proj⟩:=charts p pl near ph low
  let b:ball (P p) ρ:=⟨u,inside⟩
  obtain ⟨land,eq,_,bound,diff⟩:=proj b
  exact ⟨G b,land,eq,bound,diff⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_finite_joint_contact_label_of_one_fixed_physical_leaf_with_the_regular_central_plane_is_revisited_on_every_prescribed_regular_exact_fiber
