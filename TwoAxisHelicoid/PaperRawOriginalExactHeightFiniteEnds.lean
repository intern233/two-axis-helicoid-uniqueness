import TwoAxisHelicoid.PaperRawNoncompactifiablePlaneLineSections
import TwoAxisHelicoid.PaperSignedHeightExceptionalValues
import TwoAxisHelicoid.PaperConjugateFiniteEndpointTiltCollapse
import TwoAxisHelicoid.PaperRegularOriginalExactSliceTilt
import TwoAxisHelicoid.PaperNoncompactifiableIsolatedBlowdownPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

set_option maxHeartbeats 800000

/-- At an isolated-origin blowdown of an arbitrary original surface with
a noncompactifiable end, every nonhorizontal leaf admits a global physical conormal such that
each finite conjugate endpoint of a regular horizontal section lifts to genuine
exact-height points on the original surfaces, with large rescaled radii and small weighted tilt. -/
theorem raw_finite_conjugate_end_yields_exact_height_small_tilt_on_original
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∃n:E3, ‖n‖=1 ∧ ∀ x∈L \ P,
      let E := {w:E3 | inner ℝ w n = inner ℝ x n} \ P
      A.leaf x ≠ E →
      ∀ xr : x∈L \ P,
        letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
        ∃ h : FilledLeafExactConormal (A.leaf x) P, ∃ B : Set ℝ, B.Countable ∧
          ∀ c∉B, ∀ p : (fun q : RemovableLeafPoint (A.leaf x) P => inner ℝ q.position n) ⁻¹' {c},
            let D := connectedComponent p
            let v := fun q : D => surfaceCartesianEquiv n ⬝ᵥ h.primitive q.val.val
            IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
              (∃ e : ℝ ≃ₜ D, IsClosedEmbedding (fun t => (e t).val.val.position) ∧ IsProperMap (fun t => (e t).val.val.position)) ∧
              (∀ b∈closure (range v), b∉range v → ∀ R ε δ : ℝ, 0<ε → 0<δ → ∃ q : D,
                |v q-b|<δ ∧ R < ‖q.val.val.position‖ ∧
                  ∀ η>0, ∀ᶠ j in (l:Filter ℕ), ∃ w:s.carrier,
                    let X := coordinateToEuclidean (s.position w)
                    dist (a j • X) q.val.val.position<η ∧ inner ℝ (a j • X) n = c ∧
                    R<‖a j • X‖ ∧ (1+‖a j • X‖) * ‖coordinateToEuclidean
                      (surfaceCartesianEquiv (N X) ⨯₃ surfaceCartesianEquiv n)‖ < ε) := by
  obtain ⟨n,un,planes,_⟩ := raw_no_conformal_fill_forces_parallel_double_planes_at_isolated_origin
    s hs normal hS no finer shrinks A iso regular hits outside
  obtain ⟨nc,unit,orth⟩ := original_geometric_normal_in_physical_chart s hs normal
  let V := N ∘ coordinateToEuclidean ∘ s.position
  refine ⟨n,un,?_⟩
  intro x xr E notplane
  have single (y : E3) (yl : y∈A.leaf x) : ¬ HasDoubleNormalSheets s V a l P L y := by
    intro doub
    have eq := (A.leaf_eq_or_disjoint x y).resolve_right (fun dis => disjoint_left.mp dis yl (A.mem_leaf_self y))
    have pl := eq.trans (planes y doub)
    have hx : x∈{w:E3 | inner ℝ w n = inner ℝ y n} \ P := pl ▸ A.mem_leaf_self x
    apply notplane
    have same : inner ℝ x n = inner ℝ y n := hx.1
    simpa only [E,same] using pl
  intro proof
  let C := A.removableLeafChartCore finer regular proof
  let _ := C.toTopologicalSpace
  let _ := (A.removableLeaf_connected_countable finer regular proof).1
  let _ := (A.removableLeaf_connected_countable finer regular proof).2.2
  obtain ⟨h,B,count,lines⟩ := A.single_filled_generic_physical_slices_are_proper_lines finer regular hits outside proof
    V nc unit orth single shrinks n (fun y hy => by rw [show y=0 from iso hy,inner_zero_left]) planes
  let m := surfaceCartesianEquiv n
  let u := fun q : RemovableLeafPoint (A.leaf x) P => inner ℝ q.position n
  let w := fun q => m ⬝ᵥ h.primitive q
  have same (q : RemovableLeafPoint (A.leaf x) P) : m ⬝ᵥ q.cartesian = u q := by
    rw [←disk_cartesian_inner]
    exact real_inner_comm q.position n
  have an := A.filled_leaf_actual_signed_height_pairs finer regular proof h m
  rw [funext same] at an
  obtain ⟨D,dc,coords⟩ := an.countable_exceptional_values
  refine ⟨h,B ∪ D,count.union dc,?_⟩
  intro c outside' p K v
  obtain ⟨ve,conv,e,closedLine,proper⟩ := lines c (fun hc => outside' (Or.inl hc)) p
  refine ⟨ve,conv,⟨e,closedLine,proper⟩,?_⟩
  let T := connectedComponent p
  let j := fun q : T => q.val.val
  let _ : Nonempty T := ⟨⟨p,mem_connectedComponent⟩⟩
  have cj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  have physical : IsProperMap (RemovableLeafPoint.position ∘ j) := by
    have hp := proper.comp e.symm.isProperMap
    simpa only [Function.comp_def,Homeomorph.apply_symm_apply,j] using! hp
  have eq : (fun q : RemovableLeafPoint (A.leaf x) P => (m ⬝ᵥ q.cartesian,m ⬝ᵥ h.primitive q)) = (fun q => (u q,w q)) :=
    funext fun q => Prod.ext (same q) rfl
  have lev (q:T) : m ⬝ᵥ (j q).cartesian=c := (same (j q)).trans q.val.property
  have localPair (q:T) := coords c (fun hc => outside' (Or.inr hc)) (j q) q.val.property
  have tiltEnd := A.finite_end_of_true_conjugate_forces_weighted_tilt_collapse finer regular proof h m T j c cj lev
    (fun q => eq ▸ localPair q) ve conv physical
  intro b bc miss R ε δ ep dp
  obtain ⟨q,near,far,tilt⟩ := tiltEnd b bc miss (max R 0 + 1) (ε/2) δ (half_pos ep) dp
  have qr : (j q).position∈A.leaf x := by
    rcases (j q).lies with leaf|⟨sing,_⟩
    · exact leaf
    · have zero : (j q).position=0 := iso sing
      rw [zero,norm_zero] at far
      linarith only [far,le_max_right R 0]
  have farR : R+1<‖(j q).position‖ := lt_of_le_of_lt (add_le_add (le_max_left R 0) le_rfl) far
  refine ⟨q,near,by linarith only [farR],?_⟩
  intro η ηp
  have hN : IsGeometricUnitNormalField s.image N := hs.symm ▸ normal
  have original := A.original_realizes_exact_height_and_tilt_at_regular_chart finer proof regular hits outside hN
    h (j q) qr (single _ qr) (fun z:E3 => inner ℝ z n) (continuous_id.inner continuous_const) w (localPair q)
    m (min η 1) (lt_min ηp zero_lt_one) (ε/2) (half_pos ep)
  filter_upwards [original] with i oi
  obtain ⟨t,loc,ht,small⟩ := oi
  let Z := a i • coordinateToEuclidean (s.position t)
  have nearOne : dist Z (j q).position<1 := lt_of_lt_of_le loc (min_le_right ..)
  have lower := abs_le.mp (abs_norm_sub_norm_le Z (j q).position)
  rw [dist_eq_norm] at nearOne
  have rt : R<‖Z‖ := by linarith only [lower.1,nearOne,farR]
  refine ⟨t,lt_of_lt_of_le loc (min_le_left ..),ht.trans q.val.property,rt,?_⟩
  have bound := (abs_lt.mp small).2
  change (1+‖Z‖) * ‖coordinateToEuclidean (surfaceCartesianEquiv (N (coordinateToEuclidean (s.position t))) ⨯₃ m)‖ < ε
  linarith only [bound,tilt]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_finite_conjugate_end_yields_exact_height_small_tilt_on_original
