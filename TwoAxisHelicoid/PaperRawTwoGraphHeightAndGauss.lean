import TwoAxisHelicoid.PaperHalfplaneTwistingLevelSide
import TwoAxisHelicoid.PaperPhysicalTwistingLogCover
import TwoAxisHelicoid.PaperRecoveredStrictGraphHeightProper
import TwoAxisHelicoid.PaperRawNormalCapGaussPole
import TwoAxisHelicoid.PhysicalHeightConjugate

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Function Metric
open scoped Topology Manifold ContDiff

/-- Once two actual ordered graphs cover the bounded-height end, the
height and Gauss statements concern the very same conformal end of the
given surface and the user's specified unit normal. -/
theorem raw_graph_pair_height_and_gauss {M : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (pair : HasPhysicalTwistingGraphPair M) :
    letI := S
    ∃ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      let Y := (fun x : M => WithLp.ofLp (x:E3)) ∘ E.coord.symm
      (MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 ∧
       meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ)) ∧
      ¬ MeromorphicAt (immersionGaussMap Y) 0 ∧
      ((∃ ν C : ℝ, ν < 1 ∧ 0 ≤ C ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
        ν ≤ |(N (E.coord.symm z:E3)) 2| → |chartGaussianCurvature Y z| ≤ C) →
        MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
          meromorphicOrderAt (immersionGaussLogDerivative Y) 0 = ((-2:ℤ):WithTop ℤ)) := by
  let _ := S
  let _ := hS.1
  obtain ⟨A,j,u,sm,graph,slope,turn,cover⟩ := pair
  obtain ⟨K,kc,_,W,data,forms⟩ := paper_height_conjugate_on_raw_end hM normal hS
  obtain ⟨a,le,away⟩ := log_graph_avoids_compact_core kc A
  let shift : ℂ := ((a+1 : ℝ) : ℂ)
  let Q := fun i : Bool => fun z : ℂ => j i (z+shift)
  have inside (z : ℂ) (hz : 0 ≤ z.re) : a < (z+shift).re := by
    rw [add_re,show shift.re = a+1 from rfl]
    linarith
  have cQ (i : Bool) (z : ℂ) (hz : 0 ≤ z.re) : ContinuousAt (Q i) z :=
    (log_graph_param_continuousAt (sm i) (graph i) (z+shift)
      (le.trans_lt (inside z hz))).comp (f:=fun w : ℂ => w+shift) (x:=z)
        (continuousAt_id.add continuousAt_const)
  have wk (i : Bool) (z : ℂ) (hz : a < z.re) : j i z ∉ K :=
    away (j i) (u i) z hz (graph i z (le.trans_lt hz))
  have real (i : Bool) (z : ℂ) (hz : a < z.re) : (W (j i z)).re = u i z+0 := by
    rw [(data _ (wk i z hz)).1,add_zero]
    exact congrFun (graph i z (le.trans_lt hz)) 2
  have sm' (i : Bool) := fun (z : ℂ) (hz : a < z.re) => sm i z (le.trans_lt hz)
  have dir (i : Bool) : (∀ x : ℝ, a<x → StrictMono (fun t : ℝ => u i ⟨x,t⟩)) ∨
      (∀ x : ℝ, a<x → StrictAnti (fun t : ℝ => u i ⟨x,t⟩)) := by
    rcases turn i with up|dn
    · exact Or.inl (fun x hx => up x (le.trans_lt hx))
    · exact Or.inr (fun x hx => dn x (le.trans_lt hx))
  have quality (i : Bool) : InjOn (W ∘ Q i) {z : ℂ | 0 ≤ z.re} ∧
      ∀ B : ℝ, ∃ T : ℝ, ∀ z : ℂ, 0 ≤ z.re → T < ‖z‖ → B ≤ ‖(W ∘ Q i) z‖ :=
    recovered_raw_height_proper_on_strict_graph hM normal hS a 0 (j i) (u i)
      (sm' i) (fun z hz => graph i z (le.trans_lt hz)) (fun z hz => slope i z (le.trans_lt hz))
      (dir i) W (fun z hz => (data _ (wk i z hz)).2) (real i)
  have onM (z : ℂ) (hz : a < z.re) : coordinateToEuclidean (logarithmicGraph (u false) z) ∈ M := by
    rw [←graph false z (le.trans_lt hz)]
    exact (j false z).2
  obtain ⟨d0,onto,_,_⟩ := raw_graph_complex_height_profiles (W:=W ∘ j false) hM a 0
    (sm' false) onM (dir false) (real false)
  have cw : ContinuousOn (W ∘ Q false) {z : ℂ | 0 ≤ z.re} := by
    intro z hz
    exact ((data _ (wk false _ (inside z hz))).2.continuousAt.comp (f:=Q false) (x:=z)
      (cQ false z hz)).continuousWithinAt
  have side := halfplane_twisting_level_side (W ∘ Q false) cw (quality false).1 d0 onto
  obtain ⟨s,hs⟩ := hM
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let k : s.carrier ≃ₜ M := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have off : ∀ᶠ x : M in cocompact M, x ∉ K := kc.compl_mem_cocompact
  obtain ⟨E,hE,_,_,hm,ho⟩ := height_double_pole_of_two_level_sheets s.modelTorus
    (k.symm.trans s.topologicalType) W (off.mono fun x hx => (data x hx).2) (fun x => (x:E3) 2)
    (b:=0) (off.mono fun x hx => by simpa using (data x hx).1.symm) Q
    (fun i z hz => (cQ i z hz).continuousWithinAt)
    (translated_log_graph_coverage ⟨s,hs⟩ graph cover a) (fun i => (quality i).2) (quality true).1 side
  let Y := (fun x : M => WithLp.ofLp (x:E3)) ∘ E.coord.symm
  have target : E.coord.target ∈ 𝓝[≠] (0 : ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have eq : deriv (W ∘ E.coord.symm) =ᶠ[𝓝[≠] (0:ℂ)] (fun z => immersionComplexCoefficient Y z 2) := by
    filter_upwards [target,E.from_zero.eventually kc.compl_mem_cocompact] with z hz hk
    exact ((forms E.coord hE z hz hk).deriv).trans
      ((paper_chart_coefficients_actual ⟨s,hs⟩ hS normal.continuous normal.unit E.coord hE z hz).1.self_of_nhds)
  have actual := hm.congr eq
  have ord : meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ) :=
    (meromorphicOrderAt_congr eq).symm.trans ho
  exact ⟨E,hE,⟨actual,ord⟩,raw_height_pole_forces_essential_gauss ⟨s,hs⟩ normal hS E hE actual ord,
    raw_height_and_normal_cap_curvature_force_log_gauss_double_pole ⟨s,hs⟩ normal hS E hE actual ord⟩

end TwoAxisHelicoid.Paper
