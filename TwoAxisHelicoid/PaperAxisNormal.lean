import TwoAxisHelicoid.PaperAxisNormalRadial
import TwoAxisHelicoid.PaperGivenNormalHalfTurns
import TwoAxisHelicoid.ContinuousEvenSign

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Real Set Function Filter Topology Metric Bornology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The signed reference normal has precisely the normal action of
Schwarz reflection in the horizontal axis. -/
theorem axisReferenceNormal_negative (σ θ:ℝ) :
    WithLp.ofLp (axisReferenceNormal σ (-θ))=
      -halfTurnX (WithLp.ofLp (axisReferenceNormal σ θ)) := by
  ext j
  fin_cases j <;> simp [axisReferenceNormal,halfTurnX]

/-- Actual normal asymptotics along the entire vertical axis, with one
orientation sign valid at both ends, for the given original graph. -/
theorem original_paper_axis_normal_asymptotic {M K:Set E3} {W:Set (ℝ × ℝ)}
    {u:ℝ × ℝ → ℝ} {p:ℝ} (hp:p≠0)
    (graph:OriginalGraphWitness M p K W u) (hM:IsEmbeddedMinimalPuncturedTorus M)
    (tails:HasConnectedCompactTails M) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1)
    (vertical:x3Axis⊆M) (horizontal:x1Axis⊆M) :
    ∃ ε:ℝ,(ε=1 ∨ ε= -1) ∧
      Tendsto (fun s:ℝ => N (coordinateToEuclidean ![0,0,s])-
        (ε*Real.sign p) • coordinateToEuclidean ![sin (s/p),-cos (s/p),0])
        (cobounded ℝ) (𝓝 0) := by
  let n:=fun s:ℝ => N (coordinateToEuclidean ![0,0,s])
  let ν:=fun s:ℝ => axisReferenceNormal (Real.sign p) (s/p)
  let d:=fun s:ℝ => fderiv ℝ u (0,s/p) (1,0)
  let t:=fun s:ℝ => ⟪n s,ν s⟫
  have axis (s:ℝ):coordinateToEuclidean ![0,0,s]∈M:=vertical ⟨s,rfl⟩
  have cn:Continuous n:=normal.comp_continuous (by fun_prop) axis
  have cν:Continuous ν:=by dsimp [ν,axisReferenceNormal];fun_prop
  have ct:Continuous t:=cn.inner cν
  have turns:∀ s:ℝ,WithLp.ofLp (n (-s))= -halfTurnX (WithLp.ofLp (n s)) := by
    intro s
    apply (paper_given_normal_half_turns hM hS normal unit horizontal vertical).1
      _ (axis s) _ (axis (-s))
    ext j
    fin_cases j <;> simp [halfTurnX]
  have even:∀ s,t (-s)=t s := by
    intro s
    have nv:WithLp.ofLp (ν (-s))= -halfTurnX (WithLp.ofLp (ν s)) := by
      simpa only [ν,neg_div] using axisReferenceNormal_negative (Real.sign p) (s/p)
    simp only [t,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rw [turns,nv]
    simp [dotProduct,Fin.sum_univ_three,halfTurnX]
  have sign:(Real.sign p)^2=1 := by
    rcases Real.sign_apply_eq_of_ne_zero p hp with hs|hs <;> rw [hs] <;> norm_num
  have zero:=original_paper_graph_zero_on_far_axis tails hp graph vertical
  have slopes:Tendsto d (cobounded ℝ) (𝓝 0):=
    original_paper_graph_axis_radial_derivative hp graph (zero.mono fun _ h => h.1)
  have tilt:∀ᶠ s:ℝ in cobounded ℝ,t s≠0 ∧
      ∀ ε:ℝ,ε^2=1 → 0<ε*t s → ‖n s-ε • ν s‖≤2*|d s| := by
    filter_upwards [zero] with s hs
    exact horizontal_normal_radial_tilt sign (unit _ (axis s))
      (paper_vertical_axis_normal_horizontal hM hS normal unit vertical s)
      (paper_axis_graph_radial_normal hp graph hM hS normal unit hs.1 hs.2)
  obtain ⟨ε,hε,positive⟩:=continuous_even_nonzero_infinity_signed ct even
    (tilt.mono fun _ h => h.1)
  have εsq:ε^2=1:=by rcases hε with rfl|rfl <;> norm_num
  have distance:Tendsto (fun s => ‖n s-ε • ν s‖) (cobounded ℝ) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [tilt,positive] with s hs hp
      exact hs.2 ε εsq hp
    · simpa only [abs_zero,mul_zero] using slopes.abs.const_mul 2
  refine ⟨ε,hε,?_⟩
  have limit:=tendsto_zero_iff_norm_tendsto_zero.mpr distance
  simpa only [n,ν,axisReferenceNormal,smul_smul] using limit

/-- Literal Lemma 5.2 for an arbitrary specified normal and its induced
complex atlas, without an additional asymptotic orientation premise. -/
theorem paper_lemma_5_2 {M:Set E3} {p:ℝ} (standard:InStandardPosition M p)
    {N:E3 → E3} {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1) :
    ∃ ε:ℝ,(ε=1 ∨ ε= -1) ∧
      Tendsto (fun s:ℝ => N (coordinateToEuclidean ![0,0,s])-
        (ε*Real.sign p) • coordinateToEuclidean ![sin (s/p),-cos (s/p),0])
        (cobounded ℝ) (𝓝 0) := by
  have hM:=standard.1.1
  obtain ⟨s,hs⟩:=hM
  have emb:IsEmbedding (coordinateToEuclidean∘s.position):=
    surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  let j:s.carrier ≃ₜ M:=emb.toHomeomorph.trans (Homeomorph.setCongr hs)
  have tails:HasConnectedCompactTails M:=homeomorphic_punctured_surface_connected_tails
    (0:PeriodTorus s.modelTorus) (j.symm.trans s.topologicalType)
  obtain ⟨K,W,u,graph⟩:=standard.2.2.1
  exact original_paper_axis_normal_asymptotic standard.2.1 graph standard.1.1 tails hS normal unit
    standard.2.2.2.1 standard.2.2.2.2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_paper_axis_normal_asymptotic
#print axioms TwoAxisHelicoid.Paper.paper_lemma_5_2
