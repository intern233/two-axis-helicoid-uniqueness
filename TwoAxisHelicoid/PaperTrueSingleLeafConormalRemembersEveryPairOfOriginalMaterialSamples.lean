import TwoAxisHelicoid.PaperConjugateLimitPatchDerivative
import TwoAxisHelicoid.PaperPhysicalSingleSignedNormal
import TwoAxisHelicoid.PaperSingleLeafGlobalConjugateLimit
import TwoAxisHelicoid.PaperRobustSeedNormalContinuity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every pair of physical approximating seed sequences has the same
relative limit for the prescribed original end companion. -/
def OriginalEndCompanionTrace (s:PaperSurface)(a:ℕ→ℝ)(l:Ultrafilter ℕ)
    (Y:s.carrier→RawSpatialCoordinates)(U:Set E3)(F:E3→RawSpatialCoordinates):Prop:=
  ∀(y z:E3),y∈U→z∈U→∀(p q:ℕ→s.carrier),
    Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 y)→
    Tendsto (fun j=>a j • coordinateToEuclidean (s.position (q j))) (l:Filter ℕ) (𝓝 z)→
    Tendsto (fun j=>a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (q j))) (l:Filter ℕ)
      (𝓝 (coordinateToEuclidean (F y)-coordinateToEuclidean (F z)))

variable {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ y ∈ L, ∀ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ y ∉ L, ∃ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∀ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∉ V)
    {x : E3} (xr : x ∈ L \ S)


variable (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖ = 1)
    (orth : ∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q) = 0)

include finer regular hits outside nc unit orth xr in
/-- A single-valued physical conjugate on the entire connected regular leaf
away from zero. Its differential in every actual limit chart is the conormal
one-form computed from the same globally continuous choice of unit normal. -/
theorem BlowdownRegularAtlas.single_leaf_exact_spatial_conormal_with_original_traces
    (single : ∀ y ∈ A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y)
    (small : Tendsto a atTop (𝓝 0))
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) :
    let U := A.leaf x \ {0}
    ∃ (V : E3 → E3) (F : E3 → RawSpatialCoordinates), OriginalEndCompanionTrace s a l Y U F ∧ ContinuousOn V U ∧ ContinuousOn F U ∧
      (∀ y ∈ U, ‖V y‖ = 1) ∧
      (∀ y (h : y ∈ U), let n := euclideanUnitChartNormal (A.patches y (A.leaf_subset_regular xr h.1)).position 0
        V y = n ∨ V y = -n) ∧
      ∀ y (Q : ActualRegularLimitPatch s a l L y) z, z ∈ ball 0 (1/4096) →
        (∀ᶠ w in 𝓝 z, coordinateToEuclidean (Q.position w) ∈ U) →
        HasFDerivAt (fun w => F (coordinateToEuclidean (Q.position w)))
          (-((rawCrossContinuous (surfaceCartesianEquiv (V (coordinateToEuclidean (Q.position z))))).comp
            (fderiv ℝ Q.position z))) z := by
  classical
  intro U
  rcases U.eq_empty_or_nonempty with empty|⟨p,pu⟩
  · refine ⟨fun _ => 0,fun _ => 0,fun y _ hy => (empty ▸ hy : y ∈ (∅:Set E3)).elim,continuous_const.continuousOn,continuous_const.continuousOn,
      fun y hy => (empty ▸ hy : y∈(∅:Set E3)).elim,fun y hy => (empty ▸ hy : y∈(∅:Set E3)).elim,?_⟩
    exact fun _ Q z _ inU => (empty ▸ inU.self_of_nhds : coordinateToEuclidean (Q.position z) ∈ (∅:Set E3)).elim
  let RR := coordinateToEuclidean ∘ R
  have obtainNormal (y : U) := A.single_leaf_signed_normal_limit finer regular hits outside
    (A.leaf_subset_regular xr y.2.1) N nc unit orth (single y y.2.1) RR rc ru ro
  choose n alt nu law using obtainNormal
  let V := fun z : E3 => if h : z ∈ U then n ⟨z,h⟩ else 0
  have V_eq (z : U) : V z = n z := dite_eq_left z.2
  let X := fun j q => a j • coordinateToEuclidean (s.position q)
  have seeds (y : E3) (yu : y ∈ U) : ∃ γ : ℕ → s.carrier, Tendsto (fun j => X j (γ j)) (l : Filter ℕ) (𝓝 y) := by
    obtain ⟨γ,cv⟩ := local_set_hits_have_full_converging_selection X (hits y (A.leaf_subset_regular xr yu.1).1)
    exact ⟨γ,cv.mono_left finer⟩
  have vc : ContinuousOn V U := continuousOn_chosen_physical_limit (l:=(l:Filter ℕ)) X RR U V seeds
    (fun y yu => by simpa only [V,dite_eq_left yu] using law ⟨y,yu⟩)
  obtain ⟨b,f,_,_,conv,_,fc⟩ := A.single_leaf_global_companion_limit finer regular hits xr N nc unit orth
    single small K ck Y R companion ⟨p,pu⟩
  let F := fun z : E3 => if h : z ∈ U then surfaceCartesianEquiv (f ⟨z,h⟩) else 0
  have fc' : ContinuousOn F U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have same : U.domRestrict F = surfaceCartesianEquiv ∘ f := funext fun z => dite_eq_left z.2
    rw [same]
    exact surfaceCartesianEquiv.continuous.comp fc
  have trace : OriginalEndCompanionTrace s a l Y U F := by
    intro y z yu zu p₁ p₂ cv₁ cv₂
    have hp:=conv ⟨y,yu⟩ p₁ cv₁
    have hq:=conv ⟨z,zu⟩ p₂ cv₂
    simpa only [sub_sub_sub_cancel_right,F,dite_eq_left yu,dite_eq_left zu,surfaceEuclidean_toCartesian] using hp.sub hq
  refine ⟨V,F,trace,vc,fc',fun y yu => (V_eq ⟨y,yu⟩).symm ▸ nu ⟨y,yu⟩,
    fun y yu => (V_eq ⟨y,yu⟩).symm ▸ alt ⟨y,yu⟩,?_⟩
  intro y Q z hz within
  let q : U := ⟨coordinateToEuclidean (Q.position z),within.self_of_nhds⟩
  apply actual_companion_limit_has_conormal_derivative Q hz (small.mono_left finer) A.positive q.2.2
    K ck Y R companion (V q) (by rw [V_eq];exact law q) b _
  filter_upwards [within,isOpen_ball.mem_nhds hz] with w wu wd
  let u : U := ⟨coordinateToEuclidean (Q.position w),wu⟩
  have cv : Tendsto (fun j => X j (Q.parameter j w)) (l:Filter ℕ) (𝓝 (u:E3)) := by
    simpa only [X,Function.comp_def,map_smul] using coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at wd)
  have cf := surfaceCartesianEquiv.continuous.continuousAt.tendsto.comp (conv u (fun j => Q.parameter j w) cv)
  simpa only [Function.comp_def,F,dite_eq_left wu,map_sub,map_smul,surfaceCartesian_toEuclidean,u] using cf
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_leaf_exact_spatial_conormal_with_original_traces

