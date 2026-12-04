import TwoAxisHelicoid.PaperSingleCompactPieceHalfturn
import TwoAxisHelicoid.PaperCoordinateOffPlaneSingleGeometry
import TwoAxisHelicoid.TwoAxisUnconditionalCM4
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- If the support plane in the isolated-origin case contains both original
axes, the rest of the third axis misses the entire spatial limit. Along
each compact subset of that punctured axis, an actual positive-radius
tube is eventually empty of the original rescaled surfaces. -/
theorem isolated_origin_axial_flat_plane_forces_third_axis_tube_exclusion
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
    (flat:IsFlatBlowdownPlane A (coordinateToEuclidean ![0,1,0]) 0) :
    (∀ t:ℝ,t≠0 → coordinateToEuclidean ![0,t,0]∉L) ∧
    (∀ T:Set ℝ,IsCompact T → 0∉T → ∃ ε:ℝ,0<ε ∧ ∀ᶠ j in atTop,
      ∀ p:s.carrier,∀ t∈T,ε≤dist (a j • coordinateToEuclidean (s.position p)) (coordinateToEuclidean ![0,t,0])) := by
  let v (t:ℝ) := coordinateToEuclidean ![0,t,0]
  have nonsing(t:ℝ)(ht:t≠0):v t∉S:=by
    intro hs
    have h:v t=0:=iso hs
    exact ht (by simpa [v,coordinateToEuclidean] using congrArg (fun z:E3=>z 1) h)
  have noDouble:∀ y∈L,inner ℝ y (v 1)≠0 → ¬HasDoubleNormalSheets s N a l S L y :=
    (OffPlaneGeometry.isolated_origin_flat_plane_excludes_off_plane_double_points paper_unconditional_one_sided_disk_estimate
      paper_unconditional_two_near_sheets_estimate s horizontal vertical nc unit orth a shrinks finer A iso nonsing blowup regular hits outside flat).1
  have absent(t:ℝ)(tn:t≠0):v t∉L:=by
    intro member
    let K:Set E3:={v t}
    have reg:K⊆L \ S:=by rintro y (rfl: y=v t);exact ⟨member,nonsing t tn⟩
    have cross:inner ℝ (v t) (v 1)=t:=by
      simp [v,PiLp.inner_apply,Fin.sum_univ_succ]
    have single:∀ y∈K,¬HasDoubleNormalSheets s N a l S L y:=by
      rintro y (rfl : y=v t)
      exact noDouble _ member (by rw [cross];exact tn)
    have room:|t|/2 < |t|:=half_lt_self (abs_pos.mpr tn)
    have inside:K⊆ball (v t) (|t|/2):=singleton_subset_iff.mpr (mem_ball_self (half_pos (abs_pos.mpr tn)))
    have impossible:=two_axis_single_compact_piece_in_axial_ball_has_no_rotated_pair s horizontal vertical finer shrinks
      A (K:=K) isCompact_singleton isPreconnected_singleton reg (fun z h=>regular z (reg h).2) (fun z h=>hits z (reg h).1)
      N nc unit orth single room inside (mem_singleton (v t))
    apply impossible
    change halfTurnY_E3 (v t)=v t
    change halfTurnY_E3 (coordinateToEuclidean ![0,t,0])=coordinateToEuclidean ![0,t,0]
    rw [halfTurnY_E3_coord]
    congr 1
    ext i
    fin_cases i <;> simp [halfTurnY]
  refine ⟨absent,?_⟩
  intro T tc avoids
  have cv:Continuous v := coordinateToEuclidean.continuous.comp (continuous_pi (fun i=>by
    fin_cases i
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const))
  let K:=v '' T
  have kc:IsCompact K:=tc.image cv
  have away:∀ z∈K,z∉L:=by rintro _ ⟨t,ht,rfl⟩;exact absent _ (fun h=>avoids (h ▸ ht))
  obtain ⟨U,op,sub,good⟩:=compact_eventual_physical_neighborhood (l:=atTop) kc
    (H:=fun (j:ℕ) y=>∀p:s.carrier,a j • coordinateToEuclidean (s.position p)≠y) (by
      intro z hz
      obtain ⟨V,vn,ev⟩:=outside z (away z hz)
      obtain ⟨r,rp,ballsub⟩:=Metric.mem_nhds_iff.mp vn
      exact ⟨r,rp,ev.mono (fun j out y hy p eq=>out p (eq ▸ ballsub hy))⟩)
  obtain ⟨ε,ep,tube⟩:=kc.exists_thickening_subset_open op sub
  refine ⟨ε,ep,good.mono ?_⟩
  intro j miss q t ht
  by_contra! inside
  exact miss _ (tube (Metric.mem_thickening_iff.mpr ⟨v t,mem_image_of_mem v ht,inside⟩)) q rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_origin_axial_flat_plane_forces_third_axis_tube_exclusion
