import TwoAxisHelicoid.PaperFCSGroundStateEnergy
import TwoAxisHelicoid.Vendor.Plateau.Topology.MetricSpace.Lipschitz

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Metric Topology
open scoped Topology ContDiff NNReal

/-- Truncate one compact distance ball in a conformal domain, extended by
zero across its boundary. The Euclidean gradient bound is independent of the
support and of how the reciprocal metric density varies there. -/
theorem fcs_distance_cutoff_for_one_compact_ball {U : Set ℂ} (ou : IsOpen U) {h D : ℂ→ℝ}
    (hp : ∀ z∈U, 0<h z)
    (slope : ∀ z∈U, ∃ O∈𝓝 z, ∀ x∈O, ∀ y∈O,
      dist (D x) (D y)≤(2/h z)*dist x y) {R : ℝ} (rp : 0<R) (compact:IsCompact {z:ℂ|z∈U ∧ D z≤2*R}) :
    ∃ f : ℂ→ℝ, (∃ C : ℝ≥0, LipschitzWith C f) ∧ HasCompactSupport f ∧ tsupport f⊆U ∧
      (∀ z,0≤f z ∧ f z≤1) ∧ (∀ z∈U,D z≤R → f z=1) ∧
      ∀ z∈U, h z^2*planeGradientSq f z≤8/R^2 := by
  classical
  let clip := fun t : ℝ => min (max t 0) 1
  have cl : LipschitzWith 1 clip := (LipschitzWith.id.max_const 0).min_const 1
  let f := U.indicator (fun z => clip (2-D z/R))
  have sc : tsupport f⊆{z : ℂ | z∈U ∧ D z≤2*R} := by
    apply closure_minimal _ compact.isClosed
    intro z hz
    by_cases u : z∈U
    · refine ⟨u,?_⟩
      by_contra! lt
      have far : 2-D z/R≤0 := by have := (le_div_iff₀ rp).mpr lt.le;linarith
      exact hz (by simp [f,u,clip,max_eq_right far])
    · exact (hz (by simp [f,u])).elim
  have comp : HasCompactSupport f := compact.of_isClosed_subset (isClosed_tsupport _) sc
  have sub : tsupport f⊆U := fun z mem => (sc mem).1
  let L (z : ℂ) := (2/h z)/R
  have nonneg (z : ℂ) (u : z∈U) : 0≤L z := div_nonneg (div_nonneg (by norm_num) (hp z u).le) rp.le
  have derivativeBound (z : ℂ) (u : z∈U) : ∃ O∈𝓝 z, LipschitzOnWith ⟨L z,nonneg z u⟩ f O := by
    obtain ⟨V,hV,localBound⟩ := slope z u
    refine ⟨V∩U,inter_mem hV (ou.mem_nhds u),LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)⟩
    simp only [f,indicator_of_mem hx.2,indicator_of_mem hy.2]
    have contract := cl.dist_le_mul (2-D x/R) (2-D y/R)
    simp only [NNReal.coe_one,one_mul] at contract
    calc
      dist (clip (2-D x/R)) (clip (2-D y/R)) ≤ dist (2-D x/R) (2-D y/R) := contract
      _ = dist (D x) (D y)/R := by
        rw [Real.dist_eq,Real.dist_eq,show (2-D x/R)-(2-D y/R)=-(D x-D y)/R by ring,
          abs_div,abs_neg,abs_of_pos rp]
      _ ≤ ((2/h z)*dist x y)/R := div_le_div_of_nonneg_right (localBound x hx.1 y hy.1) rp.le
      _ = L z*dist x y := by dsimp [L];ring
  have loc : LocallyLipschitzOn U f := by
    intro z u
    obtain ⟨O,openO,lo⟩ := derivativeBound z u
    exact ⟨_,O,mem_nhdsWithin_of_mem_nhds openO,lo⟩
  refine ⟨f,loc.exists_lipschitzWith_of_hasCompactSupport ou comp sub,comp,sub,?_,?_,?_⟩
  · intro z
    by_cases u : z∈U
    · simp only [f,indicator_of_mem u,clip]
      exact ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
    · simp [f,u]
  · intro z u dz
    have high : 1≤2-D z/R := by have := (div_le_one rp).mpr dz;linarith
    simp [f,u,clip,max_eq_left (zero_le_one.trans high),min_eq_right high]
  · intro z u
    obtain ⟨O,hm,lip⟩ := derivativeBound z u
    have bound := norm_fderiv_le_of_lipschitzOn ℝ hm lip
    have one (v : ℂ) (unit : ‖v‖=1) : (h z*planePartial v f z)^2≤(2/R)^2 := by
      have part := (fderiv ℝ f z).le_opNorm v
      rw [unit,mul_one] at part
      have b : |planePartial v f z|≤L z := part.trans bound
      have inner := mul_le_mul_of_nonneg_left b (hp z u).le
      have mul : h z*L z=2/R := by dsimp [L]; field_simp [(hp z u).ne']
      rw [mul] at inner
      apply (sq_le_sq).mpr
      rwa [abs_mul,abs_of_pos (hp z u),abs_of_nonneg (by positivity : 0≤2/R)]
    have a := one 1 norm_one
    have b := one I norm_I
    dsimp [planeGradientSq]
    calc
      _ = (h z*planePartial 1 f z)^2+(h z*planePartial I f z)^2 := by ring
      _ ≤ (2/R)^2+(2/R)^2 := add_le_add a b
      _ = 8/R^2 := by ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.fcs_distance_cutoff_for_one_compact_ball
