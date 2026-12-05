import TwoAxisHelicoid.PaperOffOriginPhysicalEllipsoidDiskComponents
import Mathlib.Analysis.Convex.Segment
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- An ellipsoid avoiding the origin encloses the physical segment, and
its middle section for any linear functional transverse to the segment
lies in any prescribed neighborhood of the midpoint. -/
theorem a_physical_segment_missing_zero_has_an_off_origin_ellipsoid_with_arbitrarily_small_middle_section
    (u v : E3) (miss : (0:E3) ∉ segment ℝ u v) (f : E3 →L[ℝ] ℝ) (cross : f (v-u) ≠ 0)
    (U : Set E3) (near : U ∈ 𝓝 ((1/2:ℝ) • (u+v))) :
    ∃ (T : E3 ≃L[ℝ] E3) (c : E3) (r : ℝ), 0 < r ∧ r < ‖c‖ ∧
      segment ℝ u v ⊆ T ⁻¹' ball c r ∧
      ∀ z : E3, f z = f ((1/2:ℝ) • (u+v)) → T z ∈ ball c r → z ∈ U := by
  let d := v-u
  let y := (1/2:ℝ) • (u+v)
  let len := (1/2:ℝ)*‖d‖
  have dp : d ≠ 0 := by intro e; exact cross (by change f d = 0; rw [e,map_zero])
  have lp : 0 < len := mul_pos (by norm_num) (norm_pos_iff.mpr dp)
  let t : E3 →L[ℝ] ℝ := (f d)⁻¹ • f
  let P := t.smulRight d
  have pd : P d = d := by
    change ((f d)⁻¹ * f d) • d = d
    rw [inv_mul_cancel₀ cross,one_smul]
  have fp (x : E3) : f (P x) = f x := by
    change f (((f d)⁻¹ * f x) • d) = f x
    rw [map_smul,smul_eq_mul]
    have fd : f d ≠ 0 := cross
    field_simp [fd]
  have uu : u-y = (-(1/2):ℝ) • d := by dsimp [y,d]; module
  have vv : v-y = (1/2:ℝ) • d := by dsimp [y,d]; module
  have radius : ∃ r : ℝ, len < r ∧ (y = P y → r < ‖y‖) := by
    by_cases exactLine : y = P y
    · have line : y = t y • d := exactLine
      have large : 1/2 < |t y| := by
        by_contra! small
        have range := abs_le.mp small
        apply miss
        refine ⟨1/2+t y,1/2-t y,by linarith,by linarith,by ring,?_⟩
        calc
          (1/2+t y) • u + (1/2-t y) • v = y - t y • d := by dsimp only [y,d]; module
          _ = 0 := sub_eq_zero.mpr line
      have bound : len < ‖y‖ := by
        nth_rw 1 [line,norm_smul,Real.norm_eq_abs]
        exact mul_lt_mul_of_pos_right large (norm_pos_iff.mpr dp)
      exact ⟨(len+‖y‖)/2,by linarith,fun _ => by linarith⟩
    · exact ⟨len+1,by linarith,fun h => False.elim (exactLine h)⟩
  obtain ⟨r,lr,margin⟩ := radius
  obtain ⟨ε,ep,ins⟩ := Metric.mem_nhds_iff.mp near
  have param : ∃ a : ℝ, 0 < a ∧ r < a*ε ∧ (y≠P y → r+‖P y‖ < a*‖y-P y‖) := by
    by_cases hy : y=P y
    · refine ⟨r/ε+1,add_pos (div_pos (lp.trans lr) ep) zero_lt_one,?_,fun h => False.elim (h hy)⟩
      rw [add_mul,div_mul_cancel₀ _ ep.ne',one_mul]; linarith
    · have vp := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
      let a := max (r/ε) ((r+‖P y‖)/‖y-P y‖) + 1
      have ar : r/ε < a := (le_max_left _ _).trans_lt (lt_add_one _)
      have av : (r+‖P y‖)/‖y-P y‖ < a := (le_max_right _ _).trans_lt (lt_add_one _)
      exact ⟨a,(div_pos (lp.trans lr) ep).trans ar,(div_lt_iff₀ ep).mp ar,fun _ => (div_lt_iff₀ vp).mp av⟩
  obtain ⟨a,ap,width,extent⟩ := param
  let B : E3 →L[ℝ] E3 := P + a • (ContinuousLinearMap.id ℝ E3 - P)
  have act (z:E3) : B z = P z + a • (z-P z) := rfl
  have proj (z:E3) : f (B z) = f z := by rw [act,map_add,map_smul,map_sub,fp,sub_self,smul_zero,add_zero]
  have ker (z:E3) (zero:f z=0) : B z=a • z := by
    have p0:P z=0 := by change ((f d)⁻¹ * f z) • d = 0; rw [zero,mul_zero,zero_smul]
    rw [act,p0,zero_add,sub_zero]
  have inj : Injective B := (injective_iff_map_eq_zero _).mpr (fun z hz => by
    have zero : f z=0 := (proj z).symm.trans ((congrArg f hz).trans (map_zero _))
    rw [ker z zero] at hz
    exact (smul_eq_zero.mp hz).resolve_left ap.ne')
  let T : E3 ≃L[ℝ] E3 := (LinearEquiv.ofBijective B.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have fixed : T d=d := by change B d=d; rw [act,pd,sub_self,smul_zero,add_zero]
  have away : r < ‖T y‖ := by
    by_cases onLine : y=P y
    · have same : T y=y := by change B y=y;rw [act,←onLine,sub_self,smul_zero,add_zero]
      exact same.symm ▸ margin onLine
    · have back : a • (y-P y) = T y-P y := by change _ = B y - P y; rw [act,add_sub_cancel_left]
      have triangle := norm_sub_le (T y) (P y)
      rw [←back,norm_smul,Real.norm_of_nonneg ap.le] at triangle
      linarith only [extent onLine,triangle]
  have cen (x:E3) (h : x-y=(1/2:ℝ) • d ∨ x-y=(-(1/2):ℝ) • d) : T x ∈ ball (T y) r := by
    rw [mem_ball,dist_eq_norm,←map_sub]
    rcases h with h|h <;> rw [h,map_smul,fixed,norm_smul] <;> norm_num [Real.norm_eq_abs] <;> exact lr
  refine ⟨T,T y,r,lp.trans lr,away,?_,?_⟩
  · exact ((convex_ball (T y) r).linear_preimage T.toLinearMap).segment_subset (cen u (Or.inr uu)) (cen v (Or.inl vv))
  · intro z mid inside
    have zero : f (z-y)=0 := by rw [map_sub,mid,sub_self]
    have dist : a*‖z-y‖ < r := by
      have q := mem_ball.mp inside
      rw [dist_eq_norm,←map_sub] at q
      change ‖B (z-y)‖<r at q
      rwa [ker _ zero,norm_smul,Real.norm_of_nonneg ap.le] at q
    exact ins (mem_ball.mpr (by rw [dist_eq_norm];exact (mul_lt_mul_iff_right₀ ap).mp (dist.trans width)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_physical_segment_missing_zero_has_an_off_origin_ellipsoid_with_arbitrarily_small_middle_section
