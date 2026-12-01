import TwoAxisHelicoid.CatenoidHeightRatio
import TwoAxisHelicoid.AnalyticSelectedScalarInverse

namespace TwoAxisHelicoid
open Real Set Filter Topology
open scoped Topology ContDiff

noncomputable def catenoidHeightInverse (t : ℝ) : ℝ :=
  if h : |t|<1/10 then (catenoidHeightRatio_unique_root h).choose else 0

theorem catenoidHeightInverse_spec {t : ℝ} (small : |t|<1/10) :
    catenoidHeightInverse t∈Ioo (-1/2:ℝ) (1/2) ∧
      catenoidHeightRatio (catenoidHeightInverse t)=t := by
  rw [catenoidHeightInverse,dite_eq_left small]
  exact (catenoidHeightRatio_unique_root small).choose_spec.1

theorem catenoidHeightInverse_analytic {t : ℝ} (small : |t|<1/10) :
    AnalyticAt ℝ catenoidHeightInverse t := by
  have spec := catenoidHeightInverse_spec small
  apply analytic_selected_scalar_inverse (F:=catenoidHeightRatio)
    (I:=Ioo (-1/2:ℝ) (1/2)) (J:={t:ℝ | |t|<1/10}) isOpen_Ioo
    (isOpen_lt continuous_abs continuous_const) small
    (fun s hs => catenoidHeightInverse_spec hs)
    (catenoidHeightRatio_strictMono.injOn.mono Ioo_subset_Icc_self)
  · exact analyticAt_id.div Real.analyticAt_cosh (Real.cosh_pos _).ne'
  · rw [(catenoidHeightRatio_hasDerivAt _).deriv]
    apply ne_of_gt
    exact div_pos (catenoid_radial_derivative_positive (by
      rw [abs_lt]
      constructor <;> linarith [spec.1.1,spec.1.2])) (sq_pos_of_pos (Real.cosh_pos _))

/-- The radius of the neck of the unique catenoid leaf passing through
horizontal radius `r` and vertical height `h` in the thin cone. -/
noncomputable def catenoidScale (r h : ℝ) : ℝ :=
  r/Real.cosh (catenoidHeightInverse (h/r))

theorem catenoidScale_data {r h : ℝ} (positive : 0<r) (thin : |h|<r/10) :
    r/3<catenoidScale r h ∧ catenoidScale r h≤r ∧
      h/catenoidScale r h=catenoidHeightInverse (h/r) ∧
      catenoidScale r h*Real.cosh (h/catenoidScale r h)=r := by
  have ratio : |h/r|<1/10 := by
    rw [abs_div,abs_of_pos positive]
    apply (div_lt_iff₀ positive).mpr
    linarith
  let u := catenoidHeightInverse (h/r)
  have spec := catenoidHeightInverse_spec ratio
  have cu := Real.cosh_pos u
  have lower := Real.one_le_cosh u
  have upper : Real.cosh u<3 := catenoid_cosh_bound (by
    apply abs_le.mpr
    constructor <;> linarith [spec.1.1,spec.1.2])
  have a : r/3<catenoidScale r h := by
    change r/3<r/Real.cosh u
    apply (lt_div_iff₀ cu).mpr
    nlinarith
  have b : catenoidScale r h≤r := by
    change r/Real.cosh u≤r
    apply (div_le_iff₀ cu).mpr
    nlinarith
  have eq : u/Real.cosh u=h/r := spec.2
  have hu : h/catenoidScale r h=u := by
    unfold catenoidScale
    change h/(r/Real.cosh u)=u
    field_simp at eq ⊢
    nlinarith
  refine ⟨a,b,hu,?_⟩
  rw [hu]
  exact div_mul_cancel₀ r cu.ne'

theorem catenoidScale_analytic {r h : ℝ} (positive : 0<r) (thin : |h|<r/10) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => catenoidScale p.1 p.2) (r,h) := by
  have ratio : |h/r|<1/10 := by
    rw [abs_div,abs_of_pos positive]
    apply (div_lt_iff₀ positive).mpr
    linarith
  have ar : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2/p.1) (r,h) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.div
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _) positive.ne'
  have au := (catenoidHeightInverse_analytic ratio).comp (f:=fun p : ℝ × ℝ => p.2/p.1) ar
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).div
    (Real.analyticAt_cosh.comp au) (Real.cosh_pos _).ne'

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.catenoidHeightInverse_analytic
#print axioms TwoAxisHelicoid.catenoidScale_data
#print axioms TwoAxisHelicoid.catenoidScale_analytic
