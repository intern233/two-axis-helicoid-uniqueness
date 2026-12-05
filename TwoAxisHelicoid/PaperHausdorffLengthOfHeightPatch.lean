import TwoAxisHelicoid.PaperLipschitzSecantGraph
import Mathlib.MeasureTheory.Measure.Hausdorff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology NNReal ENNReal MeasureTheory

/-- A spatial set whose height has a Lipschitz inverse has one-dimensional
Hausdorff measure bounded by that constant times the length of its height
interval. Arbitrary subsets, including disconnected ones, are allowed. -/
theorem hausdorff_length_bound_from_height {U:Set E3} (h:E3→ℝ) (B:ℝ≥0)
    (left right:ℝ) (interval:∀ x∈U, h x∈Icc left right)
    (ctl:∀ x∈U,∀ y∈U,dist x y≤(B:ℝ)*dist (h x) (h y)) :
    μH[1] U≤(B:ℝ≥0∞)*ENNReal.ofReal (right-left) := by
  classical
  rcases U.eq_empty_or_nonempty with emp|ne
  · simp [emp]
  let _ : Nonempty U := ne.to_subtype
  let f (x:U):=h x.val
  have inj:Injective f:=by
    intro x y eq
    apply Subtype.ext
    apply dist_le_zero.mp
    have d:=ctl x x.property y y.property
    simpa only [show h x.val=h y.val from eq,dist_self,mul_zero] using d
  let g (t:ℝ):E3:=(invFun f t).val
  have back (x:U):g (f x)=x.val:=congrArg Subtype.val (leftInverse_invFun inj x)
  have lip:LipschitzOnWith B g (range f):=by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [back,back]
    exact ctl x x.property y y.property
  have image:g '' range f=U:=by
    ext x
    constructor
    · rintro ⟨_,⟨q,rfl⟩,rfl⟩
      rw [back];exact q.property
    · intro hx
      let q:U:=⟨x,hx⟩
      exact ⟨f q,mem_range_self q,back q⟩
  have rangeSub:range f⊆Icc left right:=by rintro _ ⟨x,rfl⟩;exact interval _ x.property
  rw [←image]
  calc
    _ ≤ (B:ℝ≥0∞)^(1:ℝ)*μH[1] (range f) := lip.hausdorffMeasure_image_le (by norm_num)
    _ ≤ (B:ℝ≥0∞)*μH[1] (Icc left right) := by rw [ENNReal.rpow_one];gcongr
    _ = _ := by rw [hausdorffMeasure_real,Real.volume_Icc]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.hausdorff_length_bound_from_height
