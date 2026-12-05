import TwoAxisHelicoid.PaperTheRealAngularVelocityOfAnySequenceOfActualOrderedPhysicalMinimalLogarithmicGraphsAsymptoticallyEqualsItsOwnFullTurnMeanAfterAnyLocallyBoundedNormalizationWithSubcriticalRadialGrowth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology
theorem one_radial_weight_on_each_moving_material_strip_selects_genuine_deep_relative_peaks_and_compares_against_all_points_of_the_very_same_strip_without_any_angular_boundary_charge
    {ι P:Type*}{l:Filter ι}(K:ι→Set P)(p x:ι→P→ℝ)(s:ι→P){θ c:ℝ}(tp:0≤θ)(cp:0<c)
    (domain:∀i,s i∈K i)(hit:∀i,c≤p i (s i))
    (bounded:∀i,BddAbove ((fun z=>p i z*Real.exp (-θ*dist (x i z) (x i (s i)))) '' K i))
    (boundary:∀M:ℝ,∀ᶠ i in l,∀z∈K i,x i z≤M → p i z*Real.exp (-θ*dist (x i z) (x i (s i)))<c/2):
    ∃w:ι→P,(∀i,w i∈K i ∧ c/2<p i (w i)) ∧ Tendsto (fun i=>x i (w i)) l atTop ∧
        ∀i,∀z∈K i,p i z≤2*p i (w i)*Real.exp (θ*dist (x i z) (x i (w i))):=by
  classical
  let f(i:ι)(z:P):=p i z*Real.exp (-θ*dist (x i z) (x i (s i)))
  let E(i:ι):=f i '' K i
  have witness(i:ι):p i (s i)∈E i:=⟨s i,domain i,by simp [f]⟩
  have large(i:ι):c≤ sSup (E i):=(hit i).trans (le_csSup (bounded i) (witness i))
  have each(i:ι):∃w∈K i,sSup (E i)/2 < f i w:=by
    obtain ⟨a,⟨w,hw,eq⟩,near⟩:=exists_lt_of_lt_csSup ⟨_,witness i⟩ (half_lt_self (cp.trans_le (large i)))
    exact ⟨w,hw,eq ▸ near⟩
  choose w dom peak using each
  have pw(i:ι):c/2 < f i (w i):=(div_le_div_of_nonneg_right (large i) (by norm_num)).trans_lt (peak i)
  have wp(i:ι):0<p i (w i):=pos_of_mul_pos_left ((half_pos cp).trans (pw i)) (Real.exp_pos _).le
  refine ⟨w,fun i=>⟨dom i,?_⟩,?_,?_⟩
  · refine (pw i).trans_le (mul_le_of_le_one_right (wp i).le (Real.exp_le_one_iff.mpr ?_))
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr tp) dist_nonneg
  · apply Filter.tendsto_atTop.mpr
    intro M
    filter_upwards [boundary M] with i small
    by_contra! low
    exact (lt_asymm (pw i) (small (w i) (dom i) low.le))
  · intro i z hz
    have other:=le_csSup (bounded i) (show f i z∈E i from ⟨z,hz,rfl⟩)
    have almost:f i z≤2*f i (w i):=by linarith only [other,peak i]
    let d(v:P):=dist (x i v) (x i (s i))
    have q:p i z ≤ 2*p i (w i)*Real.exp (θ*(d z-d (w i))):=by
      calc p i z=f i z*Real.exp (θ*d z):=by simp only [f,d,mul_assoc,←Real.exp_add];rw [show -θ*dist (x i z) (x i (s i))+θ*dist (x i z) (x i (s i))=0 by ring,Real.exp_zero,mul_one]
           _≤(2*f i (w i))*Real.exp (θ*d z):=mul_le_mul_of_nonneg_right almost (Real.exp_pos _).le
           _=_:=by dsimp only [f,d];rw [←mul_assoc (2:ℝ) (p i (w i)),mul_assoc,←Real.exp_add];congr 2;ring
    have delta:d z-d (w i)≤dist (x i z) (x i (w i)):=sub_le_iff_le_add.mpr (dist_triangle _ _ _)
    exact q.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left delta tp)) (mul_nonneg (by norm_num) (wp i).le))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_radial_weight_on_each_moving_material_strip_selects_genuine_deep_relative_peaks_and_compares_against_all_points_of_the_very_same_strip_without_any_angular_boundary_charge
