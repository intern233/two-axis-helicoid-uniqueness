module

public import TwoAxisHelicoid.OppositePlanarSpirals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace TwoAxisHelicoid
open Complex Set Filter Topology

/-- Proper planar rays with counter-rotating polar angles intersect
arbitrarily far out if the angles themselves are eventually strictly
monotone. The radii on either ray may oscillate. -/
theorem opposite_monotone_angles_intersect {W V : ℝ → ℂ} {θ φ : ℝ → ℝ}
    (mθ : ∃ a, StrictMonoOn θ (Ici a)) (mφ : ∃ b, StrictMonoOn φ (Ici b))
    (largeθ : Tendsto θ atTop atTop) (largeφ : Tendsto φ atTop atTop)
    (escapeW : Tendsto (fun t => ‖W t‖) atTop atTop) (escapeV : Tendsto (fun t => ‖V t‖) atTop atTop)
    (regular : ∀ᶠ t in atTop, ContinuousAt W t ∧ ContinuousAt V t ∧
      ContinuousAt θ t ∧ ContinuousAt φ t ∧ W t=‖W t‖*exp ((θ t:ℂ)*I) ∧
      V t=‖V t‖*exp ((-(φ t):ℂ)*I)) :
    ∀ cutoff : ℝ, ∃ t≥cutoff, ∃ u≥cutoff, W t=V u := by
  intro cutoff
  obtain ⟨p,inc⟩ := mθ
  obtain ⟨q,inc'⟩ := mφ
  obtain ⟨d,good⟩ := eventually_atTop.mp regular
  let a := max (max p q) (max cutoff d)
  have pa : p≤a := (le_max_left _ _).trans (le_max_left _ _)
  have qa : q≤a := (le_max_right _ _).trans (le_max_left _ _)
  have cut : cutoff≤a := (le_max_left _ _).trans (le_max_right _ _)
  have da : d≤a := (le_max_right _ _).trans (le_max_right _ _)
  have tail (x : ℝ) (hx : a≤x) := good x (da.trans hx)
  obtain ⟨f,cf,far,fs,ff⟩ := inverse_of_increasing_unbounded_radius
    (a:=a) (fun t ht => (tail t ht).2.2.1.continuousWithinAt)
    (inc.mono (Ici_subset_Ici.mpr pa)) largeθ
  obtain ⟨g,cg,far',gs,gg⟩ := inverse_of_increasing_unbounded_radius
    (a:=a) (fun t ht => (tail t ht).2.2.2.1.continuousWithinAt)
    (inc'.mono (Ici_subset_Ici.mpr qa)) largeφ
  let A (s : ℝ) := ‖W (f s)‖
  let B (s : ℝ) := ‖V (g s)‖
  have cA : Continuous A := continuous_iff_continuousAt.mpr fun s => ((tail _ (fs s)).1.comp cf.continuousAt).norm
  have cB : Continuous B := continuous_iff_continuousAt.mpr fun s => ((tail _ (gs s)).2.1.comp cg.continuousAt).norm
  let m := max (θ a) (φ a)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (((escapeW.comp far).eventually_ge_atTop (B m)).and
    ((escapeV.comp far').eventually_ge_atTop (A m)))
  have period : 0<2*Real.pi := by positivity
  obtain ⟨N,big⟩ := exists_nat_gt ((max T m+m)/(2*Real.pi))
  let S := (N:ℝ)*(2*Real.pi)
  have lower : max T m+m<S := (div_lt_iff₀ period).mp big
  have room : m≤S-m := by linarith [le_max_right T m]
  have top : T≤S-m := by linarith [le_max_left T m]
  let D (s : ℝ) := A s-B (S-s)
  have cD : Continuous D := cA.sub (cB.comp (continuous_const.sub continuous_id))
  have left : D m≤0 := sub_nonpos.mpr (hT _ top).2
  have right : 0≤D (S-m) := by
    change 0≤A (S-m)-B (S-(S-m))
    rw [sub_sub_cancel]
    exact sub_nonneg.mpr (hT _ top).1
  obtain ⟨s,hs,hit⟩ := intermediate_value_Icc room cD.continuousOn (show (0:ℝ)∈Icc (D m) (D (S-m)) from ⟨left,right⟩)
  have rad : A s=B (S-s) := sub_eq_zero.mp hit
  have angle1 := ff s ((le_max_left _ _).trans hs.1)
  have angle2 := gg (S-s) ((le_max_right _ _).trans (by linarith [hs.2] : m≤S-s))
  have sameAngle : exp ((θ (f s):ℂ)*I)=exp ((-(φ (g (S-s))):ℂ)*I) := by
    rw [angle1,angle2]
    have e : (s:ℂ)*I=(N:ℂ)*(2*(Real.pi:ℂ)*I)+(-(S-s):ℂ)*I := by dsimp [S]; push_cast; ring
    rw [e,exp_add,exp_nat_mul_two_pi_mul_I,one_mul,ofReal_sub]
  refine ⟨f s,cut.trans (fs _),g (S-s),cut.trans (gs _),?_⟩
  calc W (f s)=((A s:ℝ):ℂ)*exp ((θ (f s):ℂ)*I) := (tail _ (fs _)).2.2.2.2.1
       _=((B (S-s):ℝ):ℂ)*exp ((-(φ (g (S-s))):ℂ)*I) := by rw [rad,sameAngle]
       _=V (g (S-s)) := (tail _ (gs _)).2.2.2.2.2.symm

end TwoAxisHelicoid
