import TwoAxisHelicoid.PaperSpinPlanarQuarticLobe

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex Filter Topology
open scoped Manifold ContDiff

def spinQuarticLobeLimit (u : ℝ) := Real.sqrt (spinSaddleVerticalDenom u)

theorem spinQuarticLobeDenom_root {u : ℝ} (hu:u^2<1/4) :
    spinSaddleVerticalDenom u*(1-spinSaddleVerticalDenom u)=u^2 := by
  have h:=Real.sq_sqrt (show 0≤1-4*u^2 by linarith)
  unfold spinSaddleVerticalDenom
  nlinarith

theorem spinQuarticLobeDenom_bounds {u : ℝ} (pos:0<u) (small:u^2<1/4) :
    1/2<spinSaddleVerticalDenom u ∧ spinSaddleVerticalDenom u<1 := by
  have rt:=Real.sqrt_pos.mpr (show 0<1-4*u^2 by linarith)
  have h:=Real.sq_sqrt (show 0≤1-4*u^2 by linarith)
  unfold spinSaddleVerticalDenom
  exact ⟨by linarith,by nlinarith [sq_pos_of_pos pos]⟩

theorem spinQuarticLobeLimit_sq (u : ℝ) : (spinQuarticLobeLimit u)^2=spinSaddleVerticalDenom u :=
  Real.sq_sqrt (spinSaddleVerticalDenom_pos u).le

theorem spinQuarticLobeLimit_pos (u : ℝ) : 0<spinQuarticLobeLimit u :=
  Real.sqrt_pos.mpr (spinSaddleVerticalDenom_pos u)

theorem spinQuarticLobe_cut {a t : ℝ} (b : Bool) (ap:0<a) (small:(3*a)^2<1/4) (ht:t^2<1) :
    spinQuarticLobe b t∉spinSaddleCutSquare spinPlanarSaddleChart a ↔
      |t|≤ spinQuarticLobeLimit (3*a) := by
  let z:=spinQuarticLobe b t
  let u:=3*a
  let D:=spinSaddleVerticalDenom u
  have up:0<u:=by dsimp [u];positivity
  have bounds:=spinQuarticLobeDenom_bounds up small
  have db:1/2<D:=bounds.1
  have eq:D*(1-D)=u^2:=spinQuarticLobeDenom_root small
  have iz:z.im^2=1-t^2:=spinQuarticLobe_sq b ht
  have xz:z.re^2=t^2*(1-t^2):=by
    change (-t*z.im)^2=t^2*(1-t^2)
    rw [mul_pow,neg_sq,iz]
  have cond: |t|≤ spinQuarticLobeLimit u ↔ t^2≤D:=by
    rw [← sq_le_sq₀ (abs_nonneg t) (spinQuarticLobeLimit_pos u).le,sq_abs,spinQuarticLobeLimit_sq]
  rw [cond]
  change ¬(z∈spinPlanarSaddleChart.source ∧ |(spinPlanarSaddleChart z).re|<u ∧ |(spinPlanarSaddleChart z).im|<u) ↔ _
  by_cases ys:z∈spinPlanarSaddleChart.source
  · have low:1/2<t^2:=by change z.im^2<1/2 at ys;linarith
    have hz:=spinPlanarSaddleChart_height z ys
    have lh:spinPlanarMorseHeight z=0:=spinQuarticLobe_height b ht
    rw [lh] at hz
    have absz: |(spinPlanarSaddleChart z).re|=|(spinPlanarSaddleChart z).im|:=
      (sq_eq_sq_iff_abs_eq_abs _ _).mp (by linarith)
    rw [←absz,and_self,and_iff_right ys,not_lt]
    change u≤|z.re| ↔ _
    rw [←sq_le_sq₀ up.le (abs_nonneg z.re),sq_abs,xz,←eq]
    constructor
    · intro ineq
      by_contra! bad
      nlinarith only [ineq,mul_pos (sub_pos.mpr bad) (show 0<t^2+D-1 by linarith)]
    · intro good
      nlinarith only [mul_nonneg (sub_nonneg.mpr good) (show 0≤t^2+D-1 by linarith)]
  · have large:1/2≤z.im^2:=le_of_not_gt ys
    simp only [ys,false_and,not_false_eq_true,true_iff]
    linarith

theorem spinQuarticLobe_exterior {a:ℝ} (ap:0<a) (small:(3*a)^2<1/4) :
    (spinPlanarMorseHeight ⁻¹' {0}) \ spinSaddleCutSquare spinPlanarSaddleChart a =
      ⋃ b:Bool,spinQuarticLobe b '' Icc (-(spinQuarticLobeLimit (3*a))) (spinQuarticLobeLimit (3*a)) := by
  have bounds:=spinQuarticLobeDenom_bounds (show 0<3*a by positivity) small
  let R:=spinQuarticLobeLimit (3*a)
  have hs:R^2<1 := (spinQuarticLobeLimit_sq _).trans_lt bounds.2
  have rp:0<R:=spinQuarticLobeLimit_pos _
  ext z
  constructor
  · rintro ⟨hz,out⟩
    change spinPlanarMorseHeight z=0 at hz
    have nz:z.im≠0:=by
      intro z0
      have hh:=hz
      change z.re^2+z.im^4-z.im^2=0 at hh
      rw [z0] at hh
      have z1:z.re=0:=by nlinarith
      apply out
      refine ⟨?_,?_,?_⟩
      · change z.im^2<1/2;rw [z0];norm_num
      · change |z.re|<3*a;rw [z1,abs_zero];positivity
      · change |spinSaddleVerticalWrite z.im|<3*a;simp [z0,spinSaddleVerticalWrite];positivity
    obtain ⟨eq,rev⟩:=spinQuarticLobe_read_write hz nz
    have ts:(spinQuarticLobeRead z)^2<1:=by nlinarith [sq_pos_of_ne_zero nz]
    have hcut:= (spinQuarticLobe_cut (decide (0<z.im)) ap small ts).mp (by rw [rev];exact out)
    exact mem_iUnion.mpr ⟨_,_,abs_le.mp hcut,rev⟩
  · intro hz
    obtain ⟨b,t,ht,rfl⟩:=mem_iUnion.mp hz
    have ineq:|t|≤R:=abs_le.mpr ht
    have smallt:t^2<1:=by
      have k:|t|^2≤R^2:=(sq_le_sq₀ (abs_nonneg t) rp.le).mpr ineq
      rw [sq_abs] at k
      exact k.trans_lt hs
    exact ⟨spinQuarticLobe_height b smallt,(spinQuarticLobe_cut b ap small smallt).mpr ineq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinQuarticLobe_exterior
