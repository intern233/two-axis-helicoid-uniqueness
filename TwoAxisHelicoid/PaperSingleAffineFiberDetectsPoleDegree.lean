import TwoAxisHelicoid.PaperDegreeOneUpperInjection
import Mathlib.Analysis.Complex.Polynomial.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Bornology
open scoped Topology

/-- A power of degree at least two has repeated inverse images
arbitrarily near zero whose reciprocal powers are on any specified vertical
line in the complex height plane, including any fixed finite height. -/
theorem two_small_power_preimages_on_prescribed_real_level {n:ℕ} (many:1<n)
    {δ:ℝ} (dp:0<δ) (c:ℝ) :
    ∃ z w:ℂ,z≠w ∧ 0<‖z‖ ∧ ‖z‖<δ ∧ 0<‖w‖ ∧ ‖w‖<δ ∧ z^n=w^n ∧ ((z^n)⁻¹).re=c := by
  let T : ℝ := (δ^n)⁻¹ + 1
  let v : ℂ := ⟨c,T⟩
  have dr : 0<δ^n := pow_pos dp _
  have tp : 0<T := by dsimp [T]; positivity
  have tnorm : T≤‖v‖ := (le_abs_self T).trans (Complex.abs_im_le_norm v)
  have vn : v≠0 := norm_pos_iff.mp (tp.trans_le tnorm)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (v⁻¹) (show 0<n by omega)
  have nz : z≠0 := by
    intro zero
    rw [zero,zero_pow (by omega)] at hz
    exact (inv_ne_zero vn) hz.symm
  have small : ‖z‖<δ := by
    by_contra! ge
    have lower := pow_le_pow_left₀ dp.le ge n
    have eq : ‖z‖^n = ‖v‖⁻¹ := by rw [←norm_pow,hz,norm_inv]
    rw [eq] at lower
    have top : (δ^n)⁻¹ < ‖v‖ := lt_of_lt_of_le (by dsimp [T]; linarith : (δ^n)⁻¹ < T) tnorm
    exact (lt_of_lt_of_le top ((le_inv_comm₀ dr (norm_pos_iff.mpr vn)).mp lower)).false
  let ζ := exp (2*(Real.pi:ℂ)*I/n)
  have root : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have zpow : ζ^n=1 := root.pow_eq_one
  have absζ : ‖ζ‖=1 := Complex.norm_eq_one_of_pow_eq_one zpow (by omega)
  have ne : ζ≠1 := by
    intro same
    have d := root.dvd_of_pow_eq_one 1 (by simp [same])
    exact many.not_ge (Nat.le_of_dvd (by decide) d)
  refine ⟨z,z*ζ,fun eq=>ne (mul_left_cancel₀ nz (eq.symm.trans (mul_one _).symm)),norm_pos_iff.mpr nz,small,
    by simpa only [norm_mul,absζ,mul_one] using norm_pos_iff.mpr nz,
    by simpa only [norm_mul,absζ,mul_one] using small,by rw [mul_pow,zpow,mul_one],?_⟩
  rw [hz,inv_inv]
  
/-- Injectivity only on the cofinal part of one given real level suffices
to rule out every pole order bigger than one. The level need not be large. -/
theorem complex_height_pole_degree_one_from_one_injective_level {M:Type*} [TopologicalSpace M]
    (E:PuncturedComplexEnd M) {W:M→ℂ} {n:ℕ} (np:0<n)
    (mer:MeromorphicAt (W ∘ E.coord.symm) 0)
    (ord:meromorphicOrderAt (W ∘ E.coord.symm) 0= ((-(n:ℤ):ℤ):WithTop ℤ))
    {S:Set M} (cofinal:S∈cocompact M) (c:ℝ) (inj:InjOn W {x:M | x∈S ∧ (W x).re=c}) : n=1 := by
  by_contra different
  have many : 1<n := by omega
  obtain ⟨f,k,_,ak,f0,k0,right,_,normal⟩ := meromorphic_pole_power_coordinate mer np ord
  have kt : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [k0] using ak.continuousAt.continuousWithinAt.tendsto (s:=({0}ᶜ : Set ℂ))
  have kp : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨kt,?_⟩
    filter_upwards [right.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w eq nz
    exact fun zero=>nz (eq.symm.trans ((congrArg f zero).trans f0))
  let x := fun w => E.coord.symm (k w)
  have lift : ∀ᶠ w in 𝓝[≠] (0:ℂ), f (E.coord (x w))=w ∧ W (x w)=(w^n)⁻¹ ∧ x w∈S := by
    filter_upwards [right.filter_mono nhdsWithin_le_nhds,kp.eventually normal,
      kt.eventually (ball_mem_nhds (0:ℂ) E.radius_pos),kp.eventually self_mem_nhdsWithin,kp.eventually (E.from_zero.eventually cofinal)] with w inv eq small nz member
    have mem := E.mem_target_of_ball_ne small nz
    exact ⟨(congrArg f (E.coord.right_inv mem)).trans inv,eq.trans (by rw [inv]),member⟩
  obtain ⟨δ,dp,near⟩ := Metric.mem_nhdsWithin_iff.mp lift
  obtain ⟨z,w,ne,zp,zd,wp,wd,pow,level⟩ := two_small_power_preimages_on_prescribed_real_level many dp c
  have get {u:ℂ} (up:0<‖u‖) (ud:‖u‖<δ) := near
    (show u∈ball (0:ℂ) δ ∩ {0}ᶜ from ⟨by rwa [mem_ball,dist_zero_right],norm_pos_iff.mp up⟩)
  obtain ⟨lz,hz,zs⟩ := get zp zd
  obtain ⟨lw,hw,ws⟩ := get wp wd
  have zv : (W (x z)).re=c := hz ▸ level
  have eq : W (x z)=W (x w) := hz.trans ((congrArg Inv.inv pow).trans hw.symm)
  have same : x z=x w := inj ⟨zs,zv⟩ ⟨ws,eq ▸ zv⟩ eq
  exact ne (lz.symm.trans ((congrArg (fun t=> f (E.coord t)) same).trans lw))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_small_power_preimages_on_prescribed_real_level
#print axioms TwoAxisHelicoid.Paper.complex_height_pole_degree_one_from_one_injective_level
