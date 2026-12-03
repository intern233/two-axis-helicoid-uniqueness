import TwoAxisHelicoid.PaperDegreeOneUpperInjection
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- A multiple pole of the actual height takes every sufficiently large complex
value at two distinct points of any specified cofinal part of the surface. -/
theorem multiple_height_pole_two_preimages {M : Type*} [TopologicalSpace M]
    (E : PuncturedComplexEnd M) {W : M → ℂ} {n : ℕ} (hn : 1 < n)
    (mer : MeromorphicAt (W ∘ E.coord.symm) 0)
    (ord : meromorphicOrderAt (W ∘ E.coord.symm) 0 = ((-(n:ℤ) : ℤ) : WithTop ℤ))
    {S : Set M} (cofinal : S ∈ cocompact M) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : ℂ, B < ‖v‖ →
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ W x = v ∧ W y = v := by
  obtain ⟨f,k,_,ak,f0,k0,right,_,normal⟩ := meromorphic_pole_power_coordinate mer (by omega : 0 < n) ord
  have kt : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [k0] using ak.continuousAt.continuousWithinAt.tendsto (s:=({0}ᶜ : Set ℂ))
  have kp : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨kt,?_⟩
    filter_upwards [right.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w eq nz
    exact fun zero => nz (eq.symm.trans ((congrArg f zero).trans f0))
  let x := fun w => E.coord.symm (k w)
  have lift : ∀ᶠ w in 𝓝[≠] (0:ℂ), f (E.coord (x w)) = w ∧ W (x w) = (w ^ n)⁻¹ ∧ x w ∈ S := by
    filter_upwards [right.filter_mono nhdsWithin_le_nhds,kp.eventually normal,
      kt.eventually (ball_mem_nhds (0:ℂ) E.radius_pos),kp.eventually self_mem_nhdsWithin,
      kp.eventually (E.from_zero.eventually cofinal)] with w inv eq small nz member
    have mem := E.mem_target_of_ball_ne small nz
    exact ⟨(congrArg f (E.coord.right_inv mem)).trans inv,eq.trans (by rw [inv]),member⟩
  obtain ⟨δ,hδ,near⟩ := Metric.mem_nhdsWithin_iff.mp lift
  have dpos : 0 < δ ^ n := pow_pos hδ _
  refine ⟨(δ ^ n)⁻¹,inv_pos.mpr dpos,?_⟩
  intro v high
  have vp : 0 < ‖v‖ := (inv_pos.mpr dpos).trans high
  obtain ⟨u,root⟩ := IsAlgClosed.exists_pow_nat_eq v⁻¹ (by omega : 0<n)
  have up : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : n ≠ 0)] at root
    exact inv_ne_zero (norm_pos_iff.mp vp) root.symm
  have sm : ‖u‖ < δ := by
    by_contra! big
    have p := pow_le_pow_left₀ hδ.le big n
    have eq := congrArg norm root
    rw [norm_pow,norm_inv] at eq
    rw [eq] at p
    have wrong := inv_anti₀ dpos p
    rw [inv_inv] at wrong
    exact high.not_ge wrong
  let ζ := exp (2 * (Real.pi:ℂ) * I / n)
  have prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have zn := prim.pow_eq_one
  have unit := Complex.norm_eq_one_of_pow_eq_one zn (by omega)
  have other : ζ*u ≠ u := by
    intro e
    have h : ζ=1 := mul_right_cancel₀ up (e.trans (one_mul u).symm)
    have div := prim.dvd_of_pow_eq_one 1 (by simp [h])
    exact hn.not_ge (Nat.le_of_dvd (by decide) div)
  have znorm : ‖ζ*u‖ = ‖u‖ := by rw [norm_mul,unit,one_mul]
  have get {w : ℂ} (pos : w ≠ 0) (small : ‖w‖ < δ) := near
    (show w ∈ ball (0:ℂ) δ ∩ {0}ᶜ from ⟨by rwa [mem_ball,dist_zero_right],pos⟩)
  obtain ⟨au,vu,su⟩ := get up sm
  obtain ⟨aw,vw,sw⟩ := get (norm_pos_iff.mp (znorm ▸ norm_pos_iff.mpr up)) (znorm ▸ sm)
  refine ⟨x u,su,x (ζ*u),sw,?_,by simpa only [root,inv_inv] using vu,?_⟩
  · intro e
    exact other (aw.symm.trans ((congrArg (fun p => f (E.coord p)) e.symm).trans au))
  · simpa only [mul_pow,zn,one_mul,root,inv_inv] using vw

/-- Two graph sheets on a single physical height level determine pole degree
one if one sheet bounds the conjugate height on one side and the other
separates its height-coordinate values. -/
theorem pole_degree_one_of_two_level_sheets {M : Type*} [TopologicalSpace M]
    (E : PuncturedComplexEnd M) {W : M → ℂ} {n : ℕ} (hn : 0 < n)
    (mer : MeromorphicAt (W ∘ E.coord.symm) 0)
    (ord : meromorphicOrderAt (W ∘ E.coord.symm) 0 = ((-(n:ℤ) : ℤ) : WithTop ℤ))
    {S U V : Set M} (cofinal : S ∈ cocompact M)
    (cover : ∀ x ∈ S, (W x).re = 0 → x ∈ U ∪ V) (one : InjOn W V)
    (side : (∃ C : ℝ, ∀ x ∈ U, (W x).re = 0 → (W x).im ≤ C) ∨
      (∃ C : ℝ, ∀ x ∈ U, (W x).re = 0 → C ≤ (W x).im)) : n = 1 := by
  by_contra no
  obtain ⟨B,bp,fib⟩ := multiple_height_pole_two_preimages E (by omega : 1 < n) mer ord cofinal
  have bad {v : ℂ} (high : B < ‖v‖) (re : v.re = 0) (miss : ∀ x ∈ U, W x ≠ v) : False := by
    obtain ⟨x,xs,y,ys,diff,xe,ye⟩ := fib v high
    have get {p : M} (ps : p ∈ S) (eq : W p = v) : p ∈ V :=
      (cover p ps ((congrArg Complex.re eq).trans re)).resolve_left (fun pu => miss p pu eq)
    exact diff (one (get xs xe) (get ys ye) (xe.trans ye.symm))
  rcases side with ⟨C,upper⟩|⟨C,lower⟩
  · let v : ℂ := ⟨0,max B C+1⟩
    have vb : B < v.im := by change B < max B C+1; linarith [le_max_left B C]
    apply bad (vb.trans_le (Complex.im_le_norm v)) rfl
    intro x xu eq
    have h := upper x xu (by rw [eq])
    rw [eq] at h
    change max B C+1 ≤ C at h
    linarith [le_max_right B C]
  · let v : ℂ := ⟨0,-(max B (-C)+1)⟩
    have vb : B < -v.im := by change B < -(-(max B (-C)+1)); linarith [le_max_left B (-C)]
    apply bad (vb.trans_le ((neg_le_abs _).trans (Complex.abs_im_le_norm v))) rfl
    intro x xu eq
    have h := lower x xu (by rw [eq])
    rw [eq] at h
    change C ≤ -(max B (-C)+1) at h
    linarith [le_max_right B (-C)]

end TwoAxisHelicoid.Paper
