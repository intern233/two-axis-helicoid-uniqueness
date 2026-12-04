import TwoAxisHelicoid.PaperSpinMorseBandIterates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Manifold
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RI" => ModelWithCorners.prod Rp 𝓘(ℝ)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

structure SpinRegularBandProduct (f : Y→ℝ) (a b : ℝ) where
  T : SpinMorseBandMotion Y
  step : ℝ→ℝ
  smooth : ContDiff ℝ ∞ step
  source : ∀ (x : Y) (t : ℝ), f x=a → t∈Icc a b → (x,step t)∈T.source ∧
    (T (x,step t)).2=step t ∧ f (T (x,step t)).1=t
  target : ∀ (y : Y), f y∈Icc a b → (y,step (f y))∈T.target ∧
    (T.symm (y,step (f y))).2=step (f y) ∧ f (T.symm (y,step (f y))).1=a

theorem spinCompactRegularBandProduct [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] [Nonempty Y] {f : Y→ℝ}
    (sf : ContMDiff Rp 𝓘(ℝ) ∞ f) {a b : ℝ} (ck : IsCompact (f ⁻¹' Icc a b))
    (reg : ∀ y,f y∈Icc a b → spinSurfaceRegularAt f y) : Nonempty (SpinRegularBandProduct f a b) := by
  obtain ⟨T,δ,dp,tube,_,moves⟩ := spin_compact_regular_height_translation sf ck reg
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((b-a)/δ))
  have np : 0 < (n:ℝ) := ((le_max_left _ _).trans_lt hn)
  have width : b-a < (n:ℝ)*δ := (div_lt_iff₀ dp).mp ((le_max_right _ _).trans_lt hn)
  let step (t : ℝ) := (t-a)/(n:ℝ)
  have pos {t : ℝ} (ht : t∈Icc a b) : 0 ≤ step t := div_nonneg (sub_nonneg.mpr ht.1) np.le
  have small {t : ℝ} (ht : t∈Icc a b) : step t∈Ioo (-δ) δ := by
    refine ⟨(neg_lt_zero.mpr dp).trans_le (pos ht),(div_lt_iff₀ np).mpr ?_⟩
    linarith [ht.2,mul_comm (n:ℝ) δ]
  have full (t : ℝ) : (n:ℝ)*step t=t-a := by dsimp [step];field_simp
  have partialSum {t : ℝ} (ht : t∈Icc a b) {k : ℕ} (hk : k≤n) : 0 ≤ (k:ℝ)*step t ∧ (k:ℝ)*step t≤t-a := by
    refine ⟨mul_nonneg (Nat.cast_nonneg k) (pos ht),?_⟩
    rw [←full t]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (pos ht)
  refine ⟨spinMorseBandIterate T n,step,(contDiff_id.sub contDiff_const).div_const _,?_,?_⟩
  · intro x t hx ht
    have v := spinMorseBandIterate_forward T (s:=step t) (fun y hy=>tube ⟨hy,small ht⟩) moves n x
      (fun k hk=>by rw [hx];have h:=partialSum ht hk;exact ⟨by linarith [h.1],by linarith [h.2,ht.2]⟩)
    exact ⟨v.1,v.2.1,by rw [v.2.2,hx,full];ring⟩
  · intro y hy
    have v := spinMorseBandIterate_backward T (s:=step (f y)) (fun x hx=>tube ⟨hx,small hy⟩) moves n y
      (fun k hk=>by have h:=partialSum hy hk;exact ⟨by linarith [h.2],by linarith [h.1,hy.2]⟩)
    exact ⟨v.1,v.2.1,by rw [v.2.2,full];ring⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCompactRegularBandProduct
