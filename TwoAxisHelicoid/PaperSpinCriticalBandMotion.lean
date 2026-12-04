import TwoAxisHelicoid.PaperSpinMorseBandIterates
import TwoAxisHelicoid.PaperSpinPrescribedHeightTransport

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Filter Manifold
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RI" => ModelWithCorners.prod Rp 𝓘(ℝ)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinLocalizedMorseBand (f w : Y→ℝ) (h d : ℝ) : Set (Y × ℝ) :=
  {u | |u.2| ≤ d ∧ f u.1 = h + w u.1 * u.2}

def spinPhysicalMorseBand (f : Y→ℝ) (h d : ℝ) : Set Y := {y | |f y-h|≤d}

structure SpinCriticalBandMotion (f w : Y→ℝ) (h : ℝ) where
  radius : ℝ
  positive : 0<radius
  T : SpinMorseBandMotion Y
  source : ∀ u∈spinLocalizedMorseBand f w h radius,
    u∈T.source ∧ (T u).2=u.2 ∧ f (T u).1=h+u.2
  target : ∀ y∈spinPhysicalMorseBand f h radius,let v := (y,f y-h)
    v∈T.target ∧ (T.symm v).2=v.2 ∧ T.symm v∈spinLocalizedMorseBand f w h radius

theorem spinCriticalBandMotion_exists [T2Space Y] [Nonempty Y] [IsManifold 𝓘(ℂ) ω Y]
    {f w : Y→ℝ} (sf : ContMDiff Rp 𝓘(ℝ) ∞ f) (sw : ContMDiff Rp 𝓘(ℝ) ∞ w) (unit : ∀x, w x∈Icc 0 1)
    {h η : ℝ} (he : 0<η) (ck : IsCompact (f ⁻¹' Icc (h-η) (h+η))) {p : Y} (plateau : w=ᶠ[𝓝 p] 1)
    (reg : ∀ y,f y∈Icc (h-η) (h+η) → y≠p → spinSurfaceRegularAt f y) :
    Nonempty (SpinCriticalBandMotion f w h) := by
  let k (x : Y) := 1 - w x
  have away : p∉tsupport k := notMem_tsupport_iff_eventuallyEq.mpr (plateau.mono (fun x hx=>by simp [k,hx]))
  obtain ⟨T,d,dp,tube,_,move⟩ := spin_prescribed_height_translation sf (k:=k) (contMDiff_const.sub sw) ck
    (fun y hy=>reg y hy.1 (fun eq=>away (eq ▸ hy.2)))
  let r := min d η / 2
  have rp : 0<r := half_pos (lt_min dp he)
  have rd : r<d := (half_lt_self (lt_min dp he)).trans_le (min_le_left ..)
  have re : r<η := (half_lt_self (lt_min dp he)).trans_le (min_le_right ..)
  have tsmall {t : ℝ} (ht : |t|≤r) : t∈Ioo (-d) d := abs_lt.mp (ht.trans_lt rd)
  have slab {y : Y} (hy : |f y-h|≤r) : f y∈Icc (h-η) (h+η) := by
    obtain ⟨l,u⟩ := abs_lt.mp (hy.trans_lt re)
    exact ⟨by linarith,by linarith⟩
  refine ⟨r,rp,T,?_,?_⟩
  · intro u hu
    have step : |f u.1-h|≤r := by
      rw [hu.2,add_sub_cancel_left,abs_mul,abs_of_nonneg (unit u.1).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (unit u.1).2).trans hu.1
    have us := (tube ⟨slab step,tsmall hu.1⟩).1
    obtain ⟨ts,fs⟩ := move u us
    refine ⟨us,ts,?_⟩
    rw [fs,hu.2]
    dsimp [k]
    ring
  · intro y hy
    let v := (y,f y-h)
    have ht : v∈T.target := (tube (a:=v) ⟨slab (y:=y) hy,tsmall (t:=f y-h) hy⟩).2
    have rv : T (T.symm v)=v := T.right_inv ht
    have hm := move (T.symm v) (T.map_target ht)
    rw [rv] at hm
    have ht' : (T.symm v).2=f y-h := hm.1.symm
    refine ⟨ht,ht',?_,?_⟩
    · rwa [ht']
    · change f (T.symm v).1 = h + w (T.symm v).1*(T.symm v).2
      have eq : f y = f (T.symm v).1+(1-w (T.symm v).1)*(T.symm v).2 := hm.2
      rw [ht'] at eq ⊢
      linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCriticalBandMotion_exists
