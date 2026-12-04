import TwoAxisHelicoid.PaperSpinRegularHeightTransport

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Manifold
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RI" => ModelWithCorners.prod Rp 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

abbrev SpinMorseBandMotion (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] :=
  PartialDiffeomorph RI RI (Y × ℝ) (Y × ℝ) ∞

def spinMorseBandIterate (T : SpinMorseBandMotion Y) : ℕ→SpinMorseBandMotion Y
  | 0 => (Diffeomorph.refl RI (Y × ℝ) ∞).toPartialDiffeomorph
  | n+1 => (spinMorseBandIterate T n).trans T

variable {f : Y→ℝ} {a b s : ℝ} (T : SpinMorseBandMotion Y)
variable (tube : ∀ y,f y∈Icc a b → (y,s)∈T.source ∩ T.target)
variable (move : ∀ v∈T.source,(T v).2=v.2 ∧ f (T v).1=f v.1+v.2)

include tube move in
theorem spinMorseBandIterate_forward (n : ℕ) (y : Y)
    (inside : ∀ k≤n, f y+(k:ℝ)*s∈Icc a b) :
    (y,s)∈(spinMorseBandIterate T n).source ∧
    ((spinMorseBandIterate T n) (y,s)).2=s ∧ f ((spinMorseBandIterate T n) (y,s)).1=f y+(n:ℝ)*s := by
  induction n with
  | zero => exact ⟨Set.mem_univ _,rfl,by simp [spinMorseBandIterate];rfl⟩
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := ih (fun k hk=>inside k (hk.trans n.le_succ))
    let v := spinMorseBandIterate T n (y,s)
    have hs : v∈T.source := by
      change (v.1,v.2)∈T.source
      rw [h1]
      exact (tube v.1 (h2 ▸ inside n n.le_succ)).1
    obtain ⟨t1,t2⟩ := move v hs
    refine ⟨⟨h0,hs⟩,t1.trans h1,?_⟩
    change f (T v).1 = _
    rw [t2,h2,h1,Nat.cast_succ]
    ring

include tube move in
theorem spinMorseBandIterate_backward (n : ℕ) (y : Y)
    (inside : ∀ k≤n, f y-(k:ℝ)*s∈Icc a b) :
    (y,s)∈(spinMorseBandIterate T n).target ∧
    ((spinMorseBandIterate T n).symm (y,s)).2=s ∧ f ((spinMorseBandIterate T n).symm (y,s)).1=f y-(n:ℝ)*s := by
  induction n generalizing y with
  | zero => exact ⟨Set.mem_univ _,rfl,by simp [spinMorseBandIterate];rfl⟩
  | succ n ih =>
    have hy : f y∈Icc a b := by simpa using inside 0 (Nat.zero_le _)
    have ht := (tube y hy).2
    let v := T.symm (y,s)
    have hm := move v (T.map_target ht)
    have rv : T v = (y,s) := T.right_inv ht
    have t1 : v.2=s := by simpa only [rv] using hm.1.symm
    have t2 : f v.1=f y-s := by rw [rv,t1] at hm;linarith [hm.2]
    have both : v=(v.1,s) := Prod.ext rfl t1
    have inner (k : ℕ) (hk : k≤n) : f v.1-(k:ℝ)*s∈Icc a b := by
      rw [t2,show f y-s-(k:ℝ)*s=f y-((k+1:ℕ):ℝ)*s by push_cast;ring]
      exact inside _ (Nat.succ_le_succ hk)
    obtain ⟨ok,b1,b2⟩ := ih v.1 inner
    rw [←both] at ok b1 b2
    refine ⟨⟨ht,ok⟩,b1,?_⟩
    change f ((spinMorseBandIterate T n).symm v).1=_
    rw [b2,t2,Nat.cast_succ]
    ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorseBandIterate_forward
#print axioms TwoAxisHelicoid.Paper.spinMorseBandIterate_backward
