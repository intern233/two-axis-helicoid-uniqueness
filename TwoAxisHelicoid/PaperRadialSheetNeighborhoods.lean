import TwoAxisHelicoid.PaperFiniteSheetContinuation
import TwoAxisHelicoid.PaperMatchedRadialSections

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology ContDiff Manifold

/-- Local sheet charts of a fixed positive width over a compact parameter
disk produce simultaneous lifts of all radial segments, with controlled
physical error throughout each complete lifted ray. -/
theorem radial_sheet_paths_of_uniform_windows {ι:Type*} {l:Filter ι} {E:ι→Type*}
    [∀ i,TopologicalSpace (E i)] (F:∀ i,E i→ℂ) (error:∀ i,E i→ℝ)
    {r w:ℝ} (rp:0<r) (wp:0<w)
    (window:∀ ε>0,∃ δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀ p:E i,F i p∈ball 0 r → error i p<δ →
      ∃ G:ℂ→E i,ContinuousOn G (ball (F i p) w) ∧ G (F i p)=p ∧
        ∀ z∈ball (F i p) w,F i (G z)=z ∧ error i (G z)<ε) :
    ∀ ε>0,∃ δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀ p:E i,F i p=0 → error i p<δ →
      ∀ z∈ball (0:ℂ) r,∃ γ:ℝ→E i,ContinuousOn γ (Icc 0 1) ∧ γ 0=p ∧
        ∀ t∈Icc (0:ℝ) 1,F i (γ t)=t • z ∧ error i (γ t)<ε := by
  obtain ⟨m,mm⟩:=exists_nat_gt (r/w+1)
  let b:ℝ:=m
  have mb:0<b:=by change 0<(m:ℝ); linarith [div_pos rp wp]
  have size:r/b<w:=by
    apply (div_lt_iff₀ mb).mpr
    have g:r/w<b:=by linarith
    have gr:=(div_lt_iff₀ wp).mp g
    linarith
  let paths:=fun (z:ℂ) (t:ℝ)=>(t/b) • z
  have cpath (z:ℂ):Continuous (paths z):=(continuous_id.div_const b).smul continuous_const
  have step (k:ℕ) (hk:k<m) (ε:ℝ) (ep:0<ε) :
      ∃ δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀ z∈ball (0:ℂ) r,∀ p:E i,F i p=paths z k → error i p<δ →
        ∃ η:ℝ→E i,ContinuousOn η (Icc k ((k:ℝ)+1)) ∧ η k=p ∧
          ∀ t∈Icc (k:ℝ) ((k:ℝ)+1),F i (η t)=paths z t ∧ error i (η t)<ε := by
    obtain ⟨δ,dp,win⟩:=window ε ep
    refine ⟨δ,dp,?_⟩
    filter_upwards [win] with i wi z hz p center close
    have zk:‖z‖<r:=mem_ball_zero_iff.mp hz
    have kn:0≤(k:ℝ):=Nat.cast_nonneg _
    have kb:(k:ℝ)≤b:=by change (k:ℝ)≤(m:ℝ); exact_mod_cast hk.le
    have spos:0≤(k:ℝ)/b:=div_nonneg kn mb.le
    have sc:(k:ℝ)/b≤1:=(div_le_one mb).mpr kb
    have within:F i p∈ball 0 r:=by
      rw [center,mem_ball_zero_iff]
      change ‖((k:ℝ)/b) • z‖<r
      rw [norm_smul,Real.norm_of_nonneg spos]
      exact (mul_le_of_le_one_left (norm_nonneg _) sc).trans_lt zk
    obtain ⟨G,cG,pG,gG⟩:=wi p within close
    have maps:MapsTo (paths z) (Icc (k:ℝ) ((k:ℝ)+1)) (ball (F i p) w):=by
      intro t ht
      rw [center,mem_ball,dist_eq_norm]
      change ‖(t/b) • z-((k:ℝ)/b) • z‖<w
      rw [←sub_smul,←sub_div,norm_smul,Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr ht.1) mb.le)]
      apply lt_of_le_of_lt _ size
      have a₁:(t-(k:ℝ))/b≤1/b:=(div_le_div_iff_of_pos_right mb).mpr (by linarith [ht.2])
      calc
        _ ≤ (1/b)*r:=mul_le_mul a₁ zk.le (norm_nonneg _) (by positivity)
        _ = r/b:=by ring
    exact ⟨G ∘ paths z,cG.comp (cpath z).continuousOn maps,by change G (paths z k)=p; rw [←center,pG],
      fun t ht=>gG _ (maps ht)⟩
  intro ε ep
  obtain ⟨δ,dp,total⟩:=finite_sheet_continuation F error paths (ball (0:ℂ) r) m step ε ep
  refine ⟨δ,dp,?_⟩
  filter_upwards [total] with i hi p p0 pn z hz
  obtain ⟨γ,cγ,γ0,gγ⟩:=hi z hz p (by simpa [paths] using p0) pn
  have inc:MapsTo (fun t:ℝ=>t*b) (Icc 0 1) (Icc 0 (m:ℝ)):=fun t ht=>⟨mul_nonneg ht.1 mb.le,
    (mul_le_of_le_one_left mb.le ht.2)⟩
  refine ⟨fun t=>γ (t*b),cγ.comp (continuous_id.mul_const b).continuousOn inc,by simpa using γ0,?_⟩
  intro t ht
  simpa [paths,mb.ne'] using gγ _ (inc ht)

end TwoAxisHelicoid.Paper
