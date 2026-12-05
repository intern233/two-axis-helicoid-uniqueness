import TwoAxisHelicoid.PaperEquatorNormalsDetermineFlatAtlas
import TwoAxisHelicoid.PaperNonzeroEquatorialGrid
import TwoAxisHelicoid.PaperConnectedScalesSelectOneRefiningDirection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
/-- Finite-resolution physical tests of a proposed limiting normal. -/
def planeNormalSampleEvent {P:Type*} (X N:P→E3) (n:E3) (g:ℕ→E3) (m:ℕ):Set ℝ:=
  {b|∀j:ℕ,j ≤ m →∃p:P,dist (b • X p) (g j)<1/((m:ℝ)+1) ∧
    (‖N p-n‖<1/((m:ℝ)+1) ∨ ‖N p+n‖<1/((m:ℝ)+1))}

theorem planeNormalSampleEvent_open {P:Type*} (X N:P→E3) (n:E3) (g:ℕ→E3) (m:ℕ):
    IsOpen (planeNormalSampleEvent X N n g m):=by
  rw [isOpen_iff_mem_nhds]
  intro b yes
  have hb:∀j∈Finset.range (m+1),∀ᶠ a in 𝓝 b,∃p:P,dist (a • X p) (g j)<1/((m:ℝ)+1) ∧
      (‖N p-n‖<1/((m:ℝ)+1) ∨ ‖N p+n‖<1/((m:ℝ)+1)):=by
    intro j hj
    obtain ⟨p,near,normal⟩:=yes j (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hj)
    have ct:Continuous (fun t:ℝ=>dist (t • X p) (g j)):=(continuous_id.smul continuous_const).dist continuous_const
    have loc:∀ᶠ t in 𝓝 b,dist (t • X p) (g j)<1/((m:ℝ)+1):=(isOpen_lt ct continuous_const).mem_nhds near
    exact loc.mono fun t ht=>⟨p,ht,normal⟩
  filter_upwards [(eventually_all_finset _).mpr hb] with t ht
  exact fun j h=>ht j (Finset.mem_range.mpr (by omega))

theorem planeNormalSampleEvent_refines {P:Type*} (X N:P→E3) (n:E3) (g:ℕ→E3)
    {k m:ℕ} (km:k ≤ m):planeNormalSampleEvent X N n g m⊆planeNormalSampleEvent X N n g k:=by
  intro b h j hj
  obtain ⟨p,w,v⟩:=h j (hj.trans km)
  have e:1/((m:ℝ)+1)≤1/((k:ℝ)+1):=one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right km 1)
  exact ⟨p,w.trans_le e,v.imp (fun z=>z.trans_le e) (fun z=>z.trans_le e)⟩

theorem planeNormalSampleEvent_eventually_of_pointwise {P:Type*} (X N:P→E3) (n:E3) (g:ℕ→E3)
    {a:ℕ→ℝ} {l:Filter ℕ}
    (ap:∀j,∀ε:ℝ,0<ε→∀ᶠ i in l,∃p:P,dist (a i • X p) (g j)<ε ∧ (‖N p-n‖<ε ∨ ‖N p+n‖<ε))
    (m:ℕ):∀ᶠ i in l,a i∈planeNormalSampleEvent X N n g m:=by
  have many:=fun j (_hj:j∈Finset.range (m+1))=>ap j (1/((m:ℝ)+1)) (by positivity)
  filter_upwards [(eventually_all_finset _).mpr many] with i hi
  exact fun j hj=>hi j (Finset.mem_range.mpr (by omega))

/-- Passing all growing finite tests, along an arbitrary subsequence, gives
true normals and physical positions near every point of the full plane. -/
theorem planeNormalSampleEvent_to_full_witnesses {P:Type*} (X N:P→E3) (n:E3) (g:ℕ→E3)
    (dense:∀x:E3,inner ℝ x n=0→∀r:ℝ,0<r→∃j:ℕ,dist (g j) x<r)
    {a:ℕ→ℝ} {m:ℕ→ℕ} {l:Filter ℕ}
    (grows:Tendsto m l atTop) (samples:∀ᶠ i in l,a i∈planeNormalSampleEvent X N n g (m i)):
    ∀x:E3,inner ℝ x n=0→∀ρ ε:ℝ,0<ρ→0<ε→∀ᶠ i in l,
      ∃p:P,dist (a i • X p) x<ρ ∧ (‖N p-n‖<ε ∨ ‖N p+n‖<ε):=by
  intro x hx ρ ε rp ep
  obtain ⟨j,near⟩:=dense x hx (ρ/2) (half_pos rp)
  have sh:Tendsto (fun i=>1/((m i:ℝ)+1)) l (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat.comp grows
  filter_upwards [grows.eventually_ge_atTop j,sh.eventually (gt_mem_nhds (lt_min (half_pos rp) ep)),samples] with i ij sml good
  obtain ⟨p,h₁,h₂⟩:=good j ij
  have pos:dist (a i • X p) (g j)<ρ/2:=h₁.trans (sml.trans_le (min_le_left _ _))
  have norm:1/((m i:ℝ)+1)<ε:=sml.trans_le (min_le_right _ _)
  exact ⟨p,by linarith [dist_triangle (a i • X p) (g j) x],h₂.imp (fun z=>z.trans norm) (fun z=>z.trans norm)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.planeNormalSampleEvent_open
#print axioms TwoAxisHelicoid.Paper.planeNormalSampleEvent_refines
#print axioms TwoAxisHelicoid.Paper.planeNormalSampleEvent_eventually_of_pointwise
#print axioms TwoAxisHelicoid.Paper.planeNormalSampleEvent_to_full_witnesses
